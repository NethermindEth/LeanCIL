using System.Runtime.CompilerServices;
using System.Text.Json;
using System.Text.RegularExpressions;

// Conservative suite ownership: unknown/shared inputs select every suite.
internal static partial class VerificationSelection
{
    [GeneratedRegex(@"<Compile Include=""\.\./([^""]+\.cs)""")]
    private static partial Regex LinkedSource { get; }

    [GeneratedRegex(@"""((?:Tests|Examples)/[^""{}\n]+\.(?:cs|lean(?:\.in)?))""")]
    private static partial Regex FixturePath { get; }

    [GeneratedRegex(@"""(Examples/Proofs/[^""\n]*\{[^""\n]+\.lean)""")]
    private static partial Regex ProofPath { get; }

    [GeneratedRegex(@"^import\s+([\w.]+)", RegexOptions.Multiline)]
    private static partial Regex Import { get; }

    [GeneratedRegex(@"^\s*import\s+((?:CIL|StrictBinding)(?:\.[\w]+)*)", RegexOptions.Multiline)]
    private static partial Regex EmbeddedImport { get; }

    [GeneratedRegex(@"""(Tests\.[\w.]+)""")]
    private static partial Regex TestName { get; }

    [GeneratedRegex(@"^#:include\s+(\S+)", RegexOptions.Multiline)]
    private static partial Regex IncludeDirective { get; }

    [GeneratedRegex(@"(Examples/[\w./-]+\.(?:lean|cs))")]
    private static partial Regex ExampleInput { get; }

    [GeneratedRegex(@"\{[^}]+\}")]
    private static partial Regex Interpolation { get; }

    internal static string Root { get; } = Path.GetFullPath(Path.Combine(Path.GetDirectoryName(Source())!, "..", ".."));
    static string Source([CallerFilePath] string path = "") => path;
    static IEnumerable<string> Matches(string text, Regex pattern) =>
        pattern.Matches(text).Select(match => match.Groups[1].Value);
    static string Relative(string root, string path) => Path.GetRelativePath(root, path).Replace('\\', '/');

    internal sealed record RunDurations(string WorkflowRun, Dictionary<string, double> Suites,
        int SetupSeconds, int LibrarySeconds);

    internal static RunDurations ReadDurations(string? root = null) =>
        ReadTimings(Path.Combine(root ?? Root, "scripts/CI/verification-durations.json"));

    /// <summary>Per-suite and shared costs from one timing table.</summary>
    internal static RunDurations ReadTimings(string path, bool planLibraries = true)
    {
        using var data = JsonDocument.Parse(File.ReadAllText(path));
        var durations = new Dictionary<string, double>(StringComparer.Ordinal);
        foreach (var property in data.RootElement.GetProperty("seconds").EnumerateObject())
        {
            if (property.Value.ValueKind != JsonValueKind.Number || !property.Value.TryGetDouble(out var seconds) ||
                !double.IsFinite(seconds) || seconds <= 0)
                throw new InvalidDataException("Suite durations must be positive numbers");
            durations[property.Name] = seconds;
        }
        if (durations.Count == 0) throw new InvalidDataException("Suite durations must be positive numbers");
        var setup = data.RootElement.GetProperty("setupSeconds").GetInt32();
        var measurement = data.RootElement.GetProperty("librarySeconds");
        if (setup <= 0 || measurement.ValueKind != JsonValueKind.Number ||
            !measurement.TryGetInt32(out var library) || library < 0 || (planLibraries && library == 0))
            throw new InvalidDataException("Setup and selected library measurements need positive durations");
        return new(data.RootElement.GetProperty("workflowRun").GetString()!, durations, setup, library);
    }

    internal static string[] Schedule(IEnumerable<string> suites, string? root = null)
    {
        var durations = ReadDurations(root).Suites;
        // Unknown suites start first rather than leaving a potentially long job at the tail.
        var unknown = durations.Values.Max() + 1;
        return suites.OrderByDescending(name => durations.GetValueOrDefault(name, unknown))
            .ThenBy(name => name, StringComparer.Ordinal).ToArray();
    }

    // Proof marks a job that runs a proof suite, whose outputs the job then measures for proof cost.
    // Libraries marks the one job that also measures the test libraries when a run compares them.
    internal sealed record Group(string Suite, string[] Suites, int Timeout, bool Proof, bool Libraries);

    // The suite jobs that run at once, which the workflow's `max-parallel` sets.
    internal const int Runners = 8;

    // More members than this make a job's summary long and its name useless for finding a failure.
    internal const int GroupMembers = 12;

    // Cap each group at one runner's share of the active automatic suites (with a small packing
    // margin), or 110% of the longest single suite when one suite dominates the run.
    const double LongestSuiteAllowance = 1.10;
    const double PackingAllowance = 1.05;
    internal static double GroupSeconds(IReadOnlyDictionary<string, double> durations,
        double librarySeconds = 0)
    {
        var manual = new HashSet<string>(VerificationSuites.ManualSuites, StringComparer.Ordinal);
        var active = durations.Where(pair => !manual.Contains(pair.Key))
            .Select(pair => pair.Value).ToArray();
        var values = active.Length > 0 ? active : durations.Values.ToArray();
        return Math.Max(values.Max() * LongestSuiteAllowance,
            (values.Sum() + librarySeconds) / Runners * PackingAllowance);
    }

    // A job's suites when few enough to read, else its longest suite and how many more it runs.
    static string Name(List<string> group) => group.Count <= 3 ? string.Join("+", group)
        : $"{group[0]}+{group.Count - 1}more";

    // Give the next suite to the runner with the least work, including each job's setup.
    // Short selections share a job. Unknown suites start first and run alone.
    internal static Group[] Groups(IEnumerable<string> suites, string? root = null, bool planLibraries = true,
        bool planProofs = true)
    {
        var run = ReadDurations(root);
        var durations = run.Suites;
        var selected = suites.Distinct(StringComparer.Ordinal).Order(StringComparer.Ordinal).ToArray();
        if (selected.Length == 0) return [];
        var target = GroupSeconds(durations, planLibraries ? run.LibrarySeconds : 0);
        double Seconds(string suite) => durations.GetValueOrDefault(suite, double.PositiveInfinity);
        var carrier = selected.MinBy(Seconds)!;
        double Work(string suite) =>
            Seconds(suite) + (planLibraries && suite == carrier ? run.LibrarySeconds : 0);
        var measured = selected.Where(durations.ContainsKey).OrderByDescending(Work).ToArray();
        var workers = (int)Math.Clamp(Math.Ceiling(measured.Sum(Work) / target), 1, Runners);
        var loads = new double[workers];
        var assigned = Enumerable.Range(0, workers).Select(_ => new List<List<string>>()).ToArray();
        var groups = selected.Where(suite => !durations.ContainsKey(suite))
            .Select(suite => new List<string> { suite }).ToList();
        foreach (var suite in measured)
        {
            bool Fits(List<string> group) => group.Count < GroupMembers &&
                group.Sum(Work) + Work(suite) <= target;
            var available = Enumerable.Range(0, workers)
                .Where(i => assigned[i].Count == 0 || assigned[i].Any(Fits)).ToArray();
            var worker = available.Length > 0
                ? available.MinBy(i => loads[i] + (assigned[i].Count == 0 ? run.SetupSeconds : 0))
                : Enumerable.Range(0, workers).MinBy(i => loads[i] + run.SetupSeconds);
            var group = assigned[worker].LastOrDefault(Fits);
            if (group is null)
            {
                group = [];
                assigned[worker].Add(group);
                groups.Add(group);
                loads[worker] += run.SetupSeconds;
            }
            group.Add(suite);
            loads[worker] += Work(suite);
        }
        return groups.OrderByDescending(group => group.Sum(Work))
            .Select(group => group.OrderByDescending(Seconds).ToList()).Select(group =>
            {
                var libraries = planLibraries && group.Contains(carrier);
                var budget = group.Sum(Seconds) + (libraries ? run.LibrarySeconds : 0);
                return new Group(Name(group), group.ToArray(), Timeout(group, budget),
                    planProofs && group.Any(VerificationSuites.ProofSuites.Contains), libraries);
            }).ToArray();
    }

    const int TimeoutStepMinutes = 10;

    // A job is stopped at the largest limit of its members and no sooner than twice its measured
    // time, in whole steps: a suite that slows by half still finishes, and a hung one is stopped.
    static int Timeout(List<string> group, double seconds)
    {
        var named = group.Max(name => name == "imports" ? 90 :
            name.StartsWith("exports", StringComparison.Ordinal) ? 120 : 30);
        if (!double.IsFinite(seconds)) return named;
        var measured = (int)Math.Ceiling(seconds * 2 / (TimeoutStepMinutes * 60)) * TimeoutStepMinutes;
        return Math.Max(named, measured);
    }

    internal static Dictionary<string, HashSet<string>> SuiteInputs(string? root = null)
    {
        root ??= Root;
        var inputs = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);
        foreach (IndependentSuite suite in VerificationSuites.Independent)
            inputs.Add(suite.Name, new(StringComparer.Ordinal) { suite.Script });
        foreach (ExportSuite entry in ExportVerificationSuites.Plan())
        {
            if (!File.Exists(Path.Combine(root, entry.Script)))
                throw new InvalidDataException("Missing registered export fixture: " + entry.Script);
            if (entry.ChildScript is string child && !File.Exists(Path.Combine(root, child)))
                throw new InvalidDataException("Missing registered export fixture: " + child);
            inputs.Add(entry.Name, new(entry.Inputs.Append(entry.Script), StringComparer.Ordinal));
        }
        inputs[VerificationSuites.Replay] =
            new(VerificationSuites.ReplayChecks.Select(check => check.Script), StringComparer.Ordinal);
        inputs[VerificationSuites.Packages] =
            new(VerificationSuites.PackageChecks.Select(check => check.Script), StringComparer.Ordinal)
            {
                "Tests/BindingFamilies/Support.lean", "Tests/BindingFamilies/Binding.lean.in",
                "Tests/BindingFamilies/Bindings.json", "Tests/BindingFamilies/Negative.json"
            };
        inputs["core"] = new(StringComparer.Ordinal)
        {
            "Examples/Verify.cs", "Examples/Hardware/Hardware.cs", "scripts/Verify.cs",
            "Tests/MethodSelectors.cs", "Tests/MetadataMutator.cs"
        };
        inputs["core"].UnionWith(new[] { "Add", "AddModel", "DecodedAdd", "Choose", "Calls", "CallsSummary",
            "CountCallsSummary", "IdentitySummary", "RepeatedSummary", "VectorSummary", "Alias", "Struct",
            "StructCopy", "LargeStruct", "PastEnd", "WrongAdd", "Escape", "Hardware", "StaticData" }
            .Select(name => $"Examples/Proofs/{name}.lean"));
        // Core builds the Tests library, so every module Tests.lean imports is one of its inputs.
        inputs["core"].Add("Tests.lean");
        inputs["docs"].UnionWith(WalkthroughInputs(root));
        inputs["evidence-calls"].UnionWith(["Examples/Proofs/Percent.lean",
            "Tests/CompiledPercent/Proof.lean", "Tests/ExceptionConstructor/Interpolated.lean",
            "Tests/ExceptionConstructor/Proof.lean", "Tests/ExceptionConstructor/TwoOverloads.lean"]);
        inputs["imports"].UnionWith(["Tests/ContractClosure.lean", "Tests/ContractImports/Lib.leancil.contracts", "Tests/ContractImports/ImportFixture.lean", "Tests/ContractImports/Caller.lean",
            "Tests/ContractImports/EffectCaller.lean",
            "Tests/ContractImports/Lib/Lib.csproj", "Tests/ContractImports/Lib/Library.cs", "Tests/ContractImports/App/App.csproj", "Tests/ContractImports/App/Application.cs"]);
        inputs["interfaces"].UnionWith(["Tests/InterfaceContracts/Contracts.lean", "Tests/InterfaceContracts/SizeLimit.lean",
            "Tests/InterfaceContracts/EffectCaller.lean",
            "Tests/InterfaceContracts/Spec/Spec.csproj", "Tests/InterfaceContracts/Spec/Limits.cs",
            "Tests/InterfaceContracts/App/App.csproj", "Tests/InterfaceContracts/App/Rules.cs"]);
        inputs["monitor"].UnionWith(["Examples/Monitor/Monitor.csproj", "Examples/Monitor/MonitorCalls.cs",
            "Examples/Monitor/external-effects.json", "Examples/Monitor/MonitorModel.lean",
            "Examples/Monitor/LockSafety.lean", "Examples/Monitor/MissingRelease.lean",
            "Examples/Monitor/InvalidExit.lean", "Examples/Monitor/EnterWithFlag.lean"]);
        // The gates fixture copies the import fixture's projects by directory.
        inputs["gates"].UnionWith(["Tests/ContractImports/Lib/Lib.csproj", "Tests/ContractImports/Lib/Library.cs",
            "Tests/ContractImports/App/App.csproj", "Tests/ContractImports/App/Application.cs"]);
        inputs["closures"].UnionWith(["Tests/ProgramClosures/Proof.lean",
            "Tests/ProgramClosures/Assembly/ProgramClosures.csproj", "Tests/ProgramClosures/Assembly/Closure.cs"]);
        inputs["unsafe"].UnionWith(["Tests/SkipInitialization.cs", "Tests/NullReferences.cs"]);
        inputs["intrinsics"].UnionWith(["Tests/ExactIntrinsics.lean", "Tests/ExactIntrinsics/WordContracts.lean"]);
        // Generated outlines emit `import CIL.Safety.LoopScaffold` at runtime.
        inputs["outlines"].Add("CIL/Safety/LoopScaffold.lean");
        inputs["outlines-components"].Add("CIL/Safety/LoopScaffold.lean");
        inputs["stepping"].Add("scripts/ProofCost.lean");
        // Self-admission scans the extractor itself, so every source compiled into it can change the result.
        inputs["blockers"].UnionWith(["Tests/SelfAdmissionBaseline.txt", "Tests/ExampleAdmissionBaseline.txt"]);
        inputs["blockers"].UnionWith(["Tests/HoleCorpus.cs", "Tests/HoleCorpusBaseline.txt"]);
        inputs["blockers"].UnionWith(Matches(File.ReadAllText(Path.Combine(root, "Extractor/Extractor.csproj")),
            LinkedSource).Select(path => path.Replace('\\', '/')));

        // Each suite owns its transitive inputs. Shared files have the same direct references in this checkout.
        var referencesByPath = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);
        foreach (var paths in inputs.Values)
        {
            var pending = new Stack<string>(paths);
            while (pending.TryPop(out var path))
            {
                if (!referencesByPath.TryGetValue(path, out var references))
                {
                    references = DirectReferences(root, path);
                    referencesByPath.Add(path, references);
                }
                foreach (var reference in references)
                    if (paths.Add(reference)) pending.Push(reference);
            }
        }
        // InstructionIndexes scans these files as text, so their includes add no dependencies to the scan.
        inputs[VerificationSuites.Replay].UnionWith(
            ["scripts/CheckPublishedRelease.cs", "scripts/CI/PublishedRelease.cs"]);
        return inputs;
    }

    // Only a star is special. It may match an empty string but cannot span a directory separator.
    internal static bool MatchesProofPath(string glob, string path)
    {
        var segments = path.Split('/');
        var patterns = glob.Split('/');
        if (segments.Length != patterns.Length) return false;
        for (var i = 0; i < segments.Length; i++)
        {
            var segment = segments[i];
            var parts = patterns[i].Split('*');
            if (parts.Length == 1)
            {
                if (parts[0] != segment) return false;
                continue;
            }
            if (!segment.StartsWith(parts[0], StringComparison.Ordinal) ||
                !segment.EndsWith(parts[^1], StringComparison.Ordinal)) return false;
            var position = parts[0].Length;
            for (var j = 1; j < parts.Length - 1; j++)
            {
                var match = segment.IndexOf(parts[j], position, StringComparison.Ordinal);
                if (match < 0) return false;
                position = match + parts[j].Length;
            }
            if (position > segment.Length - parts[^1].Length) return false;
        }
        return true;
    }

    static HashSet<string> DirectReferences(string root, string path)
    {
        // Registries name every fixture; including their types does not execute those fixtures.
        if (path is "scripts/CI/ExportVerificationSuites.cs" or "scripts/CI/VerificationSuites.cs") return [];
        var source = Path.Combine(root, path);
        if (!File.Exists(source)) return [];
        var text = File.ReadAllText(source);
        var references = new HashSet<string>(
            Matches(text, FixturePath), StringComparer.Ordinal);
        foreach (var pattern in Matches(text, ProofPath))
        {
            var glob = Interpolation.Replace(pattern, "*");
            var proofs = Path.Combine(root, "Examples/Proofs");
            foreach (var file in Directory.EnumerateFiles(proofs, "*.lean", SearchOption.AllDirectories))
            {
                var relative = Relative(root, file);
                if (MatchesProofPath(glob, relative)) references.Add(relative);
            }
        }
        references.UnionWith(Matches(text, Import)
            .Select(name => name.Replace('.', '/') + ".lean"));
        if (path.EndsWith(".cs", StringComparison.Ordinal) &&
            (path.StartsWith("Tests/", StringComparison.Ordinal) ||
                path.StartsWith("Examples/", StringComparison.Ordinal)))
        {
            references.UnionWith(Matches(text, EmbeddedImport)
                .Select(name => name.Replace('.', '/') + ".lean"));
        }
        references.UnionWith(Matches(text, TestName)
            .Select(name => name.Replace('.', '/') + ".lean"));
        foreach (var include in Matches(text, IncludeDirective))
        {
            var relative = Relative(root, Path.GetFullPath(include, Path.GetDirectoryName(source)!));
            if (Path.IsPathRooted(relative) || relative == ".." || relative.StartsWith("../", StringComparison.Ordinal))
                throw new InvalidDataException("Source include escapes the repository: " + include);
            references.Add(relative);
        }
        return references;
    }

    // The docs suite runs the commands its documents mark `sh run`, so the example files they name are its inputs.
    static IEnumerable<string> WalkthroughInputs(string root) =>
        Documentation.Documents(root).SelectMany(path => Documentation.Read(root, path).Walkthrough)
            .Where(block => block.Kind is WalkthroughKind.Run or WalkthroughKind.RunFails)
            .SelectMany(block => Documentation.CommandLines(block))
            .SelectMany(entry => Matches(entry.Command, ExampleInput));

    // Modules reachable from the default `CIL` import, extracted files, the auditor or observation hooks.
    // Any other existing `.lean` module under `CIL/` is opt-in and only reaches suites that import it.
    static readonly string[] AmbientCilRoots =
    [
        "CIL.lean",
        "CIL/OleanAudit.lean", "CIL/Replay.lean",
        "CIL/Observe.lean", "CIL/Safety/FailureRecords.lean",
        "CIL/Crypto/Sha1.lean", "CIL/Crypto/Words.lean",
        "CIL/Runtime/ProgramEntry.lean", "CIL/Extraction/DecodedDefinition.lean",
        "CIL/SymbolicExecution.lean", "CIL/InstructionEquations.lean",
        "CIL/Safety/Execution.lean", "CIL/Safety/ResolutionFacts.lean", "CIL/Safety/ObjectFields.lean"
    ];

    static readonly HashSet<string> SimdIsaLeafModules = new(StringComparer.Ordinal)
    {
        "CIL/SIMD/AES.lean", "CIL/SIMD/AVX.lean", "CIL/SIMD/AVX2.lean", "CIL/SIMD/AVX512.lean",
        "CIL/SIMD/AVX512DQ.lean", "CIL/SIMD/AdvSimd.lean", "CIL/SIMD/ArmBase.lean",
        "CIL/SIMD/BMI1.lean", "CIL/SIMD/BMI2.lean", "CIL/SIMD/SSE.lean", "CIL/SIMD/Sha3.lean",
        "CIL/SIMD/X86Base.lean"
    };

    static readonly string[] SimdIsaSuites =
    [
        "core", "dispatch", "divrem", "docs", "evidence", "exportsprofiles",
        "gates", "intrinsics", "templates", "unsafe"
    ];

    static readonly string[] StrictBindingBaseSuites =
        ["assemblies", "audit", "cli", "core", "docs", "imports", "workspace"];

    // Isolated Extractor subsystems whose runtime behavior is scoped to specific suites. Every entry
    // includes `blockers` (self-admission scans every file compiled into Extractor) and `docs`.
    static readonly Dictionary<string, string[]> IsolatedExtractorSuites = new(StringComparer.Ordinal)
    {
        ["Extractor/ProofOutline.cs"] = ["blockers", "cli", "core", "docs", "loops", "outlines", "outlines-components"],
        ["Extractor/ProofOutlineArrays.cs"] = ["blockers", "cli", "core", "docs", "loops", "outlines", "outlines-components"],
        ["Extractor/ProofOutlineGenerate.cs"] = ["blockers", "cli", "core", "docs", "loops", "outlines", "outlines-components"],
        ["Extractor/ProofOutlineLoops.cs"] = ["blockers", "cli", "core", "docs", "loops", "outlines", "outlines-components"],
        ["Extractor/ProofOutlineObjects.cs"] = ["blockers", "cli", "core", "docs", "loops", "outlines", "outlines-components"],
        ["Extractor/ProofOutlineScalar.cs"] = ["blockers", "cli", "core", "docs", "loops", "outlines", "outlines-components"],
        ["Extractor/ProofOutlineSpanStores.cs"] = ["blockers", "cli", "core", "docs", "loops", "outlines", "outlines-components"],
        ["Extractor/ProofOutlineStructLoops.cs"] = ["blockers", "cli", "core", "docs", "loops", "outlines", "outlines-components"],
        ["Extractor/ProofOutlineStructs.cs"] = ["blockers", "cli", "core", "docs", "loops", "outlines", "outlines-components"],
        ["Extractor/OutlineInstructions.cs"] = ["blockers", "cli", "core", "docs", "loops", "outlines", "outlines-components"],
        ["Extractor/ExceptionLint.cs"] = ["blockers", "cli", "docs"],
        ["Extractor/Blockers.cs"] = ["blockers", "cli", "docs"],
        ["Extractor/TemplateEmitter.cs"] = ["blockers", "cli", "core", "docs", "gates", "pool", "templates"],
        ["Extractor/TemplateVectorFrames.cs"] = ["blockers", "cli", "core", "docs", "gates", "pool", "templates"],
        ["Extractor/ProofGates.cs"] = ["blockers", "cli", "core", "docs", "gates"],
        ["Extractor/ProofBindingCatalog.cs"] = ["blockers", "cli", "core", "docs", "gates"]
    };

    static readonly HashSet<string> IsolatedContractExportFiles = new(StringComparer.Ordinal)
    {
        "Extractor/ContractDependencyGraph.cs", "Extractor/ContractExportManifest.cs",
        "Extractor/ContractMethodMetadata.cs", "Extractor/ContractSourceBundle.cs",
        "Extractor/ExportInitialization.cs", "Extractor/ImportedLayoutMetadata.cs",
        "Extractor/ProfileContractExport.cs"
    };

    static HashSet<string> AmbientCilModules(string root)
    {
        var reachable = new HashSet<string>(StringComparer.Ordinal);
        var pending = new Stack<string>();
        foreach (var entry in AmbientCilRoots)
            if (File.Exists(Path.Combine(root, entry)) && reachable.Add(entry)) pending.Push(entry);
        while (pending.TryPop(out var path))
        {
            var text = File.ReadAllText(Path.Combine(root, path));
            foreach (var module in Matches(text, Import))
            {
                var target = module.Replace('.', '/') + ".lean";
                if ((target == "CIL.lean" || target.StartsWith("CIL/", StringComparison.Ordinal)) &&
                    File.Exists(Path.Combine(root, target)) && reachable.Add(target))
                    pending.Push(target);
            }
        }
        return reachable;
    }

    // Hardware and extractor changes affect whole families. A fixture edit follows its own input edges.
    static string[] FamilySuites(IEnumerable<string> roots)
    {
        var suites = VerificationSuites.Names();
        return roots.SelectMany(root => suites.Where(name =>
            name == root || name.StartsWith(root + "-", StringComparison.Ordinal))).ToArray();
    }

    static bool TrySelectScopedSubsystem(string root, string path,
        IReadOnlyDictionary<string, HashSet<string>> inputs, HashSet<string> manual,
        Lazy<HashSet<string>> ambientCil, Lazy<string[]> exportSuites, out string[] scoped)
    {
        if (SimdIsaLeafModules.Contains(path))
        {
            scoped = FamilySuites(SimdIsaSuites);
            return true;
        }
        if (path.StartsWith("CIL/", StringComparison.Ordinal) && path.EndsWith(".lean", StringComparison.Ordinal) &&
            File.Exists(Path.Combine(root, path)) && !ambientCil.Value.Contains(path))
        {
            var owners = inputs.Where(pair => !manual.Contains(pair.Key) && pair.Value.Contains(path))
                .Select(pair => pair.Key).ToArray();
            if (owners.Length == 0)
            {
                scoped = [];
                return false;
            }
            scoped = [.. owners, "docs"];
            return true;
        }
        if (path == "StrictBinding.lean" || path.StartsWith("StrictBinding/", StringComparison.Ordinal))
        {
            var owners = inputs.Where(pair => !manual.Contains(pair.Key) && pair.Value.Contains(path))
                .Select(pair => pair.Key);
            scoped = [.. FamilySuites(StrictBindingBaseSuites), .. exportSuites.Value, .. owners];
            return true;
        }
        if (IsolatedExtractorSuites.TryGetValue(path, out var extractorSuites))
        {
            scoped = FamilySuites(extractorSuites);
            return true;
        }
        if (IsolatedContractExportFiles.Contains(path))
        {
            scoped = FamilySuites(["blockers", "cli", "core", "docs", "evidence", "imports", .. exportSuites.Value]);
            return true;
        }
        scoped = [];
        return false;
    }

    /// <summary>Only selected jobs may run and each of them must have succeeded.</summary>
    internal static bool Passed(Func<string, string?> result)
    {
        var suites = result("HAS_SUITES");
        var consumer = result("HAS_CONSUMER");
        if (result("SELECT_RESULT") != "success" || suites is not ("true" or "false") ||
            consumer is not ("true" or "false") || consumer == "true" && suites != "true") return false;
        var expected = suites == "true" ? "success" : "skipped";
        return result("PREPARE_RESULT") == expected && result("TOOLS_RESULT") == expected &&
            result("SUITES_RESULT") == expected &&
            result("CONSUMER_RESULT") == (consumer == "true" ? "success" : "skipped");
    }

    /// <summary>Exercise the reusable workflow on main, manual runs and changes to its inputs.</summary>
    internal static bool ConsumerFixture(string eventName, IEnumerable<string> paths) =>
        eventName != "pull_request" || paths.Any(path =>
            path.StartsWith(".github/actions/", StringComparison.Ordinal) ||
            path.StartsWith("Examples/Gates/", StringComparison.Ordinal) ||
            path is ".github/workflows/consumer.yml" or ".github/workflows/verification.yml" or
                "scripts/ConsumerWorkflow.cs" or "scripts/CI/ConsumerJobs.cs" or "scripts/TestConsumerWorkflow.cs" or
                "scripts/CI/ConsumerHooks.cs" or "scripts/ConsumerFixture.cs" or
                "scripts/FindConsumerArtifacts.cs" or "scripts/CI/ConsumerArtifacts.cs" or
                "scripts/CI/ActionsApi.cs" or "scripts/CI/CertifiedLibraryDonor.cs" or
                "scripts/CI/ConsumerReuse.cs" or "scripts/CI/CertifiedLibraryArchive.cs" or
                "scripts/CI/ParallelZstandardStream.cs" or
                "scripts/Toolchain.cs" or "scripts/CI/ElanInstaller.cs" or "scripts/CI/ToolchainArchive.cs" or
                "scripts/CI/VerificationSelection.cs" or "scripts/SelectVerification.cs" or
                "scripts/PrepareLibrary.cs" or "scripts/LibraryArchive.cs" or "Extractor/ProofGates.cs" or
                "Extractor/ProofBindingCatalog.cs" or "Tests/GatePlans.cs" or "global.json" or "lean-toolchain");

    internal static string[] Select(IReadOnlyDictionary<string, HashSet<string>> inputs,
        IEnumerable<string> paths, string eventName = "pull_request", string? root = null)
    {
        root ??= Root;
        var manual = new HashSet<string>(VerificationSuites.ManualSuites, StringComparer.Ordinal);
        var all = inputs.Keys.Where(name => !manual.Contains(name)).Order(StringComparer.Ordinal).ToArray();
        if (eventName != "pull_request") return all;
        var ambientCil = new Lazy<HashSet<string>>(() => AmbientCilModules(root));
        var exportSuites = new Lazy<string[]>(() =>
            ExportVerificationSuites.Plan().Select(entry => entry.Name).ToArray());
        var selected = new HashSet<string>(StringComparer.Ordinal);
        foreach (var path in paths)
        {
            // Markdown that users read carries Lean snippets and library names that the docs suite checks.
            if (path.EndsWith(".md", StringComparison.Ordinal))
            {
                if (path == "README.md" || path.StartsWith("docs/", StringComparison.Ordinal) ||
                    path.StartsWith("skills/", StringComparison.Ordinal))
                    selected.Add("docs");
                continue;
            }
            if (path == "LICENSE") continue;
            // Verification calls the consumer workflow as its fixture. Other workflows run independently.
            if (path.StartsWith(".github/workflows/", StringComparison.Ordinal) &&
                path is not (".github/workflows/verification.yml" or ".github/workflows/consumer.yml")) continue;
            if (path is "scripts/CI/ExportVerificationSuites.cs" or "scripts/CI/VerificationSuites.cs") return all;
            if (TrySelectScopedSubsystem(root, path, inputs, manual, ambientCil, exportSuites, out var scoped))
            {
                selected.UnionWith(scoped.Where(name => inputs.ContainsKey(name) && !manual.Contains(name)));
                continue;
            }
            // A script compiled into the CLI reaches every suite through the built command, include edge or not.
            if (new[] { "CIL/", "Extractor/", "Examples/Assembly/", "Examples/FSharp/" }
                    .Any(prefix => path.StartsWith(prefix, StringComparison.Ordinal)) ||
                path is "CIL.lean" or "Tests/Support.lean" ||
                path.StartsWith("scripts/", StringComparison.Ordinal) && inputs["blockers"].Contains(path))
                return all;
            var owners = inputs.Where(pair => pair.Value.Contains(path)).Select(pair => pair.Key).ToArray();
            // The selection job always runs the release publication tests, even when no suite owns them.
            if (owners.Length == 0 && path == "scripts/TestReleasePublication.cs") continue;
            if (owners.Length == 0) return all;
            selected.UnionWith(owners.Where(name => !manual.Contains(name)));
        }
        return selected.Order(StringComparer.Ordinal).ToArray();
    }
}
