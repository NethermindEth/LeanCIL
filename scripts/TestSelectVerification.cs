#!/usr/bin/env dotnet
#:property PublishAot=false
#:include Verification/FixtureFailures.cs
#:include CI/VerificationSelection.cs
#:include CI/Documentation.cs
#:include CI/ExportVerificationSuites.cs
#:include CI/VerificationSuites.cs

using System.Text.RegularExpressions;

var checks = 0;
var root = VerificationSelection.Root;
var suiteInputs = VerificationSelection.SuiteInputs();
var registeredSuites = suiteInputs.Keys.Order(StringComparer.Ordinal).ToArray();
var allSuites = registeredSuites.Except(VerificationSuites.ManualSuites, StringComparer.Ordinal)
    .Order(StringComparer.Ordinal).ToArray();
string[] Select(IEnumerable<string> paths, string eventName = "pull_request") =>
    VerificationSelection.Select(suiteInputs, paths, eventName);
void Require(bool condition, string message)
{
    if (!condition) throw new InvalidOperationException(message);
}
void Equal(IEnumerable<string> actual, IEnumerable<string> expected)
{
    Require(actual.SequenceEqual(expected, StringComparer.Ordinal),
        $"Expected [{string.Join(", ", expected)}], got [{string.Join(", ", actual)}]");
}
void Test(string name, Action action)
{
    action();
    checks++;
    Console.WriteLine("PASS " + name);
}

Test("proof path placeholders match only within a single path segment", () =>
{
    const string glob = "Examples/Proofs/*/A.*?*B.lean";
    Require(VerificationSelection.MatchesProofPath(glob, "Examples/Proofs/X/A.?B.lean"), "empty matches");
    Require(VerificationSelection.MatchesProofPath(glob, "Examples/Proofs/X/A.a?bB.lean"), "multiple matches");
    Require(!VerificationSelection.MatchesProofPath(glob, "Examples/Proofs/X/Y/A.?B.lean"), "extra directory");
    Require(!VerificationSelection.MatchesProofPath(glob, "Examples/Proofs/X/A.0B.lean"), "literal question mark");
    Require(!VerificationSelection.MatchesProofPath(glob, "Examples/Proofs/X/AX?B.lean"), "literal dot");
    Require(!VerificationSelection.MatchesProofPath("ab*bc", "abc"), "overlapping literals");
    Require(!VerificationSelection.MatchesProofPath("A**B", "ab"), "case-sensitive literals");
});
Test("each Lean test is built by the test library or supplied to a suite", () =>
{
    var files = Directory.EnumerateFiles(Path.Combine(root, "Tests"), "*.lean", SearchOption.AllDirectories)
        .Select(file => Path.GetRelativePath(root, file).Replace('\\', '/'));
    var missing = files.Except(suiteInputs.Values.SelectMany(paths => paths), StringComparer.Ordinal)
        .Order(StringComparer.Ordinal).ToArray();
    Require(missing.Length == 0, "Import in Tests.lean or register with a runner: " + string.Join(", ", missing));
    Equal(Select(["Tests/SnapshotWriteScaling.lean"]), ["core"]);
    Equal(Select(["Tests/StrictBinding/ImportedLayoutCases.lean"]), ["cli", "cli-binding"]);
    Equal(Select(["Tests/DeepCli.cs"]), ["cli", "cli-binding"]);
    Equal(Select(["Tests/MultiAssembly/Direct.lean"]), ["assemblies", "assemblies-binding", "cli", "cli-binding"]);
    Equal(Select(["Tests/Objects/ClassIdentity.lean"]), ["evidence-memory"]);
    Equal(Select(["Tests/MemorySpanWriteContracts.lean"]), ["evidence-memory"]);
});
Test("longest-first preserves selection", () =>
{
    var selected = Select(["Tests/Loops.cs", "Tests/UnsafeLayouts.cs", "Tests/IntegerMath.cs"]);
    // Every refresh of the duration table may reorder these suites, so the expected order comes from the table.
    var durations = VerificationSelection.ReadDurations().Suites;
    Equal(VerificationSelection.Schedule(selected), selected.OrderByDescending(suite => durations[suite]));
    Equal(selected.Order(StringComparer.Ordinal), ["loops", "math", "unsafe"]);
    Equal(VerificationSelection.Schedule(allSuites).Order(StringComparer.Ordinal), allSuites);
    Equal(VerificationSelection.Schedule(["loops", "newlongsuite"]), ["newlongsuite", "loops"]);
    Equal(VerificationSelection.Schedule([]), []);
});
Test("measured schedule reduces estimated tail without skipping jobs", () =>
{
    var durations = VerificationSelection.ReadDurations().Suites;
    double Makespan(IEnumerable<string> order, int workers)
    {
        var available = new PriorityQueue<double, double>();
        for (var i = 0; i < workers; i++) available.Enqueue(0, 0);
        foreach (var name in order)
        {
            var end = available.Dequeue() + durations.GetValueOrDefault(name, durations.Values.Max() + 1);
            available.Enqueue(end, end);
        }
        return available.UnorderedItems.Max(item => item.Element);
    }
    Require(Makespan(VerificationSelection.Schedule(allSuites), 8) < Makespan(allSuites, 4),
        "Measured scheduling did not improve the simulated tail");
});
Test("short groups preserve selection, isolation and bounded duration", () =>
{
    var measured = VerificationSelection.ReadDurations();
    var durations = measured.Suites;
    var groups = VerificationSelection.Groups(allSuites);
    Equal(groups.SelectMany(group => group.Suites).Order(StringComparer.Ordinal), allSuites);
    // Every job repeats setup and restores, so a full run must not go back to one job per suite.
    double Seconds(VerificationSelection.Group group) => group.Suites.Sum(suite => durations[suite]) +
        (group.Libraries ? measured.LibrarySeconds : 0);
    var activeDurations = durations.Where(pair => !VerificationSuites.ManualSuites.Contains(pair.Key))
        .ToDictionary(pair => pair.Key, pair => pair.Value, StringComparer.Ordinal);
    var target = VerificationSelection.GroupSeconds(durations, measured.LibrarySeconds);
    var longest = activeDurations.MaxBy(suite => suite.Value);
    Require(groups.Length <= VerificationSelection.Runners,
        "Full automatic run spilled past one wave of runners: " + groups.Length + " jobs");
    Require(target == Math.Max(longest.Value * 1.10,
        (activeDurations.Values.Sum() + measured.LibrarySeconds) / VerificationSelection.Runners * 1.05),
        "Packed jobs must target the active automatic suites plus library measurement");
    // Manual suites in the duration table must not inflate the automatic target.
    var inflatedManual = new Dictionary<string, double>(durations) { ["lookups"] = 99999 };
    Require(VerificationSelection.GroupSeconds(inflatedManual, measured.LibrarySeconds) == target,
        "Manual suite durations must not affect the automatic job target");
    // A refreshed table moves the target; the longest suites may then swap places without unbalancing a run.
    var refreshed = new Dictionary<string, double>(activeDurations) { ["evidence"] = longest.Value + 500 };
    Require(VerificationSelection.GroupSeconds(refreshed) >= (longest.Value + 500) * 1.10 &&
        VerificationSelection.GroupSeconds(new Dictionary<string, double> { ["only"] = 90 }) == 90.0 * 1.10,
        "The target follows the measured active suites, not one fixed suite");
    Require(groups.Select(Seconds).SequenceEqual(groups.Select(Seconds).OrderDescending()),
        "Groups must start in descending order of estimated work");
    foreach (var group in groups.Where(group => group.Suites.Length > 1))
        Require(group.Suites.Length <= VerificationSelection.GroupMembers && Seconds(group) <= target,
            "Unbounded group: " + group.Suite);
    // A suite alone in its job is bounded like a packed one: a job stopped before twice its measured time
    // would fail a suite that only slowed down.
    foreach (var group in groups)
        Require(Seconds(group) <= group.Timeout * 60 / 2, "A job's limit is under twice its time: " + group.Suite);
    // A short job at the tail would queue behind the runner cap and finish last for no reason.
    Require(groups.Zip(groups.Skip(1)).All(pair => Seconds(pair.First) >= Seconds(pair.Second)),
        "Jobs do not start longest first");
    Require(groups.Select(group => group.Suite).Distinct().Count() == groups.Length &&
        groups.All(group => group.Suite.StartsWith(group.Suites[0], StringComparison.Ordinal) &&
            WorkflowPatterns.JobName.IsMatch(group.Suite)), "A job name is ambiguous or not its first suite");
    // Eight runners, with the setup every job repeats: packing must cost neither wall time nor jobs.
    var setupSeconds = measured.SetupSeconds;
    double Wall(IEnumerable<double> jobs)
    {
        var runners = new PriorityQueue<double, double>();
        for (var i = 0; i < VerificationSelection.Runners; i++) runners.Enqueue(0, 0);
        foreach (var job in jobs)
        {
            var end = runners.Dequeue() + job + setupSeconds;
            runners.Enqueue(end, end);
        }
        return runners.UnorderedItems.Max(item => item.Element);
    }
    var shortest = durations.MinBy(suite => suite.Value).Key;
    var single = durations.Select(pair => pair.Value +
        (pair.Key == shortest ? measured.LibrarySeconds : 0)).OrderDescending().ToArray();
    Require(Wall(groups.Select(Seconds)) <= Wall(single), "Packing lengthened the simulated run");
    Require((single.Length - groups.Length) * setupSeconds >= 30 * 60, "Packing saves under thirty job-minutes");
    // A job measures proof cost exactly when it runs a proof suite, alone or grouped with others.
    foreach (var group in groups)
        Require(group.Proof == group.Suites.Any(VerificationSuites.ProofSuites.Contains),
            "Proof cost is measured in the wrong job: " + group.Suite);
    Require(groups.Any(group => group.Proof && group.Suites.Length > 1), "No proof suite shares a job");
    // The libraries take minutes to measure; a job near its timeout would fail a suite that passed.
    var carrier = groups.Single(group => group.Libraries);
    Require(groups.Take(VerificationSelection.Runners).Contains(carrier) &&
        Seconds(carrier) <= carrier.Timeout * 60 / 2,
        "The library measurement must start in the first wave and fit within the job budget");
    Require(VerificationSelection.Groups(["unsafe"]).Single().Libraries,
        "A run of one job measures no libraries");
    Require(VerificationSelection.Groups(["cli", "gates"], planLibraries: false).Length == 1,
        "A selection without library measurements should keep suites that fit together in one job");
    Equal(VerificationSelection.Groups(["contracts", "unknown"]).SelectMany(group => group.Suites),
        ["unknown", "contracts"]);
    Require(VerificationSelection.Groups([]).Length == 0, "Empty selection gained suites");
});
Test("a job only reserves time for a library measurement it runs", () =>
{
    var scratch = Directory.CreateTempSubdirectory("leancil-schedule-");
    try
    {
        string directory = Path.Combine(scratch.FullName, "scripts", "CI");
        Directory.CreateDirectory(directory);
        string path = Path.Combine(directory, "verification-durations.json");
        const string timings = """
            {"workflowRun":"sample","setupSeconds":60,"librarySeconds":900,"seconds":{"core":600}}
            """;
        File.WriteAllText(path, timings);
        var measured = VerificationSelection.Groups(["core"], scratch.FullName).Single();
        var skipped = VerificationSelection.Groups(["core"], scratch.FullName, planLibraries: false).Single();
        Require(measured.Libraries && measured.Timeout == 50, "Missing library measurement budget");
        Require(!skipped.Libraries && skipped.Timeout == 30, "Budget includes an unselected library measurement");
        var jobs = VerificationSelection.Groups(allSuites, planLibraries: false);
        Require(!jobs.Any(job => job.Libraries), "A group reserved a skipped library measurement");
        Equal(jobs.SelectMany(job => job.Suites).Order(StringComparer.Ordinal), allSuites);
        foreach (var job in jobs)
            Require(job.Proof == job.Suites.Any(VerificationSuites.ProofSuites.Contains),
                "Skipping the library changed proof measurement for " + job.Suite);
        File.WriteAllText(path, timings.Replace("900", "0", StringComparison.Ordinal));
        var sample = VerificationSelection.ReadTimings(path, planLibraries: false);
        Require(sample.LibrarySeconds == 0, "Expected zero seconds for a skipped measurement");
        try { VerificationSelection.ReadDurations(scratch.FullName); }
        catch (InvalidDataException) { return; }
        throw new InvalidOperationException("The repository table needs a positive library estimate");
    }
    finally { scratch.Delete(recursive: true); }
});
Test("docs only", () =>
{
    Equal(Select(["README.md", "docs/design.md"]), ["docs"]);
    Equal(Select(["skills/leancil/SKILL.md"]), ["docs"]);
    Equal(Select(["AGENTS.md", "LICENSE"]), []);
});
Test("main and manual always full", () =>
{
    foreach (var eventName in new[] { "push", "workflow_dispatch" })
        Equal(Select(["README.md"], eventName), allSuites);
});
Test("test entry points", () =>
{
    foreach (var path in new[] { "Tests/ProofBindingCatalog.cs", "Tests/ProofBindingFamilies.cs",
        "Tests/BindingFamilies/Bindings.json", "Tests/BindingFamilies/Negative.json",
        "Tests/BindingFamilies/Binding.lean.in", "Tests/BindingFamilies/Methods.cs",
        "Tests/BindingFamilies/Support.lean", "Tests/GatePlans.cs" })
    {
        var selected = Select([path]);
        Require(selected.Contains("core-packages") && selected.All(suite => suite is "core-packages" or "docs"),
            "Binding fixtures must select the package checks without unrelated suites: " + path);
    }
    Equal(Select(["Tests/PublicProofSurface.lean"]), ["core", "docs"]);
    Equal(Select(["Tests/Loops.cs"]), ["loops"]);
    Equal(Select(["Tests/Monitor.cs"]), ["monitor"]);
    foreach (string file in new[] { "Monitor.csproj", "MonitorCalls.cs", "external-effects.json", "MonitorModel.lean",
        "LockSafety.lean", "MissingRelease.lean", "InvalidExit.lean", "EnterWithFlag.lean" })
        Equal(Select(["Examples/Monitor/" + file]), ["monitor"]);
    Equal(Select(["Tests/LoopVariants/CountCallsDiscarded.lean.in"]), ["loops"]);
    foreach (var source in new[] { "Counterexample", "RefuteIdle", "RefuteRent" })
        Equal(Select([$"Tests/ItemPool/{source}.lean.in"]), ["pool"]);
    Equal(Select(["Tests/ExampleRejections.cs"]), ["cli", "cli-binding", "pool"]);
    foreach (var path in new[] { "Tests/ProofCostFrontend.cs", "Tests/ProofCostDiscovery.lean" })
        Equal(Select([path]), ["core-packages"]);
    Equal(Select(["Tests/SteppingScaling.cs"]), []);
    Equal(Select(["Tests/LookupScaling.cs"]), []);
    Equal(Select(["Tests/TranslationScaling.cs"]), []);
    Equal(Select(["Tests/ExcludedBranchScaling.cs"]), []);
    Equal(Select(["Tests/ExceptionLint.cs"]), []);
    foreach (var module in new[] { "OperationFacts", "VectorLocalCalls", "SimdCarryCalls" })
        Equal(Select([$"Tests/{module}.lean"]), ["core"]);
    // Core builds the Tests library, so it owns the root and modules only the root imports.
    foreach (var path in new[] { "Tests.lean", "Tests/ContractDischarge.lean", "Tests/FixtureMemory.lean" })
        Equal(Select([path]), ["core"]);
    Equal(Select(["Tests/ProofOutlines.cs"]), ["outlines"]);
    Equal(Select(["Tests/StructOutlines.cs"]), ["outlines-components"]);
    Equal(Select(["Tests/ReceiverLoopOutlines.cs"]), ["outlines-components"]);
    Equal(Select(["Tests/WordReaderOutlines.cs"]), ["outlines-components"]);
    Equal(Select(["Tests/SavedWordReaderOutlines.cs"]), ["outlines-components"]);
    Equal(Select(["Tests/WordReaderOutlineSupport.cs"]), ["outlines-components"]);
    Equal(Select(["Tests/ProgramClosures/Proof.lean"]), ["closures"]);
    Equal(Select(["Tests/SkipInitialization.cs"]), ["unsafe"]);
    Equal(Select(["Tests/NullReferences.cs"]), ["unsafe"]);
    foreach (var name in new[]
        { "BatchVerification", "MetadataNames", "VerificationCache", "VerificationReuse", "SummaryCalls" })
        Equal(Select([$"Tests/{name}.cs"]), ["core-replay"]);
    Equal(Select(["Tests/PinnedIndexScaling/Construction.lean"]), ["core"]);
    Equal(Select(["Tests/StaticScalarValues.cs"]), ["evidence-memory"]);
    Equal(Select(["Tests/StaticArrays.cs"]), ["evidence-memory"]);
    Equal(Select(["Tests/StaticValues.cs"]), ["evidence-memory"]);
    Equal(Select(["Tests/Throws.cs"]), ["evidence-calls"]);
    Equal(Select(["Tests/MetadataDifferential.cs"]), ["evidence"]);
    Equal(Select(["Tests/GeneratedEvidence.cs"]),
        ["arraypool", "assemblies", "assemblies-binding", "core-packages", "core-replay", "dispatch", "enums",
            "evidence", "evidence-calls", "evidence-memory", "generics", "imports", "intrinsics",
            "intrinsics-operands", "intrinsics-transfers", "unsafe", "unsafe-spans"]);
    Equal(Select(["Tests/GenericOwners.cs"]), ["generics"]);
    Equal(Select(["Tests/MultiAssemblyGenerics.cs"]), ["assemblies", "assemblies-binding"]);
    Equal(Select(["Tests/MultiAssemblyFixture.cs"]),
        ["assemblies", "assemblies-binding", "assemblies-metadata", "audit", "cli", "cli-binding", "identity"]);
    Equal(Select(["Tests/DeepVerify.cs"]), ["audit"]);
    Equal(Select(["Tests/GenericLayouts.cs"]), ["generics"]);
    Equal(Select(["Tests/GenericClasses.cs"]), ["generics"]);
    Equal(Select(["Tests/NativeManagedDispatch.cs"]), ["dispatch"]);
    Equal(Select(["Tests/NativeMethodTables.lean"]), ["core", "dispatch"]);
    Equal(Select(["Tests/ConstrainedEvidence.lean"]), ["core", "dispatch"]);
    Equal(Select(["Tests/StackAllocationEvidence.lean"]), ["core", "dispatch"]);
    Equal(Select(["Tests/ManagedPointerValues.lean"]), ["core", "evidence-memory"]);
    Equal(Select(["Tests/CompilerCorpusCoverage.cs"]), ["dispatch"]);
    foreach (var name in new[]
        { "AggregateSpans", "ViewAccessors", "BinarySpans", "SpanSearch", "SpanReverse", "SpanConstructors",
            "AggregateSpanFill", "AggregateArrays" })
        Equal(Select([$"Tests/{name}.cs"]), ["unsafe-spans"]);
    Equal(Select(["Tests/VectorStorage.cs"]), ["unsafe"]);
    Equal(Select(["Tests/SpanFieldCursors.cs"]), ["unsafe"]);
    Equal(Select(["Tests/StaticSpans.cs"]), ["unsafe-spans"]);
    Equal(Select(["Tests/ArrayResults.cs"]), ["unsafe-spans"]);
    Equal(Select(["Tests/VectorStorage.lean"]), ["core", "unsafe"]);
    // Sources compiled into the extractor change the self-admission scan, as does its baseline.
    Equal(Select(["Tests/SelfAdmissionBaseline.txt"]), ["blockers"]);
    Equal(Select(["Tests/ExampleAdmissionBaseline.txt"]), ["blockers"]);
    // Suites run the built command, so a script compiled into it selects every suite; `leancil workspace`,
    // `watch`, contract export and verify reports are reached by no include edge.
    foreach (var script in new[]
        { "scripts/Consumer/ContractExport.cs", "scripts/Consumer/ProofWorkspace.cs",
            "scripts/Consumer/ProofWatch.cs", "scripts/Checking/VerifyReports.cs" })
        Equal(Select([script]), allSuites);
});
Test("published release checks keep the source scan and all other suite owners", () =>
{
    const string checker = "scripts/CheckPublishedRelease.cs";
    const string helper = "scripts/CI/PublishedRelease.cs";
    const string tests = "scripts/TestReleasePublication.cs";
    string[] release = [checker, helper, tests, "docs/performance/LibraryDistribution.md"];
    Equal(Select([checker]), ["core-replay"]);
    Equal(Select([helper]), ["core-replay"]);
    Equal(Select([tests]), []);
    Equal(Select(release), ["core-replay", "docs"]);
    Equal(Select([tests, "Tests/DeepVerify.cs"]), ["audit"]);
    Equal(Select([checker, "scripts/CI/ReleasePublication.cs"]), allSuites);
    Equal(Select([tests, "scripts/TestReleaseOther.cs"]), allSuites);
    Equal(Select([helper, "scripts/Checking/VerifyReports.cs"]), allSuites);
    Equal(Select(release, "push"), allSuites);
    Equal(Select(release, "workflow_dispatch"), allSuites);

    var additional = new Dictionary<string, HashSet<string>>(suiteInputs, StringComparer.Ordinal)
    {
        ["audit"] = new(suiteInputs["audit"], StringComparer.Ordinal) { checker, helper, tests }
    };
    Equal(VerificationSelection.Select(additional, [tests]), ["audit"]);
    foreach (var script in new[] { checker, helper })
        Equal(VerificationSelection.Select(additional, [script]), ["audit", "core-replay"]);
    additional["blockers"] = new(suiteInputs["blockers"], StringComparer.Ordinal) { checker, helper, tests };
    foreach (var script in new[] { checker, helper, tests })
        Equal(VerificationSelection.Select(additional, [script]), allSuites);
});
Test("proof and transitive imports", () =>
{
    Equal(Select(["Examples/Proofs/Countdown.lean"]), ["cli", "cli-binding", "contracts", "fsharp", "loops"]);
    Equal(Select(["Tests/Support.lean"]), allSuites);
    Equal(Select(["Tests/UnsafeCallEvidence.lean"]), ["core", "unsafe"]);
    // A proof a documented command verifies changes what that command prints.
    Require(Select(["Examples/Proofs/PastEnd.lean"]).Contains("docs"),
        "A proof the getting-started walkthrough verifies does not select the docs suite");
});
Test("dynamic proof paths", () =>
{
    bool Owns(string path, string suite) => Select([path]).Contains(suite);
    Require(Owns("Examples/Proofs/Negate64.lean", "integer"), "Missing integer proof owner");
    Require(Owns("Examples/Proofs/GenericIdentity.lean", "contracts"), "Missing generic proof owner");
    Require(Owns("Examples/Proofs/GenericIdentityTwoCalls.lean", "generics"), "Missing two-call generic proof owner");
    Require(Owns("Examples/Proofs/ConstructorValue.lean", "fsharp"), "Missing F# proof owner");
});
Test("shared unknown and workflow inputs", () =>
{
    foreach (var path in new[] { "CIL/Safety/Memory.lean", "CIL/Semantics.lean", "CIL.lean",
        "CIL/OleanAudit.lean", "CIL/SIMD/Availability.lean", "Extractor/UnsafeModels.cs",
        "Extractor/LeanEmitter.cs", "Extractor/ContractInterface.cs", "Extractor/NewCore.cs",
        "global.json", "Examples/Assembly/SkipInitialization.cs", "Tests/NewTest.cs",
        ".github/workflows/verification.yml", ".github/workflows/consumer.yml", "scripts/SelectVerification.cs" })
        Equal(Select([path]), allSuites);
});
Test("dependency-aware selection narrows isolated CIL, StrictBinding and Extractor subsystems", () =>
{
    var embedding = Select(["CIL/Embedding/Tactic.lean"]);
    Require(embedding.Contains("core") && embedding.Contains("docs") && embedding.Length < allSuites.Length / 2,
        "Opt-in embedding module should select only its importers and docs: " + string.Join(", ", embedding));
    var embeddingStep = Select(["CIL/Safety/Embedding/Step.lean"]);
    Require(embeddingStep.Contains("core") && embeddingStep.Contains("docs") &&
        embeddingStep.Length < allSuites.Length / 2,
        "Opt-in embedding safety module should select only its importers and docs: " +
        string.Join(", ", embeddingStep));
    var allocation = Select(["CIL/Safety/AllocationRefinement.lean"]);
    Require(allocation.Contains("core") && allocation.Contains("docs") && allocation.Length < allSuites.Length / 2,
        "Opt-in allocation refinement should select only its importers and docs: " + string.Join(", ", allocation));
    var loops = Select(["CIL/Safety/LoopScaffold.lean"]);
    foreach (var expected in new[] { "core", "docs", "loops", "outlines", "outlines-components", "gates", "pool" })
        Require(loops.Contains(expected), "LoopScaffold selection missed " + expected);
    Require(loops.Length < allSuites.Length, "LoopScaffold selection should stay narrower than all suites");
    var aes = Select(["CIL/SIMD/AES.lean"]);
    Equal(aes, ["core", "core-packages", "core-replay", "dispatch", "divrem", "docs", "evidence",
        "evidence-calls", "evidence-memory", "exportsprofiles", "gates", "intrinsics", "intrinsics-operands",
        "intrinsics-transfers", "templates", "unsafe", "unsafe-spans"]);
    Equal(Select(["CIL/SIMD/Sha3.lean"]), aes);
    var strict = Select(["StrictBinding/Bind.lean"]);
    foreach (var expected in new[] { "assemblies", "audit", "cli", "core", "docs", "imports", "workspace",
        "exports", "exportsfull", "exportsprofiles" })
        Require(strict.Contains(expected), "StrictBinding selection missed " + expected);
    Require(!strict.Contains("division") && !strict.Contains("outlines") && !strict.Contains("intrinsics"),
        "StrictBinding selection included unrelated suites");
    Equal(Select(["Extractor/ExceptionLint.cs"]), ["blockers", "cli", "cli-binding", "docs"]);
    Equal(Select(["Extractor/Blockers.cs"]), ["blockers", "cli", "cli-binding", "docs"]);
    Equal(Select(["Extractor/ProofOutlineLoops.cs"]),
        ["blockers", "cli", "cli-binding", "core", "core-packages", "core-replay", "docs",
            "loops", "outlines", "outlines-components"]);
    Equal(Select(["Extractor/TemplateEmitter.cs"]),
        ["blockers", "cli", "cli-binding", "core", "core-packages", "core-replay", "docs",
            "gates", "pool", "templates"]);
    Equal(Select(["Extractor/ProofGates.cs"]),
        ["blockers", "cli", "cli-binding", "core", "core-packages", "core-replay", "docs",
            "gates"]);
    var contractExport = Select(["Extractor/ContractExportManifest.cs"]);
    foreach (var expected in new[] { "blockers", "cli", "core", "docs", "evidence", "imports",
        "exports", "exportsfull", "exportstyped" })
        Require(contractExport.Contains(expected), "ContractExportManifest selection missed " + expected);
    Require(!contractExport.Contains("division") && !contractExport.Contains("intrinsics"),
        "ContractExportManifest selection included unrelated suites");
    // Deleted or unknown opt-in CIL files fall back conservatively to all suites.
    Equal(Select(["CIL/Safety/Embedding/Deleted.lean"]), allSuites);
    // Main and manual runs still execute every automatic suite even for narrowed subsystems.
    Equal(Select(["Extractor/ExceptionLint.cs"], "push"), allSuites);
    Equal(Select(["StrictBinding/Bind.lean"], "workflow_dispatch"), allSuites);
});
Test("other workflows do not rerun suites", () =>
{
    Equal(Select([".github/workflows/arm64-hardware.yml", ".github/workflows/runtime-profiles.yml"]),
        []);
    Equal(Select([".github/workflows/arm64-hardware.yml", "Tests/Loops.cs"]), ["loops"]);
});
Test("multiple changes and deleted paths", () =>
{
    Equal(Select(["README.md", "Tests/Loops.cs", "Tests/Division.cs"]),
        ["division", "docs", "loops"]);
    Equal(Select(["Tests/Deleted.cs"]), allSuites);
});
Test("partitioned suites run each fixture mode once", () =>
{
    string[] Modes(string script) => VerificationSuites.Independent
        .Where(suite => suite.Script == "Tests/" + script + ".cs")
        .Select(suite => string.Join(" ", suite.Arguments ?? []))
        .Order(StringComparer.Ordinal).ToArray();
    Equal(Modes("ExactIntrinsics"), ["--execution", "--operands", "--transfers"]);
    Equal(Modes("MultiAssembly"), ["", "--binding"]);
    Equal(Modes("CliVerification"), ["--basic", "--binding"]);
    var checks = VerificationSuites.ReplayChecks.Concat(VerificationSuites.PackageChecks).ToArray();
    Require(checks.Select(check => check.Script).Distinct(StringComparer.Ordinal).Count() == checks.Length,
        "A fixture runs twice in the replay or package partitions");
    foreach (var (name, fixtures) in new[]
        {
            (VerificationSuites.Replay, VerificationSuites.ReplayChecks),
            (VerificationSuites.Packages, VerificationSuites.PackageChecks)
        })
        foreach (var fixture in fixtures)
            Require(suiteInputs[name].Contains(fixture.Script) && File.Exists(Path.Combine(root, fixture.Script)),
                $"Missing input {fixture.Script} for {name}");
});
Test("every registered suite has its entry point", () =>
{
    Equal(VerificationSuites.Names().Order(StringComparer.Ordinal), registeredSuites);
    Require(VerificationSuites.Names().Distinct(StringComparer.Ordinal).Count() == VerificationSuites.Names().Length,
        "A suite name is registered twice");
    foreach (IndependentSuite suite in VerificationSuites.Independent)
        Require(File.Exists(Path.Combine(root, suite.Script)), "No entry point: " + suite.Name);
    foreach (var (suite, inputs) in suiteInputs)
        Require(inputs.Count > 0, "No entry point: " + suite);
});
void MustReject(Action action)
{
    try { action(); }
    catch (ArgumentException) { return; }
    catch (InvalidDataException) { return; }
    catch (InvalidOperationException) { return; }
    throw new InvalidOperationException("Invalid export routing/coverage was accepted.");
}
Test("independent export cohort map preserves 15 leaves, 51 base cases and one discovery completion", () =>
{
    Dictionary<string, (string Cohort, string[] Cases)> expected = new(StringComparer.Ordinal)
    {
        ["exports"] = ("core", ["core.unrelated", "core.definition", "core.wrapper-true", "core.publication",
            "core.caller", "audit.proof-source", "audit.wrapper-artifact", "discovery.fixture",
            "core.internal", "core.instance", "core.generic", "core.virtual", "core.static-values",
            "core.initialized", "core.imports", "core.profile", "core.reference",
            "core.bundle-location", "core.framework-change", "core.interface-text", "core.duplicate",
            "core.partial-publication", "core.body-rebuild", "core.published-closure", "core.incorrect-post",
            "core.revised-contract"]),
        ["exportsprotected"] = ("protected", ["protected.publication", "protected.caller", "protected.visibility"]),
        ["exportsresolution"] = ("resolution", ["resolution.same-files", "resolution.changed-file",
            "resolution.rewritten-artifact"]),
        ["exportsfull"] = ("full", ["full.consumer-explicit", "full.consumer-repeat", "full.artifact-mode",
            "full.ordinary", "full.pair", "full.missing-bundle", "full.inventory-bytes", "full.producer-bytes",
            "full.unrecorded-olean", "full.deployed-dll", "full.stale-closure", "full.statement-digest",
            "full.extra-premise", "full.producer-true", "full.producer-definition", "full.composition-true"]),
        ["exportsmutations"] = ("mutations", ["full.ordinary-artifact", "full.consumer-artifact",
            "full.consumer-source", "full.consumer-shadow"]),
        ["exportsstatics"] = ("statics", []),
        ["exportsfullstatics"] = ("fullstatics", []),
        ["exportstransitive"] = ("transitive", []),
        ["exportstransitiveoutcomes"] = ("transitiveoutcomes", []),
        ["exportstyped"] = ("typed", []),
        ["exportsderived"] = ("derived", []),
        ["exportsinitialized"] = ("initialized", []),
        ["exportsprofiles"] = ("profiles", []),
        ["exportsassumed"] = ("assumed", []),
        ["exportslocal"] = ("local", [])
    };
    void ExactPlan(IEnumerable<ExportSuite> plan)
    {
        ExportSuite[] actual = plan.ToArray();
        Equal(actual.Select(entry => entry.Name).Order(StringComparer.Ordinal),
            expected.Keys.Order(StringComparer.Ordinal));
        foreach (ExportSuite entry in actual)
        {
            Require(entry.Cohort == expected[entry.Name].Cohort, "Wrong cohort: " + entry.Name);
            Equal(entry.Cases, expected[entry.Name].Cases);
            var standalone =
                entry.Cohort is "statics" or "fullstatics" or "transitive" or "transitiveoutcomes" or "typed" or
                    "derived" or "initialized" or "profiles" or "assumed" or "local";

            Require(entry.Standalone == standalone, "Wrong standalone fixture kind: " + entry.Name);
            Require(entry.ChildScript == (entry.Cohort == "core" ? "Tests/ContractDiscovery.cs" : null),
                "Wrong bootstrapped child fixture: " + entry.Name);
            string script = entry.Cohort switch
            {
                "resolution" => "Tests/FullModuleResolution.cs",
                "statics" or "fullstatics" => "Tests/ModularStaticExports.cs",
                "transitive" => "Tests/TransitiveImports.cs",
                "transitiveoutcomes" => "Tests/TransitiveOutcomes.cs",
                "typed" => "Tests/GenericLayoutImports.cs",
                "derived" => "Tests/DerivedContractExports.cs",
                "initialized" => "Tests/InitializedExports.cs",
                "profiles" => "Tests/ProfileFamilies.cs",
                "assumed" => "Tests/AssumedExports.cs",
                "local" => "Tests/LocalAssumedContracts.cs",
                _ => "Tests/ContractExport.cs"
            };
            Require(entry.Script == script,
                "Wrong fixture: " + entry.Name);
            string[] arguments = entry.Cohort switch
            {
                "fullstatics" => ["--full-composition"],
                "resolution" => [],
                _ => standalone ? [] : ["--cohort", entry.Cohort]
            };
            Equal(entry.Arguments, arguments);
        }
    }
    ExportSuite[] all = ExportVerificationSuites.Plan();
    ExactPlan(all);
    string[] baseCases = all.SelectMany(entry => entry.Cases).Where(id => id != "discovery.fixture").ToArray();
    Require(baseCases.Length == 51 && baseCases.Distinct(StringComparer.Ordinal).Count() == 51,
        "Lost or duplicate base behavior");
    Require(all.SelectMany(entry => entry.Cases).Count() == 52 &&
        all.SelectMany(entry => entry.Cases).Distinct(StringComparer.Ordinal).Count() == 52,
        "Lost or duplicate discovery completion");
    Equal(ExportVerificationSuites.DiscoveryArguments("sidecar", "caller-proof", "caller-package", "producer-package",
            "producer-proof", "interface-source"),
        ["sidecar", "caller-proof", "caller-package", "producer-package", "producer-proof", "interface-source"]);
    foreach (ExportSuite omitted in all)
        MustReject(() => ExactPlan(all.Where(entry => entry.Name != omitted.Name)));
    static bool OnlyFullCases(ExportSuite entry) =>
        entry.Cases.Length != 0 && entry.Cases.All(id => id.StartsWith("full.", StringComparison.Ordinal));
    Equal(ExportVerificationSuites.FullPlan().Select(entry => entry.Name),
        all.Where(OnlyFullCases).Select(entry => entry.Name));
    Equal(ExportVerificationSuites.FullPlan().Select(entry => entry.Cohort).Order(StringComparer.Ordinal),
        new[] { "full", "mutations" }.Order(StringComparer.Ordinal));
    foreach (ExportSuite entry in all)
    {
        if (!entry.Standalone && entry.Cohort != "resolution")
            Require(ExportVerificationSuites.Select(entry.Arguments) == entry.Cohort, "Wrong ContractExport dispatch");
        if (OnlyFullCases(entry))
            Require(ExportVerificationSuites.Select(["--cohort", entry.Cohort], full: true) == entry.Cohort,
                "Wrong full dispatch");
    }
});
Test("export coverage detects each omitted completion and invalid selection", () =>
{
    Require(ExportVerificationSuites.Select([]) is null && ExportVerificationSuites.Select([], full: true) is null,
        "Default standalone must aggregate leaves");
    foreach (string[] invalid in new string[][] {
        ["--cohort"], ["--cohort", "unknown"], ["--cohort", "core", "--cohort", "core"], ["core"],
        ["--cohort", "resolution"], ["--cohort", "statics"], ["--cohort", "fullstatics"], ["--cohort", "transitive"],
        ["--cohort", "transitiveoutcomes"], ["--cohort", "typed"], ["--cohort", "derived"] })
        MustReject(() => ExportVerificationSuites.Select(invalid));
    string[] nonFullCohorts =
        ["core", "protected", "resolution", "statics", "fullstatics", "transitive", "transitiveoutcomes",
            "typed", "derived", "unknown"];

    foreach (string cohort in nonFullCohorts)
    {
        Require(!ExportVerificationSuites.IsFull(cohort),
            "Standalone or unknown cohort entered full verification: " + cohort);
        MustReject(() => ExportVerificationSuites.Select(["--cohort", cohort], full: true));
    }
    ExportSuite[] all = ExportVerificationSuites.Plan();
    MustReject(() => ExportVerificationSuites.Validate([]));
    MustReject(() => ExportVerificationSuites.Validate(all.Append(all[0])));
    MustReject(() => ExportVerificationSuites.Validate([all[0] with { Cases = [] }]));
    foreach (ExportSuite entry in all)
    {
        if (entry.Standalone)
        {
            MustReject(() => new ExportCaseLedger(entry.Cohort));
            MustReject(() => ExportVerificationSuites.Validate([entry with { Cases = ["untracked-standalone-case"] }]));
            continue;
        }
        foreach (string omitted in entry.Cases)
        {
            ExportCaseLedger incomplete = new(entry.Cohort);
            foreach (string id in entry.Cases.Where(id => id != omitted)) incomplete.CompleteCase(id);
            MustReject(incomplete.Finish);
        }
        ExportCaseLedger complete = new(entry.Cohort);
        foreach (string id in entry.Cases) complete.CompleteCase(id);
        complete.Finish();
        MustReject(() => complete.CompleteCase(entry.Cases[0]));
        MustReject(() => complete.CompleteCase("not-a-registered-case"));
    }
});
Test("export leaf selection, strict files and shared inputs", () =>
{
    string[] exports =
        ExportVerificationSuites.Plan().Select(entry => entry.Name).Order(StringComparer.Ordinal).ToArray();
    string[] bootstrap = ExportVerificationSuites.Plan()
        .Where(entry => !entry.Standalone && entry.Cohort != "resolution")
        .Select(entry => entry.Name).Order(StringComparer.Ordinal).ToArray();
    bool Selects(string path, string suite) =>
        Select([path]).Contains(suite, StringComparer.Ordinal);
    foreach (string name in exports)
        Require(allSuites.Contains(name, StringComparer.Ordinal), "Missing selected export leaf: " + name);
    foreach (string name in bootstrap)
        Require(Selects("Tests/ContractExport.cs", name), "Bootstrap change lost " + name);
    foreach (ExportSuite entry in ExportVerificationSuites.FullPlan())
        Require(Selects("Tests/FullImportVerification.cs", entry.Name), "Full change lost " + entry.Name);
    Equal(Select(["scripts/CI/ExportVerificationSuites.cs"]), allSuites);
    Equal(Select(["scripts/CI/VerificationSuites.cs"]), allSuites);
    Equal(Select(["scripts/VerificationWorkflow.cs"]), allSuites);
    Equal(Select(["scripts/CI/VerificationSteps.cs"]), allSuites);
    Equal(Select(["Tests/ModularStaticExports.cs"]).Order(StringComparer.Ordinal),
        ["exportsfullstatics", "exportsstatics"]);
    Equal(Select(["Tests/TransitiveImports.cs"]), ["exportstransitive"]);
    Equal(Select(["Tests/ContractDiscovery.cs"]), ["exports"]);
    Equal(Select(["Tests/GenericLayoutImports.cs"]), ["exportstyped"]);
    string[] typedFixtures =
        ["TypedImportInterface", "TypedIdentityProof", "TypedCopyProof", "TypedIdentityCaller", "TypedCopyCaller",
            "TypedChainCaller"];
    foreach (string name in typedFixtures)
        Equal(Select(["Tests/ContractImports/" + name + ".lean"]), ["exportstyped"]);
    Equal(Select(["Tests/DerivedContractExports.cs"]), ["exportsderived"]);
    Equal(Select(["Tests/InitializedExports.cs"]), ["exportsinitialized"]);
    Equal(Select(["Tests/ProfileFamilies.cs"]), ["exportsprofiles"]);
    Equal(Select(["Tests/AssumedExports.cs"]), ["exportsassumed"]);
    Equal(Select(["Tests/ContractImports/SpanCallerProof.lean"]), ["exportsassumed"]);
    Equal(Select(["Tests/LocalAssumedContracts.cs"]), ["exportslocal"]);
    foreach (var name in new[] { "LocalAddOneProof", "LocalVacuous", "LocalNeverProof", "LocalInlineNeverProof",
        "LocalTrivialCaller", "LocalOfNatNeverProof", "LocalShadowProgram", "LocalShadowNeverProof",
        "LocalFalseImports", "LocalFalseImportsProof" })
        Equal(Select(["Tests/ContractImports/" + name + ".lean"]), ["exportslocal"]);
    foreach (var name in new[] { "ProfileFamilyContract", "ProfileFamilyProof", "ProfileFamilyCaller" })
        Equal(Select(["Tests/ContractImports/" + name + ".lean"]), ["exportsprofiles"]);
    string[] derivedFixtures =
        ["DerivedInterface", "DerivedPercentProof", "DerivedAddProof", "DerivedShiftCaller", "DerivedSumCaller"];
    foreach (string name in derivedFixtures)
        Equal(Select(["Tests/ContractImports/" + name + ".lean"]),
            name is "DerivedInterface" or "DerivedPercentProof"
                ? ["exportsderived", "exportstransitiveoutcomes"] : ["exportsderived"]);
    Equal(Select(["Tests/TransitiveOutcomes.cs"]), ["exportstransitiveoutcomes"]);
    Equal(Select(["Tests/StagedBundleMutation.cs"]), ["exportstransitive"]);
    Require(Select(["Tests/ImportedLayouts.lean"]).Contains("evidence", StringComparer.Ordinal),
        "Imported-layout model evidence lost its existing suite owner");
    Equal(VerificationSelection.Schedule(exports).Order(StringComparer.Ordinal), exports);
    string runner = File.ReadAllText(Path.Combine(root, "scripts/Test.cs"));
    Require(runner.Contains("FixtureCommand(script, arguments, preparedFixtures.Contains(script))",
            StringComparison.Ordinal),
        "Runner lost fixture argument forwarding; command behavior is covered by Tests/BuildReuse.cs");
    Require(runner.Contains("ExportVerificationSuites.Plan()", StringComparison.Ordinal) &&
        runner.Contains("projects.Distinct(StringComparer.Ordinal)", StringComparison.Ordinal),
        "Runner lost export leaf registration or build deduplication");
    Require(!runner.Contains("if (name == \"exports\")", StringComparison.Ordinal) &&
        !runner.Contains("projects.Add(\"Tests/ModularStaticExports.cs\")", StringComparison.Ordinal),
        "Old nested static suite remains");
    string standalone = File.ReadAllText(Path.Combine(root, "Tests/ContractExport.cs"));
    bool Has(string text) => standalone.Contains(text, StringComparison.Ordinal);
    Require(Has("foreach (ExportSuite entry in ExportVerificationSuites.Plan())") && Has(".. entry.Arguments"),
        "Standalone lost exact leaf dispatch");
    Require(!Has("\"Tests/TransitiveImports.cs\""), "Old nested transitive suite remains");
    Require(!Has("\"Tests/GenericLayoutImports.cs\""), "Old nested typed suite remains");
    Require(!Has("\"Tests/ContractDiscovery.cs\"") &&
        Has("ExportVerificationSuites.DiscoveryArguments(") &&
        Has("sidecar, callerProof, callerPackage, package, proof, contractSource)"),
        "Discovery lost its selected six-argument child dispatch");
});
Test("a missing registered export fixture fails selection", () =>
{
    string isolated = Path.Combine(root, "artifacts", "MissingExportFixture-" + Guid.NewGuid().ToString("N"));
    Directory.CreateDirectory(Path.Combine(isolated, "Tests"));
    try
    {
        File.WriteAllText(Path.Combine(isolated, "Tests/ContractExport.cs"), "");
        // Each fixture in registration order must be reported missing before the next one is checked.
        (string Fixture, string Kind)[] fixtures =
        [
            ("Tests/ContractDiscovery.cs", "discovery child"),
            ("Tests/FullModuleResolution.cs", "resolution"),
            ("Tests/ModularStaticExports.cs", "standalone static"),
            ("Tests/TransitiveImports.cs", "standalone transitive"),
            ("Tests/TransitiveOutcomes.cs", "standalone transitive outcomes"),
            ("Tests/GenericLayoutImports.cs", "standalone typed"),
            ("Tests/DerivedContractExports.cs", "standalone derived"),
            ("Tests/InitializedExports.cs", "standalone initialized")
        ];
        foreach ((string fixture, string kind) in fixtures)
        {
            string? rejection = null;
            try { VerificationSelection.SuiteInputs(isolated); }
            catch (InvalidDataException error) { rejection = error.Message; }
            Require(rejection == "Missing registered export fixture: " + fixture,
                "A missing " + kind + " fixture was silently skipped: " + rejection);
            File.WriteAllText(Path.Combine(isolated, fixture), "");
        }
    }
    finally { Directory.Delete(isolated, recursive: true); }
});
Test("consumer fixture only runs for its inputs and complete runs", () =>
{
    foreach (var path in new[] { ".github/workflows/consumer.yml", ".github/workflows/verification.yml",
        ".github/actions/setup/action.yml", "Examples/Gates/Proofs/Add.lean", "scripts/ConsumerWorkflow.cs",
        "scripts/CI/ConsumerJobs.cs", "scripts/CI/ConsumerHooks.cs", "scripts/ConsumerFixture.cs",
        "scripts/CI/ActionsApi.cs", "scripts/CI/ConsumerArtifacts.cs", "scripts/FindConsumerArtifacts.cs",
        "scripts/CI/ConsumerReuse.cs", "scripts/CI/CertifiedLibraryArchive.cs",
        "scripts/CI/ParallelZstandardStream.cs",
        "scripts/Toolchain.cs", "scripts/CI/ElanInstaller.cs", "scripts/CI/ToolchainArchive.cs",
        "scripts/LibraryArchive.cs", "Extractor/ProofGates.cs", "Tests/GatePlans.cs" })
        Require(VerificationSelection.ConsumerFixture("pull_request", [path]) && Select([path]).Length > 0,
            "Consumer fixture would skip " + path);
    Require(!VerificationSelection.ConsumerFixture("pull_request", ["docs/CLI.md", "Tests/Loops.cs"]),
        "Unrelated changes should skip the consumer fixture");
    foreach (var trigger in new[] { "push", "workflow_dispatch" })
        Require(VerificationSelection.ConsumerFixture(trigger, []), "Missing fixture for " + trigger);
});
Test("required check, all 9216 job status combinations", () =>
{
    var workflow = File.ReadAllText(Path.Combine(root, ".github/workflows/verification.yml")).ReplaceLineEndings("\n");
    Require(workflow.TrimEnd().EndsWith("run: dotnet run --file scripts/SelectVerification.cs -- --require-success",
        StringComparison.Ordinal), "Missing required verification check.");
    foreach (var (key, source) in new[] {
        ("SELECT_RESULT", "select.result"), ("HAS_SUITES", "select.outputs.has-suites"),
        ("HAS_CONSUMER", "select.outputs.has-consumer"), ("PREPARE_RESULT", "prepare.result"),
        ("TOOLS_RESULT", "tools.result"), ("SUITES_RESULT", "suites.result"), ("CONSUMER_RESULT", "consumer.result")
    })
        Require(workflow.Contains(key + ": ${{ needs." + source + " }}"), "Missing status for " + key);
    int count = 0;
    string[] statuses = ["success", "failure", "cancelled", "skipped"];
    foreach (var planned in statuses)
    foreach (var selected in new[] { "true", "false", "" })
    foreach (var fixture in new[] { "true", "false", "" })
    foreach (var prepared in statuses)
    foreach (var tools in statuses)
    foreach (var result in statuses)
    foreach (var consumer in statuses)
    {
        var expected = planned == "success" && (selected, fixture, prepared, tools, result, consumer) is
            ("true", "true", "success", "success", "success", "success") or
            ("true", "false", "success", "success", "success", "skipped") or
            ("false", "false", "skipped", "skipped", "skipped", "skipped");
        bool passed = VerificationSelection.Passed(key => key switch
        {
            "SELECT_RESULT" => planned, "HAS_SUITES" => selected, "HAS_CONSUMER" => fixture,
            "PREPARE_RESULT" => prepared, "TOOLS_RESULT" => tools, "SUITES_RESULT" => result,
            "CONSUMER_RESULT" => consumer, _ => throw new InvalidDataException("Unexpected input " + key)
        });
        Require(passed == expected,
            $"Unexpected verdict for {planned}/{selected}/{fixture}/{prepared}/{tools}/{result}/{consumer}");
        count++;
    }
    Require(count == 9216, "Incomplete verification result matrix.");
});
Test("certified library binding, main republication and observability", () =>
{
    string workflow = File.ReadAllText(Path.Combine(root, ".github/workflows/verification.yml"));
    const string publish = "if: steps.certify.outputs.reused != 'true' || " +
        "(github.event_name == 'push' && github.ref == 'refs/heads/main') || " +
        "needs.select.outputs.has-consumer == 'true'";
    Require(workflow.AsSpan().Count(publish.AsSpan()) == 2,
        "Both packaging and upload must run for main and the consumer fixture after library reuse.");
    const string dollar = "$";
    foreach (string text in new[] {
        "needs: [select, prepare, tools]", "needs: [select, prepare, tools, suites, consumer]",
        "uses: ./.github/workflows/consumer.yml", "manifest: Examples/Gates/leancil.gates.json",
        "if: needs.select.outputs.has-consumer == 'true'",
        "artifact-ids: " + dollar + "{{ needs.consumer.outputs.results-id }}",
        "build: scripts/ConsumerFixture.cs", "after-group: scripts/ConsumerFixture.cs",
        "run: dotnet run --file scripts/ConsumerFixture.cs -- report-id",
        "run: dotnet run --file scripts/ConsumerFixture.cs -- report",
        "artifact-ids: " + dollar + "{{ needs.tools.outputs.artifact-id }}", "LEANCIL_PREBUILT_TOOLS: true",
        "LEANCIL_CERTIFIED_LIBRARY_SHA256: " + dollar + "{{ needs.prepare.outputs.manifest-sha256 }}",
        "artifact-ids: " + dollar + "{{ needs.prepare.outputs.artifact-id }}",
        "toolchain-artifact-id: " + dollar + "{{ steps.toolchain-artifact.outputs.artifact-id }}",
        "toolchain-sha256: " + dollar + "{{ steps.pack-toolchain.outputs.sha256 }}",
        "toolchain-pin-sha256: " + dollar + "{{ steps.pack-toolchain.outputs.pin-sha256 }}",
        "artifact-ids: " + dollar + "{{ needs.prepare.outputs.toolchain-artifact-id }}",
        "TOOLCHAIN_SHA256: " + dollar + "{{ needs.prepare.outputs.toolchain-sha256 }}",
        "TOOLCHAIN_PIN_SHA256: " + dollar + "{{ needs.prepare.outputs.toolchain-pin-sha256 }}",
        "run-id: " + dollar + "{{ needs.prepare.outputs.artifact-run-id }}",
        "artifact-id: " + dollar + "{{ steps.library-artifact.outputs.artifact-id || " +
            "steps.donor.outputs.artifact-id }}",
        "artifact-run-id: " + dollar + "{{ steps.library-artifact.outputs.artifact-id && github.run_id || " +
            "steps.donor.outputs.run-id }}",
        "run: dotnet run --file scripts/VerificationWorkflow.cs -- prepare",
        "run: dotnet run --file scripts/VerificationWorkflow.cs -- compare",
        "run: dotnet run --file scripts/VerificationWorkflow.cs -- authenticate",
        "run: dotnet run --file scripts/VerificationWorkflow.cs -- run",
        "path: " + dollar + "{{ runner.temp }}/verification-tools",
        "FIXTURE_CHECKSUMS_SHA256: " + dollar + "{{ needs.tools.outputs.fixture-checksums-sha256 }}",
        "PRECOMPILED: " + dollar + "{{ !contains(matrix.suites, 'blockers') && !contains(matrix.suites, 'outlines') }}",
        "REVIEWED_PRODUCER: " + dollar + "{{ steps.donor.outputs.reviewed-producer }}",
        "name: verification-results-" + dollar + "{{ matrix.suite }}-" + dollar + "{{ github.run_attempt }}",
        // A job measures its own proof suites by the group runner's record of when each started.
        "if: " + dollar + "{{ !cancelled() && matrix.proof }}",
        "dotnet artifacts/verification-fixtures/ProofCost/ProofCost.dll measure-suites",
        "--runs artifacts/verification-suites.json",
        "name: proof-cost-head-rows-" + dollar + "{{ matrix.suite }}-" + dollar + "{{ github.run_attempt }}",
        "pattern: proof-cost-head-rows-*",
        // The proof cost job searches the checked-out history and authenticates rows from main.
        "fetch-depth: 12", "Compare proof cost with the nearest published rows",
        "--merge-base \"" + dollar + "BASE\"",
        "BASE: " + dollar + "{{ github.event_name == 'pull_request' && 'HEAD^1' || 'HEAD' }}",
        "--base HEAD^1", "--jobs auto",
        "--repository \"" + dollar + "GITHUB_REPOSITORY\" --workflow verification.yml --downloads \"" +
            dollar + "RUNNER_TEMP/published-rows\"",
        "--commit \"" + dollar + "GITHUB_SHA\"",
        // Later runs find main's rows by this job and artifact name and by the digest the job logs.
        "github.event_name == 'push' && 'Proof cost' || 'Proof cost report'", "needs: [select, suites]",
        "--github-output \"" + dollar + "GITHUB_OUTPUT\"",
        "format('-uncompared-{0}', steps.compare.outputs.uncompared)",
        "name: proof-cost-rows-" + dollar + "{{ github.run_id }}-" + dollar + "{{ github.run_attempt }}",
        "archive-sha256: " + dollar + "{{ steps.pack-library.outputs.archive-sha256 || " +
            "steps.donor.outputs.archive-sha256 }}",
        "ARCHIVE_SHA256: " + dollar + "{{ needs.prepare.outputs.archive-sha256 }}",
        "ARCHIVE_SHA256: " + dollar + "{{ steps.donor.outputs.archive-sha256 }}",
        "DONATED_SHA256: " + dollar + "{{ steps.restored.outcome == 'success' && " +
            "steps.donor.outputs.manifest-sha256 || '' }}",
        "path: artifacts/library-download", "path: artifacts/certified-library.tar.zst",
        "dotnet run --file scripts/TestLibraryArchive.cs",
        "max-parallel: " + VerificationSelection.Runners, "artifacts/verification-traces/",
        "artifacts/verification-suites.json",
        "timeout-minutes: " + dollar + "{{ matrix.timeout }}",
        "VERIFICATION_SUITES: " + dollar + "{{ toJSON(matrix.suites) }}",
        "dotnet artifacts/verification-fixtures/LibraryArchive/LibraryArchive.dll restore" })
        Require(workflow.Contains(text, StringComparison.Ordinal), "Missing workflow binding: " + text);
    var status = File.ReadAllText(Path.Combine(root, ".github/workflows/proof-cost-status.yml"));
    Require(status.Contains("workflow_run:") && status.Contains("github.event.workflow_run.head_sha") &&
        status.Contains("github.event.workflow_run.event == 'pull_request'") &&
        status.Contains("github.event.workflow_run.path == '.github/workflows/verification.yml'") &&
        status.Contains("checks: write") && status.Contains("actions: read") &&
        status.Contains("proof-cost-{attempt}-uncompared-") && status.Contains("conclusion = \"neutral\"") &&
        status.Contains(string.Join(", ", new[] { "libraries" }.Concat(VerificationSuites.ProofSuites)
            .Select(source => $"\"{source}\""))) &&
        !status.Contains("actions/checkout") && !status.Contains("download-artifact"),
        "The neutral check must recognize every proof source without checking out or downloading PR content");
    var cleanup = File.ReadAllText(Path.Combine(root, ".github/workflows/cache-cleanup.yml")).ReplaceLineEndings("\n");
    Require(cleanup.Contains("  push:\n    branches: [main]\n") && cleanup.Contains("  schedule:") &&
        cleanup.Contains("  workflow_dispatch:") && !cleanup.Contains("pull_request"),
        "Sweep PR caches on main pushes, on schedule and on demand without a PR trigger");
    Require(cleanup.Contains("actions: write") && cleanup.Contains("pull-requests: read") &&
        !cleanup.Contains("actions/checkout") && !cleanup.Contains("download-artifact"),
        "Only the trusted workflow may remove closed and expired PR caches");
    // A run measures only its own tree: checking out and verifying a merge base cost a shared runner
    // most of an hour.
    Require(!workflow.Contains("git worktree", StringComparison.Ordinal), "A job checks out a second tree");
    string name = "name: certified-library-" + dollar + "{{ github.run_id }}-" + dollar + "{{ github.run_attempt }}";
    Require(workflow.Split(name, StringSplitOptions.None).Length == 2,
        "Producer artifact name must appear exactly once");
    var suites = workflow[workflow.IndexOf("  suites:", StringComparison.Ordinal)..];
    Require(!suites.Contains("uses: leanprover/lean-action@", StringComparison.Ordinal),
        "Suite jobs must restore the producer toolchain without another installation");
    var downloads = suites[..suites.IndexOf("        id: restore-toolchain", StringComparison.Ordinal)];
    int downloadCount = downloads.Split("uses: actions/download-artifact@").Length - 1;
    Require(downloadCount == 3 && !downloads.Contains("background: true", StringComparison.Ordinal),
        "Suite downloads must finish before another step can rewrite the runner event file");
    const string toolchain = "dotnet run --file scripts/Toolchain.cs -- ";
    Require(workflow.Contains(toolchain + "install") && workflow.Contains(toolchain + "pack") &&
        suites.Contains(toolchain + "restore") && !suites.Contains(toolchain + "install"),
        "The producer installs and packs the toolchain; workers must only restore it");
    var installer = File.ReadAllText(Path.Combine(root, "scripts/CI/ElanInstaller.cs"));
    Require(installer.Contains("/releases/download/v4.2.4/", StringComparison.Ordinal) &&
        installer.Contains("elan-x86_64-unknown-linux-gnu.tar.gz", StringComparison.Ordinal) &&
        installer.Contains("42b94d4244e8353142c456ec0e4ca6528fd898a6c604d4059f494e706e431f63",
            StringComparison.Ordinal), "Elan must bind an exact release archive and digest");
    Require(!workflow.Contains("uses: leanprover/lean-action@", StringComparison.Ordinal) &&
        !installer.Contains("/latest/", StringComparison.Ordinal) &&
        !installer.Contains("/master/", StringComparison.Ordinal),
        "Toolchain preparation must not run a moving elan installer or release");
});
Test("CI and suite scripts reach no repository, package source or path outside this one", () =>
{
    var found = ExternalSources.Scan(root, ExternalSources.CiFiles(root));
    Require(found.Count == 0, "Reaches outside this repository:\n" + string.Join("\n", found));
    Require(!File.Exists(Path.Combine(root, ".gitmodules")), "A submodule pulls in another repository");
    Require(!Directory.GetFiles(root).Any(path =>
            Path.GetFileName(path).Equals("nuget.config", StringComparison.OrdinalIgnoreCase)),
        "A NuGet configuration can name a package source outside this repository");
});
Test("each way to reach another repository is found in a scratch copy of a workflow or script", () =>
{
    string scratch = Path.Combine(Path.GetTempPath(), "leancil-external-" + Guid.NewGuid().ToString("N"));
    string workflowDirectory = Path.Combine(scratch, ".github", "workflows");
    Directory.CreateDirectory(workflowDirectory);
    Directory.CreateDirectory(Path.Combine(scratch, "scripts"));
    try
    {
        string original = File.ReadAllText(Path.Combine(root, ".github/workflows/verification.yml"));
        string copy = Path.Combine(workflowDirectory, "verification.yml");
        File.WriteAllText(copy, original);
        Require(ExternalSources.Scan(scratch, [copy]).Count == 0, "An unchanged copy must pass");
        // Strings are split so that this file does not match its own rules.
        string checkoutStep = ExternalSources.CheckoutStep.Match(original).Value;
        Require(checkoutStep.Length > 0, "The workflow has no checkout step to mutate");
        string indent = checkoutStep[..checkoutStep.IndexOf('-')];
        int stepStart = original.IndexOf(checkoutStep, StringComparison.Ordinal);
        File.WriteAllText(copy, original[..stepStart] + checkoutStep + "\n" + indent + "  with:\n" +
            indent + "    repo" + "sitory: other/owner" + original[(stepStart + checkoutStep.Length)..]);
        int stepLine = original[..stepStart].Count(character => character == '\n') + 3;
        Equal(ExternalSources.Scan(scratch, [copy]),
            [$".github/workflows/verification.yml:{stepLine}: checkout-repository"]);
        string consumer = File.ReadAllText(Path.Combine(root, ".github/workflows/consumer.yml"));
        string called = Path.Combine(workflowDirectory, "consumer.yml");
        foreach (string unpinned in new[] { consumer.Replace("job.workflow_sha", "github.sha"),
            consumer.Replace("job.workflow_repository", "github.repository"),
            consumer.Replace("steps.verifier-source.outputs.revision", "inputs.revision"),
            consumer.Replace("steps.verifier-source.outputs.repository", "github.repository") })
        {
            File.WriteAllText(called, unpinned);
            Require(ExternalSources.Scan(scratch, [called]).Any(rule => rule.EndsWith("checkout-repository")),
                "Only the called workflow's own pinned checkout is allowed");
        }
        var cases = new (string Rule, string File, string Text)[]
        {
            ("fetch-repository", ".github/workflows/mutant.yml",
                "      - run: git cl" + "one https://example.test/a/b.git"),
            ("fetch-repository", ".github/workflows/mutant.yml",
                "      - run: git sub" + "module add https://example.test/a/b"),
            ("fetch-repository", ".github/workflows/mutant.yml", "      - run: gh repo cl" + "one other/owner"),
            ("fetch-repository", "scripts/Mutant.cs", "Run([\"git\", \"cl" + "one\", \"other\"]);"),
            ("package-source", ".github/workflows/mutant.yml",
                "      - run: dotnet restore --sou" + "rce https://feed.test"),
            ("package-source", ".github/workflows/mutant.yml",
                "      - run: dotnet nuget add sou" + "rce https://feed.test"),
            ("nuget-host", "scripts/Mutant.cs", "var feed = \"https://api.nu" + "get.org/v3/index.json\";"),
            ("other-url", ".github/workflows/mutant.yml",
                "      - run: curl https://git" + "hub.com/other/owner/archive/main.tar.gz"),
            ("other-url", "scripts/Mutant.cs", "var api = \"https://api.git" + "hub.com/repos/other/owner\";"),
            ("escape", ".github/workflows/mutant.yml", "          working-directory: ../other"),
            ("escape", ".github/workflows/mutant.yml", "          path: /tmp/other"),
            ("escape", ".github/workflows/mutant.yml", "      - run: cd .. && ls"),
            ("directive", "scripts/Mutant.cs", "#:include ../../other/Shared.cs"),
            ("directive", "scripts/Mutant.cs", "#:project ../../other/Other.csproj"),
            ("directive", "scripts/Mutant.cs", "#:package Other.Package@1.0.0"),
        };
        foreach (var (rule, relative, text) in cases)
        {
            string path = Path.Combine(scratch, relative);
            File.WriteAllText(path, text + "\n");
            Require(ExternalSources.Scan(scratch, [path])
                    .Any(finding => finding.EndsWith(": " + rule, StringComparison.Ordinal)),
                "Not found as " + rule + ": " + text);
        }
    }
    finally { Directory.Delete(scratch, recursive: true); }
});
Console.WriteLine($"All {checks} selection checks passed.");

/// <summary>Finds where workflows and suite scripts reach code or packages outside this repository.</summary>
static partial class ExternalSources
{
    /// <summary>Packages a script may reference; every other package is a source outside this repository.</summary>
    static readonly string[] AllowedPackages = ["Mono.Cecil"];

    /// <summary>Accepted findings by file and rule, with why each cannot reach another repository.</summary>
    static readonly Dictionary<(string File, string Rule), string> Exempt = new()
    {
        [("scripts/Consumer/WorkspaceAndComponents.cs", "fetch-repository")] =
            "clones the dependency directories of the repository under verification into a scratch workspace",
        [("scripts/CI/CertifiedLibraryDonor.cs", "other-url")] =
            "compares a pull request side with this repository by the API URL that run metadata gives",
        [("scripts/CI/ActionsApi.cs", "other-url")] =
            "reads only this repository via the API and sends no token to download redirects",
        [("scripts/TestFindCertifiedLibrary.cs", "other-url")] =
            "uses other and forked repositories as fixtures that donor selection must reject",
        [("Tests/CompilerCoverage.cs", "nuget-host")] =
            "the advisory latest run reads the compiler package index and builds no repository",
        [("Tests/ContractDiscovery.cs", "package-source")] =
            "restores from a feed directory the test creates in its own scratch folder",
    };

    [GeneratedRegex(@"^\s*(-\s+)?repository\s*:")]
    private static partial Regex CheckoutRepository { get; }

    [GeneratedRegex(@"\bgit\s+(clone|submodule|remote\s+add)\b|\bgh\s+repo\s+clone\b|""(clone|submodule)""")]
    private static partial Regex FetchRepository { get; }

    [GeneratedRegex(@"(?m)^( *)- uses: actions/checkout@.*$")]
    internal static partial Regex CheckoutStep { get; }

    [GeneratedRegex(@"--sourc[e]\b|\bnuget\s+add\s+sourc[e]\b|<add\s+key=", RegexOptions.IgnoreCase)]
    private static partial Regex PackageSource { get; }

    [GeneratedRegex(@"nuget\.org", RegexOptions.IgnoreCase)]
    private static partial Regex NugetHost { get; }

    [GeneratedRegex(@"github\.com/(?!NethermindEth/LeanCIL[/""]|leanprover/elan/releases/download/v4\.2\.4/)")]
    private static partial Regex OtherRepositoryUrl { get; }

    [GeneratedRegex(@"(path|working-directory)\s*:\s*['""]?(\.\.|/|~|[A-Za-z]:)|\bcd\s+\.\.")]
    private static partial Regex WorkflowEscape { get; }

    [GeneratedRegex(@"^#:(include|project)\s+(\S+)")]
    private static partial Regex PathDirective { get; }

    [GeneratedRegex(@"^#:package\s+([^@\s]+)")]
    private static partial Regex PackageDirective { get; }

    /// <summary>Every workflow and every script or test source that a suite runs.</summary>
    internal static IEnumerable<string> CiFiles(string root) =>
        new[] { ".github/workflows/*.yml", ".github/workflows/*.yaml", "Tests/*.cs" }
            .SelectMany(pattern => Directory.GetFiles(Path.Combine(root, Path.GetDirectoryName(pattern)!),
                Path.GetFileName(pattern)))
            .Concat(Directory.GetFiles(Path.Combine(root, "scripts"), "*.cs", SearchOption.AllDirectories))
            .Concat(Directory.GetFiles(Path.Combine(root, ".github/actions"), "action.yml",
                SearchOption.AllDirectories));

    /// <summary>One finding per rule broken on a line, as file:line: rule. Cost is linear in total lines.</summary>
    internal static List<string> Scan(string root, IEnumerable<string> files)
    {
        var found = new List<string>();
        foreach (string file in files)
        {
            string relative = Path.GetRelativePath(root, file).Replace('\\', '/');
            bool workflow = relative.StartsWith(".github/", StringComparison.Ordinal);
            string[] lines = File.ReadAllLines(file);
            bool calledWorkflow = relative == ".github/workflows/consumer.yml" &&
                lines.Any(line => line.Trim() == "SOURCE: ${{ job.workflow_repository }}") &&
                lines.Any(line => line.Trim() == "REVISION: ${{ job.workflow_sha }}");
            for (int index = 0; index < lines.Length; index++)
            {
                // Only the checked identity of the workflow defining this job may select a second repository.
                if (calledWorkflow &&
                    lines[index].Trim() == "repository: ${{ steps.verifier-source.outputs.repository }}" &&
                    lines.ElementAtOrDefault(index + 1)?.Trim() == "ref: ${{ steps.verifier-source.outputs.revision }}")
                    continue;
                foreach (string rule in Broken(root, file, workflow, lines[index]))
                    if (!Exempt.ContainsKey((relative, rule))) found.Add($"{relative}:{index + 1}: {rule}");
            }
        }
        return found;
    }

    private static IEnumerable<string> Broken(string root, string file, bool workflow, string line)
    {
        if (workflow && CheckoutRepository.IsMatch(line)) yield return "checkout-repository";
        if (workflow && WorkflowEscape.IsMatch(line)) yield return "escape";
        if (FetchRepository.IsMatch(line)) yield return "fetch-repository";
        if (PackageSource.IsMatch(line)) yield return "package-source";
        if (NugetHost.IsMatch(line)) yield return "nuget-host";
        if (OtherRepositoryUrl.IsMatch(line)) yield return "other-url";
        var path = PathDirective.Match(line);
        string? target = path.Success
            ? Path.GetFullPath(Path.Combine(Path.GetDirectoryName(file)!, path.Groups[2].Value)) : null;
        if (target is not null && !Within(root, target)) yield return "directive";
        var package = PackageDirective.Match(line);
        if (package.Success && !AllowedPackages.Contains(package.Groups[1].Value)) yield return "directive";
    }

    private static bool Within(string root, string path) =>
        path.StartsWith(Path.GetFullPath(root).TrimEnd(Path.DirectorySeparatorChar) + Path.DirectorySeparatorChar,
            StringComparison.Ordinal);
}

/// <summary>The patterns that read job names and steps of the verification workflow.</summary>
static partial class WorkflowPatterns
{
    /// <summary>A job name: its first suite, then the count of the suites packed with it.</summary>
    [GeneratedRegex(@"\A[a-z+-]+(\+\d+more)?\z")]
    internal static partial Regex JobName { get; }
}
