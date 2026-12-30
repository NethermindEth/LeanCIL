using System.Diagnostics;
using System.Text.Json;
using System.Text.RegularExpressions;

partial class Program
{
    static void CheckConsumerComponents(string[] args)
    {
        var measure = args.Contains("--measure", StringComparer.Ordinal);
        var configurationReuse = args.Contains("--configuration-reuse", StringComparer.Ordinal);
        var compileCheck = args.Contains("--compile-check", StringComparer.Ordinal);
        var cli = new[] { "dotnet", args.FirstOrDefault(argument =>
            argument is not ("--measure" or "--configuration-reuse" or "--compile-check")) ?? ExtractorPath };
        var directory = At("artifacts/Components-" + Guid.NewGuid().ToString("N")[..16]);
        var assemblyRoot = Path.Combine(directory, "Assembly");
        var package = Path.Combine(directory, "Package");
        Directory.CreateDirectory(assemblyRoot);
        Directory.CreateDirectory(package);
        File.WriteAllText(Path.Combine(assemblyRoot, "Components.csproj"), """
        <Project Sdk="Microsoft.NET.Sdk">
          <PropertyGroup><TargetFramework>net11.0</TargetFramework><Optimize>true</Optimize></PropertyGroup>
        </Project>
        """);
        File.WriteAllText(Path.Combine(assemblyRoot, "Methods.cs"), """
        public static class Methods
        {
            public static ulong First(ulong value) => Helper(value) + 1;
            public static ulong Second(ulong value) => Helper(value) + 2;
            public static ulong Third(ulong value) => Helper(value) + 3;
            public static ulong Fourth(ulong value) => Helper(value) + 4;
            public static ulong Leaf(ulong value) => value ^ 5UL;
            public static ulong Wrapped(ulong value) => Leaf(value) + 6;
            public static ulong ViaWrapped(ulong value) => Wrapped(value) + 7;
            public static ulong ViaBoth(ulong value) => Wrapped(value) + Helper(value);
            public static ulong Helper(ulong value)
            {
                BODY
                return value;
            }
        }
        """.Replace("BODY", string.Join("\n", Enumerable.Range(1, 24).Select(index =>
            "value = unchecked((value + " + index + "UL) ^ (value >> 3));")), StringComparison.Ordinal));
        Run(["dotnet", "build", assemblyRoot, "-c", "Release", "-o", Path.Combine(assemblyRoot, "output")]);
        var assembly = Path.Combine(assemblyRoot, "output/Components.dll");
        File.Copy(At("lean-toolchain"), Path.Combine(package, "lean-toolchain"));
        File.WriteAllText(Path.Combine(package, "lakefile.toml"),
            "name = \"component-reuse\"\n[[require]]\nname = \"leancil\"\ngit = " +
            JsonSerializer.Serialize(Root.Replace('\\', '/')) + "\nrev = " +
            JsonSerializer.Serialize(Run(["git", "rev-parse", "HEAD"]).Trim()) + "\n");
        Run(["lake", "update"], package);
        var proof = Path.Combine(package, "Proof.lean");
        File.WriteAllText(proof, """
        import Extracted
        namespace ExampleProof
        /-- Every method and connection in this extraction satisfies the translation validator. -/
        theorem correctness : CIL.Extraction.TranslationValid Extracted.rawLayouts Extracted.computedLayouts
            Extracted.assemblies Extracted.platformDefinitions Extracted.methodEvidence Extracted.imports
            Extracted.program :=
          Extracted.translation_valid
        #print axioms correctness
        end ExampleProof
        """);
        var extractions = new[] { "First", "Second", "Third", "Fourth" }.Select(method =>
            new GeneratedExtraction(assembly, "Methods::" + method + "(ulong)",
                Path.Combine(directory, method))).ToArray();
        ExtractBatch("extract", null, extractions, cli[1]);
        var requests = extractions.Select(request =>
            new { output = request.Output, proof, theorem = "ExampleProof.correctness" }).ToArray();
        if (compileCheck)
        {
            CheckConsumerCompilation(cli, package, proof, requests.Select(request => request.output).ToArray());
            return;
        }
        var first = SplitExtractionComponents(File.ReadAllText(Path.Combine(requests[0].output, "Extracted.lean")));
        var second = SplitExtractionComponents(File.ReadAllText(Path.Combine(requests[1].output, "Extracted.lean")));
        var reused = first.Sources.Keys.Intersect(second.Sources.Keys).ToArray();
        if (first.Sources.Count != 3 || reused.Length != 2)
            throw new Exception("Expected independent shared profile/layout and helper components.");
        var plans = requests.Select(request => SplitExtractionComponents(
                File.ReadAllText(Path.Combine(request.output, "Extracted.lean"))))
            .Select(plan => SharedExtractionComponents(plan, reused.ToHashSet(StringComparer.Ordinal))).ToArray();
        var sourceBytes = requests.Sum(request => new FileInfo(Path.Combine(request.output, "Extracted.lean")).Length);
        var factoredBytes = plans.Sum(plan => (long)System.Text.Encoding.UTF8.GetByteCount(plan.Aggregate)) +
            plans.SelectMany(plan => plan.Sources).DistinctBy(pair => pair.Key)
                .Sum(pair => (long)System.Text.Encoding.UTF8.GetByteCount(pair.Value));
        var original = File.ReadAllText(Path.Combine(requests[0].output, "Extracted.lean"));
        var changedProfile = SplitExtractionComponents(original
            .Replace("nativeWidth := 64", "nativeWidth := 32", StringComparison.Ordinal));
        if (changedProfile.Sources.Keys.Intersect(first.Sources.Keys).Any())
            throw new Exception("A changed header retained dependent component identities.");
        // The helper is defined from its decoder, so its add is the raw opcode the decoder reads.
        var changedHelper = SplitExtractionComponents(ForgeDecodedOriginal(original, 1, "opcode := 88,",
            "opcode := 89,"));
        if (changedHelper.Sources.Keys.Intersect(first.Sources.Keys).Count() != 2)
            throw new Exception("A changed helper did not invalidate exactly its checked component.");
        // The call's target is the link at its pc, so the forged connection is that link.
        var entryCall = DirectLinks(original, 1).Single(call => call.Method == 0);
        var changedCall = SplitExtractionComponents(ForgeLink(original, 0, entryCall.Pc, ".direct 0"));
        if (changedCall.Sources.Keys.Intersect(first.Sources.Keys).Count() != 2 || changedCall.InputHash == first.InputHash)
            throw new Exception("A changed callee connection retained the caller component or input identity.");
        CheckCalleeIndexReuse(cli, assembly, directory);
        // A long method raises the emitted recursion depth; a component at another depth would not compile it.
        const string deepOption = "\nset_option maxRecDepth 8192\n";
        var deepened = SplitExtractionComponents(original.Replace("\nset_option maxRecDepth 4096\n", deepOption,
            StringComparison.Ordinal));
        var deepShared = SharedExtractionComponents(deepened, deepened.Sources.Keys.ToHashSet(StringComparer.Ordinal));
        if (deepened.Sources.Values.Append(deepened.Aggregate).Append(deepShared.Aggregate)
            .Any(text => !text.Contains(deepOption, StringComparison.Ordinal)))
            throw new Exception("A component lost the extraction's recursion depth.");
        var saved = new[] { "LEANCIL_DISABLE_SUCCESS_CACHE", "LEANCIL_TRACE_DIRECTORY", "LEANCIL_CACHE_DIR" }
            .ToDictionary(name => name, Environment.GetEnvironmentVariable);
        var cache = Path.Combine(directory, "Cache");
        var supplied = !string.IsNullOrWhiteSpace(Environment.GetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY"));
        try
        {
            // A measurement warmup must not seed a proof receipt for the timed batch.
            Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", measure ? "true" : "false");
            if (!measure || configurationReuse)
            {
                // Keep the library available without importing any earlier consumer receipts.
                if (!supplied)
                {
                    using var setup = new Program();
                    var (key, _) = setup.LibraryIdentity(CommonInputs(libraryOnly: true));
                    var library = Path.Combine(LibraryCacheRoot, key);
                    if (Directory.Exists(library)) CopyTree(library, Path.Combine(cache, key));
                }
                Environment.SetEnvironmentVariable("LEANCIL_CACHE_DIR", cache);
            }
            if (!measure)
            {
                // The second request starts with a monolithic extraction. The first supplies shared components.
                Run([.. cli, "verify", requests[1].output, "--proof", proof, "--proof-root", package]);
                if (!Directory.Exists(SuccessCacheRoot) ||
                    !Directory.EnumerateFiles(SuccessCacheRoot, "Extracted.olean", SearchOption.AllDirectories).Any() ||
                    Directory.EnumerateFiles(SuccessCacheRoot, "LeanCILComponent_*.olean",
                        SearchOption.AllDirectories).Any())
                    throw new Exception("Expected a cached monolithic extraction before the shared batch.");
                File.AppendAllText(proof, "\n-- Recheck this proof in the shared batch.\n");
            }
            else if (!supplied)
                Run([.. cli, "verify", requests[0].output, "--proof", proof, "--proof-root", package]);
            if (measure && configurationReuse)
                Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", "false");
            var trace = ConsumerTraceDirectory.Create(directory, "Trace");
            Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", trace);
            var manifest = Path.Combine(directory, "batch.json");
            File.WriteAllText(manifest, JsonSerializer.Serialize(new { schema = 1, proofRoot = package, requests }));
            var timer = Stopwatch.StartNew();
            Run([.. cli, "verify-batch", manifest, "--parallel", "1"]);
            timer.Stop();
            var stages = Directory.GetFiles(trace, "*.jsonl").SelectMany(File.ReadLines)
                .Select(line => JsonSerializer.Deserialize<JsonElement>(line)).ToArray();
            string Transcript(JsonElement stage) => File.ReadAllText(Path.Combine(trace,
                stage.GetProperty("transcript").GetString()!));
            var certificates = stages.Where(stage => stage.GetProperty("stage").GetString() ==
                "Checking consumer extraction certificate").ToArray();
            var replays = stages.Where(stage => stage.GetProperty("stage").GetString() is
                "Kernel replay of consumer proof and dependencies" or
                "Joint kernel replay of consumer proof and dependencies").ToArray();
            var replayed = replays.SelectMany(stage => Transcript(stage).Split('\n').Where(line => line.StartsWith('{')))
                .Select(line => JsonSerializer.Deserialize<JsonElement>(line).GetProperty("module").GetString()).ToArray();
            var certificateModules = certificates.SelectMany(stage => BuiltModules(Transcript(stage))).ToArray();
            var builds = certificateModules.Where(name => ComponentModuleName.IsMatch(name)).ToArray();
            if (!measure)
            {
                if (certificates.Length != requests.Length ||
                    certificateModules.Count(name => name == "Extracted") != requests.Length)
                    throw new Exception("Expected a fresh certificate build for every extraction in the shared batch.");
                var proofs = stages.Where(stage => stage.GetProperty("stage").GetString() ==
                    "Building fresh consumer proof and dependencies").ToArray();
                if (proofs.Length != requests.Length)
                    throw new Exception("The changed proof did not rebuild for every extraction.");
                foreach (var stage in proofs)
                    foreach (var module in BuiltModules(Transcript(stage)))
                        if (module == "Extracted" || ComponentModuleName.IsMatch(module))
                            throw new Exception($"Lake rebuilt {module} during proof checking.");
                Console.WriteLine("PASS switching from a monolithic extraction to shared components keeps " +
                    "the checked modules fixed during proof builds");
            }
            if (!measure && (reused.Any(module => builds.Count(name => name == module) != 1 ||
                    replayed.Count(name => name == module) != 1) || replayed.Count(name => name == "Extracted") != 4 ||
                    replayed.Contains("ExtractionAudit")))
                throw new Exception("Components did not compile/replay once while all complete certificates were checked.");
            File.WriteAllText(Path.Combine(directory, "timings.json"), JsonSerializer.Serialize(new
            {
                seconds = timer.Elapsed.TotalSeconds,
                certificateSeconds = certificates.Sum(stage => stage.GetProperty("durationSeconds").GetDouble()),
                replaySeconds = replays.Sum(stage => stage.GetProperty("durationSeconds").GetDouble()),
                reused, builds, replayed,
                sourceBytes, factoredBytes
            }, Json));
            if (configurationReuse)
            {
                var previous = Directory.GetFiles(trace, "*.jsonl").ToHashSet(StringComparer.Ordinal);
                File.AppendAllText(Path.Combine(package, "lakefile.toml"), "\n# Different consumer configuration.\n");
                Run([.. cli, "verify-batch", manifest, "--parallel", "1"]);
                var repeated = Directory.GetFiles(trace, "*.jsonl").Where(path => !previous.Contains(path))
                    .SelectMany(File.ReadLines).Select(line => JsonSerializer.Deserialize<JsonElement>(line)).ToArray();
                var repeatedReplay = repeated.Where(stage => stage.GetProperty("stage").GetString() is
                        "Kernel replay of consumer proof and dependencies" or
                        "Joint kernel replay of consumer proof and dependencies")
                    .SelectMany(stage => Transcript(stage).Split('\n').Where(line => line.StartsWith('{')))
                    .Select(line => JsonSerializer.Deserialize<JsonElement>(line).GetProperty("module").GetString()).ToArray();
                if (repeated.Any(stage => stage.GetProperty("stage").GetString() ==
                        "Checking consumer extraction certificate") ||
                    repeatedReplay.Count(module => module == "Extracted") != requests.Length ||
                    reused.Any(module => !repeatedReplay.Contains(module)))
                    throw new Exception("Generated-only component preparation did not retain independent certificate replay.");
                Console.WriteLine("PASS generated-only component preparation survives a consumer configuration change");
            }
            if (!measure)
            {
                // A matching module name in consumer sources cannot supply a generated component.
                var shadow = Path.Combine(package, reused[0] + ".lean");
                File.WriteAllText(shadow, "axiom forged : False\n");
                try
                {
                    var result = Execute([.. cli, "verify-batch", manifest, "--parallel", "1"]);
                    if (result.Code == 0 || !result.Output.Contains("shadows a consumer source", StringComparison.Ordinal) ||
                        File.Exists(Path.Combine(requests[0].output, "verified.json")))
                        throw new Exception("A shadowed extraction component was not rejected without a certificate.");
                }
                finally { File.Delete(shadow); }
            }
            Console.WriteLine("PASS checked extraction component reuse: " + directory);
        }
        finally
        {
            foreach (var (name, value) in saved) Environment.SetEnvironmentVariable(name, value);
            if (Directory.Exists(cache)) DeleteTree(cache);
        }
    }

    // A helper whose callee sits at another index in a second extraction is not shared: only the header, which holds
    // no program indices, is. The helper's own method number and the import of its callee's component change too,
    // so its texts are also compared with both erased: they may differ only in the `.call` line and in the link
    // definition that repeats the callee's index.
    static void CheckCalleeIndexReuse(string[] cli, string assembly, string directory)
    {
        var requests = new[] { "ViaWrapped", "ViaBoth" }.Select(method =>
            new GeneratedExtraction(assembly, "Methods::" + method + "(ulong)",
                Path.Combine(directory, method))).ToArray();
        ExtractBatch("extract", null, requests, cli[1]);
        var texts = requests.Select(request => File.ReadAllText(Path.Combine(request.Output, "Extracted.lean")))
            .ToArray();
        var shared = SplitExtractionComponents(texts[0]).Sources.Keys
            .Intersect(SplitExtractionComponents(texts[1]).Sources.Keys).ToArray();
        if (shared.Length != 1)
            throw new Exception("Expected only the header to be shared when a helper's callee index differs, found " +
                shared.Length + " shared components.");
        // Wrapped is method 1 beside ViaWrapped and method 2 beside ViaBoth, and its callee Leaf moves from 2 to 3.
        var differing = CalleeIndexDifferences(texts[0], texts[1], "Methods::Wrapped(");
        // A call names its callee's method, which does not move; only the link holds the callee's index.
        if (differing is not [("@[cil_code] def method#Link1 : Link := .direct 2",
                "@[cil_code] def method#Link1 : Link := .direct 3")])
            throw new Exception("The helper's components must differ only in its link, found:\n" +
                string.Join("\n", differing.Select(pair => pair.First + "  |  " + pair.Second)));
        Console.WriteLine(
            "PASS a helper whose callee moves differs only in its link and shares only the header");
    }

    /// <summary>
    /// The lines of the component holding <paramref name="signature"/> that differ between two extractions, once
    /// imports are dropped and method numbers are erased, trimmed and in order. Both components must have as many
    /// lines.
    /// </summary>
    static (string First, string Second)[] CalleeIndexDifferences(string first, string second, string signature)
    {
        string[] Lines(string text) => [.. SplitExtractionComponents(text).Sources.Values
            .Single(source => source.Contains(signature, StringComparison.Ordinal)).Split('\n')
            .Where(line => !line.StartsWith("import ", StringComparison.Ordinal))
            .Select(line => ComponentMethodNumber.Replace(line.Trim(), "method#"))];
        var (left, right) = (Lines(first), Lines(second));
        if (left.Length != right.Length)
            throw new Exception($"The components of {signature} have {left.Length} and {right.Length} lines.");
        return [.. left.Zip(right).Where(pair => pair.First != pair.Second)];
    }

    [GeneratedRegex(@"\ALeanCILComponent_[a-f0-9]+\z")]
    private static partial Regex ComponentModuleName { get; }

    [GeneratedRegex(@"\bmethod[0-9]+")]
    private static partial Regex ComponentMethodNumber { get; }

    static void CheckConsumerCompilation(string[] cli, string package, string proof, string[] outputs)
    {
        var directory = Path.GetDirectoryName(package)!;
        var manifest = Path.Combine(directory, "check.json");
        var results = Path.Combine(directory, "check-results.json");
        var good = Path.Combine(package, "Good.lean");
        var bad = Path.Combine(package, "Broken.lean");
        var source = File.ReadAllText(proof);
        File.AppendAllText(Path.Combine(package, "lakefile.toml"),
            "\n[[lean_lib]]\nname = \"CompileSupport\"\n");
        File.WriteAllText(Path.Combine(package, "CompileSupport.lean"),
            "theorem support : True := True.intro\n#print axioms support\n");
        File.WriteAllText(good, "import CompileSupport\n" + source);
        File.WriteAllText(bad, "import CompileSupport\n" +
            source.Replace("Extracted.translation_valid", "unknown_theorem", StringComparison.Ordinal));
        var valid = outputs.Take(2).Select(output =>
            new { output, proof = good, theorem = "ExampleProof.correctness" }).ToArray();
        File.WriteAllText(manifest,
            JsonSerializer.Serialize(new { schema = 1, proofRoot = package, requests = valid }));
        Run([.. cli, "verify-batch", manifest, "--results", results]);
        var verified = JsonSerializer.Deserialize<JsonElement[]>(File.ReadAllText(results))!;
        if (verified.Any(result => result.GetProperty("status").GetString() != "verified"))
            throw new Exception("Expected certificates before checking that compile-only removes them.");
        Run([.. cli, "verify-batch", manifest, "--check", "--results", results]);
        var checkedValid = JsonSerializer.Deserialize<JsonElement[]>(File.ReadAllText(results))!;
        if (checkedValid.Length != valid.Length || checkedValid.Any(result =>
                result.GetProperty("status").GetString() != "checked") ||
            outputs.Take(2).Any(output => File.Exists(Path.Combine(output, "verified.json"))))
            throw new Exception("The identical requests were not checked without certificates.");
        for (var index = 0; index < valid.Length; index++)
        {
            var checkedSeconds = checkedValid[index].GetProperty("elapsedSeconds").GetDouble();
            var verifiedSeconds = verified[index].GetProperty("elapsedSeconds").GetDouble();
            if (checkedSeconds <= 0 || verifiedSeconds <= 0)
                throw new Exception("A completed request has no elapsed latency.");
            Console.WriteLine($"Compile request {Path.GetFileName(valid[index].output)} " +
                $"({Path.GetFileName(good)}): " + FormattableString.Invariant(
                    $"check {checkedSeconds:F3}s; verify {verifiedSeconds:F3}s (batch-to-result latency)"));
        }
        var mixed = new[] { valid[0], new { output = outputs[1], proof = bad, theorem = "ExampleProof.correctness" } };
        File.WriteAllText(manifest,
            JsonSerializer.Serialize(new { schema = 1, proofRoot = package, requests = mixed }));
        var trace = ConsumerTraceDirectory.Create(directory, "CompileTrace");
        var previous = Environment.GetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY");
        try
        {
            Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", trace);
            var checkedRun = Execute([.. cli, "verify-batch", manifest, "--check", "--results", results]);
            var checkedResults = JsonSerializer.Deserialize<JsonElement[]>(File.ReadAllText(results))!;
            if (checkedRun.Code != 1 || !checkedRun.Output.Contains("PASS Checked", StringComparison.Ordinal) ||
                checkedRun.Output.Contains("PASS verified", StringComparison.Ordinal) ||
                !checkedRun.Output.Contains("Broken.lean:", StringComparison.Ordinal) ||
                checkedResults[0].GetProperty("status").GetString() != "checked" ||
                checkedResults[1].GetProperty("status").GetString() != "failed" ||
                outputs.Take(2).Any(output => File.Exists(Path.Combine(output, "verified.json"))))
                throw new Exception("Unexpected compile-only outcomes:\n" + checkedRun.Output);
            var stages = Directory.EnumerateFiles(trace, "*.jsonl").SelectMany(File.ReadLines)
                .Select(line => JsonSerializer.Deserialize<JsonElement>(line).GetProperty("stage").GetString()!);
            if (stages.Any(stage => stage.Contains("replay", StringComparison.OrdinalIgnoreCase) ||
                stage.Contains("leancil-audit", StringComparison.OrdinalIgnoreCase) &&
                    !stage.EndsWith(" --imports", StringComparison.Ordinal)))
                throw new Exception("Compile-only unexpectedly performed replay or audit.");
            Console.WriteLine("PASS compile-only reports both requests and leaves no certificates");
        }
        finally { Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", previous); }
    }
}
