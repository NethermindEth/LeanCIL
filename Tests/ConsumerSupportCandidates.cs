#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ../scripts/Consumer/ConsumerVerification.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include DirectoryLinks.cs

bool includeLake = args switch
{
    [] => false,
    ["--lake"] => true,
    _ => throw new ArgumentException("Usage: ConsumerSupportCandidates.cs [--lake]")
};

var root = Path.Combine(Path.GetTempPath(), "leancil-support-candidates-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(root);
try
{
    string Source(string module, string contents)
    {
        var path = Path.Combine(root, module + ".lean");
        File.WriteAllText(path, contents);
        return path;
    }
    Source("Early", "/- import Extracted /- nested -/ -/\ntheorem early : True := True.intro\n");
    Source("Late", "theorem late : True := True.intro\n");
    Source("Dependent", "import Extracted\n");
    Source("Indirect", "public meta import Dependent\n");
    Source("Unknown", "import Missing\n");
    Source("Symbols", "import ExtractedSymbols\n");
    Source("Published", "import ImportedInterface\n");
    var first = Source("FirstProof", "import Early\nimport Indirect\nimport Unknown\n");
    var second = Source("SecondProof", "public import all Early /- nested /- comment -/ -/ import Late -- comment\n" +
        "import Symbols\nimport Published\n");
    foreach (var proofs in new[] { new[] { first, second }, new[] { second, first } })
    {
        var modules = ConsumerSupportCandidates(proofs, [root], ["ImportedInterface"], Path.Combine(root, "Toolchain"));
        if (!modules.SequenceEqual(new[] { "Early", "Late" }))
            throw new Exception("Unexpected candidate union: " + string.Join(',', modules));
    }
    Console.WriteLine("PASS candidate union is order independent and excludes transitive generated imports");
    // One source directory listed in two spellings, as Lake's resolved path beside the spelled package root.
    var alias = root + "-alias";
    if (TryLinkDirectory(alias, root))
    {
        try
        {
            var modules = ConsumerSupportCandidates([first, second], [alias, root], ["ImportedInterface"],
                Path.Combine(root, "Toolchain"));
            if (!modules.SequenceEqual(new[] { "Early", "Late" }))
                throw new Exception("A source directory reached through a link made its modules ambiguous: " +
                    string.Join(',', modules));
        }
        finally { Directory.Delete(alias); }
        Console.WriteLine("PASS a source directory reached through a link is one location");
    }
    else if (!OperatingSystem.IsWindows()) throw new Exception("Could not make a directory symbolic link.");
    else Console.WriteLine("SKIP source directories through links: no directory link or junction could be made");
}
finally { Directory.Delete(root, true); }

foreach (var reverse in new[] { false, true })
{
    var edges = new Dictionary<string, string[]>(StringComparer.Ordinal)
    {
        ["Leaf"] = ["Middle", "Middle"], ["Middle"] = ["Root"], ["CycleA"] = ["CycleB", "Root"],
        ["CycleB"] = ["CycleA"], ["MissingUser"] = ["Missing"], ["Independent"] = [],
        ["CaseSensitive"] = ["root"]
    };
    var graph = (reverse ? edges.Reverse() : edges).ToDictionary(StringComparer.Ordinal);
    if (!DependentModules(graph, ["Root", "Missing"]).SetEquals(
        ["Root", "Missing", "Leaf", "Middle", "CycleA", "CycleB", "MissingUser"]))
        throw new Exception("Incorrect dependent closure for cycles, missing roots or duplicate edges");
    if (DependentModules(graph, []).Count != 0)
        throw new Exception("An unseeded cycle must not invalidate itself");
}
var chain = Enumerable.Range(0, 4096).Reverse().ToDictionary(index => "M" + index,
    index => index == 0 ? Array.Empty<string>() : ["M" + (index - 1)], StringComparer.Ordinal);
if (DependentModules(chain, ["M0"]).Count != chain.Count)
    throw new Exception("Reverse-ordered dependency chain lost an importer");
Console.WriteLine("PASS linear dependency closure covers ordering, cycles, missing roots and deep chains");
using var verification = new Program();
// Missing toolchain imports are tested without depending on an installed Lean toolchain.
verification.resolvedToolchain = Path.Combine(root, "UnusedToolchain");
var sources = new Dictionary<string, string>(StringComparer.Ordinal)
{
    ["source"] = "current", [ExtractedSourceKey] = "program"
};
ConsumerSupportModule Module(string[] imports, bool bound = false, bool changed = false) => new(
    new SortedDictionary<string, string>(StringComparer.Ordinal)
    {
        [bound ? ExtractedSourceKey : "source"] = bound ? "program" : changed ? "old" : "current"
    }, imports, []);
var record = new SortedDictionary<string, ConsumerSupportModule>(StringComparer.Ordinal)
{
    ["MissingUser"] = Module(["Missing"]), ["MissingDependent"] = Module(["MissingUser"]),
    ["Changed"] = Module([], changed: true), ["ChangedDependent"] = Module(["Changed"]),
    ["Bound"] = Module(["Extracted"], bound: true), ["Unbound"] = Module(["Extracted"]),
    ["Certified"] = Module(["CIL.Safety.Execution"]), ["Independent"] = Module([]),
    ["CycleA"] = Module(["CycleB"]), ["CycleB"] = Module(["CycleA"])
};
if (!verification.RestorableConsumerSupport(record, sources).SetEquals(
    ["Bound", "Certified", "Independent", "CycleA", "CycleB"]))
    throw new Exception("Support closure changed source bindings or external-module exemptions");
Console.WriteLine("PASS support invalidation preserves certified imports and extraction source bindings");
var componentSource = "import CIL\nnamespace Extracted\n" +
    "def method0Signature : String := \"zero\"\ndef zero := 0\ndef aliasZero := zero\n" +
    "def method1Signature : String := \"one\"\ndef one := 1\n" +
    "def method2Signature : String := \"one zero aliasZero one Unknown\"\n" +
    "-- one zero method3Signature\ndef two := zero\n" +
    "def method3Signature : String := \"three\"\ndef three := 3\n" +
    "def specializedMethods : List Nat := []\nend Extracted\n";
var components = SplitExtractionComponents(componentSource);
var componentNames = components.Sources.Keys.ToArray();
var expectedImports = new[] { new[] { 0 }, new[] { 0 }, new[] { 0, 1, 2 }, new[] { 0 } };
for (var methodIndex = 0; methodIndex < expectedImports.Length; methodIndex++)
{
    var actual = components.Sources[componentNames[methodIndex + 1]].Split('\n')
        .Where(line => line.StartsWith("import ", StringComparison.Ordinal));
    var expected = expectedImports[methodIndex].Select(index => "import " + componentNames[index]);
    if (!actual.SequenceEqual(expected))
        throw new Exception("Component imports lost declaration order, deduplication or conservative text dependencies");
}
Console.WriteLine("PASS component imports preserve order, literal dependencies and prior declarations only");

var previousCache = Environment.GetEnvironmentVariable("LEANCIL_CACHE_DIR");
var previousDisabled = Environment.GetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE");
Directory.CreateDirectory(root);
try
{
    Environment.SetEnvironmentVariable("LEANCIL_CACHE_DIR", Path.Combine(root, "Cache"));
    Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", null);
    using var producer = new Program { resolvedToolchain = Path.Combine(root, "Toolchain"), libraryKey = "same-sources" };
    Directory.CreateDirectory(Path.Combine(producer.Toolchain, "bin"));
    foreach (var binary in new[] { "lean", "leanchecker", "lake" })
        File.WriteAllText(Path.Combine(producer.Toolchain, "bin", binary +
            (OperatingSystem.IsWindows() ? ".exe" : "")), "unchanged toolchain fixture");
    var snapshot = new SortedDictionary<string, string>(StringComparer.Ordinal) { ["revision:consumer"] = "unchanged" };
    var framework = new SortedDictionary<string, string>(StringComparer.Ordinal)
    {
        ["CIL.olean"] = "public-first", ["CIL.olean.private"] = "private-first",
        ["CIL.olean.server"] = "server-first"
    };
    producer.baseModules = framework;
    string Family() => producer.ConsumerSupportCacheKey(snapshot, [".lake/build/lib/lean"], ["lakefile.toml:unchanged"]);
    var originalFamily = Family();
    var publication = Path.Combine(root, "Publication");
    Directory.CreateDirectory(publication);
    const string artifact = "Extracted.olean";
    File.WriteAllText(Path.Combine(publication, artifact), "generated certificate against first framework");
    var generated = new SortedDictionary<string, ConsumerSupportModule>(StringComparer.Ordinal)
    {
        ["Extracted"] = new(new(StringComparer.Ordinal) { [ExtractedSourceKey] = "same-extraction" },
            ["CIL"], [artifact])
    };
    File.WriteAllText(Path.Combine(publication, ConsumerSupportRecordName),
        System.Text.Json.JsonSerializer.Serialize(generated));
    producer.PublishSuccess(originalFamily + "-first", publication, originalFamily);
    var bound = new Dictionary<string, string>(StringComparer.Ordinal) { [ExtractedSourceKey] = "same-extraction" };
    var restored = producer.RestoreConsumerSupport(originalFamily, bound, Path.Combine(root, "Same"), dependent: true);
    if (!restored.ContainsKey(artifact)) throw new Exception("Matching compiled framework lost authenticated support reuse");
    foreach (var part in framework.Keys.ToArray())
    {
        var original = framework[part];
        framework[part] = original + "-rebuilt";
        var destination = Path.Combine(root, "Changed-" + part);
        var mismatched = producer.RestoreConsumerSupport(Family(), bound, destination, dependent: true);
        if (mismatched.Count != 0 || Directory.Exists(destination))
            throw new Exception("Generated certificate restored against changed compiled framework: " + part);
        framework[part] = original;
    }
    if (Family() != originalFamily) throw new Exception("Unchanged framework cannot recover its support generation");
    Console.WriteLine("PASS authenticated generated support requires the exact compiled framework parts");
    CheckCollectionFailure(producer, root);
    CheckRestoreFallback(producer, root);
}
finally
{
    Environment.SetEnvironmentVariable("LEANCIL_CACHE_DIR", previousCache);
    Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", previousDisabled);
    Directory.Delete(root, true);
}

if (!includeLake) return;

Directory.CreateDirectory(root);
try
{
    Environment.SetEnvironmentVariable("LEANCIL_CACHE_DIR", Path.Combine(root, "Cache"));
    Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", null);
    using var producer = new Program();
    string Package(string name)
    {
        var package = Path.Combine(root, name);
        Directory.CreateDirectory(package);
        File.Copy(At("lean-toolchain"), Path.Combine(package, "lean-toolchain"));
        File.WriteAllText(Path.Combine(package, "lakefile.toml"), """
            name = "restored_extraction"
            [[lean_lib]]
            name = "Component"
            [[lean_lib]]
            name = "Extracted"
            [[lean_lib]]
            name = "Proof"
            """);
        // Different valid compiled bytes model a non-reproducible elaborator, without changing source.
        File.WriteAllText(Path.Combine(package, "Component.lean"), """
            import Lean
            open Lean Elab Command in
            run_cmd do
              let stamp ← IO.monoNanosNow
              elabCommand (← `(def $(mkIdent `fixtureNonce) : Nat := $(quote stamp)))
            """);
        File.WriteAllText(Path.Combine(package, "Extracted.lean"), """
            import Component
            open Lean Elab Term in
            def importedNonce : Nat := by_elab
              let .defnInfo declaration ← getConstInfo `fixtureNonce
                | throwError "Expected fixture nonce"
              return declaration.value
            theorem certificate : True := True.intro
            """);
        File.WriteAllText(Path.Combine(package, "Proof.lean"),
            "import Extracted\ntheorem checked : True := certificate\n");
        return package;
    }
    var first = Package("First");
    var second = Package("Second");
    var destination = Package("Restored");
    var bound = new Dictionary<string, string>(StringComparer.Ordinal)
    {
        ["Component.lean"] = Sha(Path.Combine(first, "Component.lean")),
        [ExtractedSourceKey] = Sha(Path.Combine(first, "Extracted.lean"))
    };
    var graph = new Dictionary<string, string[]>(StringComparer.Ordinal)
    {
        ["Component"] = ["Lean"], ["Extracted"] = ["Component"]
    };
    string Artifact(string package, string module) =>
        Path.Combine(package, ".lake/build/lib/lean", module + ".olean");
    foreach (var package in new[] { first, second })
    {
        Run(["lake", "build", "+Extracted:olean"], package);
        var modules = graph.Keys.ToDictionary(module => module, module => Artifact(package, module));
        var publication = producer.CollectConsumerSupport(package, modules, graph, [], ["Extracted"], bound)
            ?? throw new Exception("Missing source-bound compiled generation");
        var family = Path.GetFileName(package);
        try { producer.PublishSuccess(family + "-generation", publication, family); }
        finally { DeleteScratch(publication); }
    }
    if (Sha(Artifact(first, "Component")) == Sha(Artifact(second, "Component")))
        throw new Exception("Fixture must produce two different valid compiled generations");
    producer.RestoreConsumerSupport("First", bound, destination, dependent: false);
    producer.RestoreConsumerSupport("Second", bound, destination, dependent: true);
    var mixed = Sha(Artifact(destination, "Extracted"));
    var rebuilt = Run(["lake", "build", "+Proof:olean"], destination);
    if (!rebuilt.Contains("Built Extracted", StringComparison.Ordinal) ||
        mixed == Sha(Artifact(destination, "Extracted")))
        throw new Exception("Mixed authenticated generations did not reproduce the extraction rewrite");
    Console.WriteLine("PASS mixed authenticated generations reproduce a Lake extraction rewrite during proof build");

    var generation = Path.Combine(root, "Complete");
    var complete = producer.RestoreConsumerSupport("Second", bound, generation,
        requiredModules: ["Component", "Extracted"]);
    if (complete.Count == 0) throw new Exception("A complete authenticated extraction closure was not restored");
    // The verifier applies a complete generation to the package only after a successful restore.
    foreach (var file in complete.Keys)
    {
        var target = Within(destination, file);
        Directory.CreateDirectory(Path.GetDirectoryName(target)!);
        File.Copy(Within(generation, file), target, true);
    }
    var coherent = Sha(Artifact(destination, "Extracted"));
    File.AppendAllText(Path.Combine(destination, "Proof.lean"), "\n-- Recheck the changed proof.\n");
    var checkedProof = Run(["lake", "build", "+Proof:olean"], destination);
    if (checkedProof.Contains("Built Extracted", StringComparison.Ordinal) ||
        coherent != Sha(Artifact(destination, "Extracted")))
        throw new Exception("A coherent restored closure was rewritten during proof build");
    if (producer.RestoreConsumerSupport("Second", bound, Path.Combine(root, "Incomplete"),
            requiredModules: ["Component", "Extracted", "Missing"]).Count != 0)
        throw new Exception("An incomplete generation was accepted as a complete extraction closure");
    Console.WriteLine("PASS complete extraction closure restoration preserves bytes across a changed proof build");
}
finally
{
    Environment.SetEnvironmentVariable("LEANCIL_CACHE_DIR", previousCache);
    Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", previousDisabled);
    Directory.Delete(root, true);
}

static void CheckCollectionFailure(Program producer, string root)
{
    var session = Directory.CreateDirectory(Path.Combine(root, "Session")).FullName;
    var temp = Directory.CreateDirectory(Path.Combine(root, "Staging")).FullName;
    var modules = new Dictionary<string, string>
    {
        ["First"] = Path.Combine(session, "First.olean"),
        ["Last"] = Path.Combine(root, "Last.olean")
    };
    foreach (var file in modules.Values) File.WriteAllText(file, "compiled");
    var graph = modules.Keys.ToDictionary(name => name, _ => Array.Empty<string>());
    var sources = modules.Keys.ToDictionary(name => name + ".lean", _ => "current");
    var variables = new[] { "TMP", "TEMP", "TMPDIR" }.ToDictionary(name => name, Environment.GetEnvironmentVariable);
    try
    {
        foreach (var name in variables.Keys) Environment.SetEnvironmentVariable(name, temp);
        if (!LocationComparer.Equals(ResolvedPath(Path.GetTempPath()), ResolvedPath(temp)))
            throw new Exception("The fixture needs an isolated temporary directory.");
        // The second module is outside the session. The first file is already in the private copy.
        try
        {
            producer.CollectConsumerSupport(session, modules, graph, [], [], sources);
            throw new Exception("Collected a module outside the session.");
        }
        catch (InvalidDataException error) when (error.Message.Contains("Consumer path escapes its package")) { }
        if (Directory.EnumerateDirectories(temp, "leancil-consumer-support-*").Any() ||
            modules.Values.Any(file => File.ReadAllText(file) != "compiled"))
            throw new Exception("Failed collection left a private copy or changed a source file.");
        Console.WriteLine("PASS failed support collection removes the incomplete copy");
    }
    finally
    {
        foreach (var (name, value) in variables) Environment.SetEnvironmentVariable(name, value);
    }
}

static void CheckRestoreFallback(Program producer, string root)
{
    const string family = "fallback";
    var sources = new Dictionary<string, string>();
    void Publish(string suffix, params string[] names)
    {
        var path = Directory.CreateDirectory(Path.Combine(root, suffix)).FullName;
        var record = new SortedDictionary<string, ConsumerSupportModule>(StringComparer.Ordinal);
        foreach (var name in names)
        {
            var file = name + ".olean";
            sources[name + ".lean"] = "current";
            record[name] = new(new(StringComparer.Ordinal) { [name + ".lean"] = "current" }, [], [file]);
            File.WriteAllText(Path.Combine(path, file), name);
        }
        File.WriteAllText(Path.Combine(path, ConsumerSupportRecordName),
            System.Text.Json.JsonSerializer.Serialize(record));
        producer.PublishSuccess(family + "-" + suffix, path, family);
    }
    Publish("larger", "A", "B");
    Publish("smaller", "C");
    var destination = Path.Combine(root, "Retry");
    var blocked = Directory.CreateDirectory(Path.Combine(destination, "B.olean")).FullName;
    var unrelated = Path.Combine(destination, "keep");
    File.WriteAllText(unrelated, "unrelated");
    var first = Path.Combine(destination, "A.olean");
    var last = Path.Combine(destination, "C.olean");
    var miss = producer.RestoreConsumerSupport(family, sources, destination, requiredModules: ["A", "B"]);
    if (miss.Count != 0 || File.Exists(first) || File.Exists(last))
        throw new Exception("A failed restore left files in its destination.");
    var restored = producer.RestoreConsumerSupport(family, sources, destination);
    if (restored.Count != 1 || restored.GetValueOrDefault("C.olean") != Sha(last) || File.Exists(first) ||
        File.ReadAllText(last) != "C" || !Directory.Exists(blocked) || File.ReadAllText(unrelated) != "unrelated")
        throw new Exception("A fallback combined generations or changed another file.");
    Console.WriteLine("PASS a failed restore cannot contribute files to the next generation");
}
