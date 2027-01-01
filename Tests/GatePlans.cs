#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../Extractor/GateImportAssurance.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Text.Json;
using System.Text.Json.Nodes;

// The main catalog's methods are absent, so each row fails at extraction. The PDB fixture only plans rows.
var root = At("artifacts/GatePlans-" + Guid.NewGuid().ToString("N"));
var proofs = Path.Combine(root, "Proofs");
Directory.CreateDirectory(proofs);
File.WriteAllText(Path.Combine(proofs, "FirstSupport.lean"), "theorem First.support : True := trivial\n");
File.WriteAllText(Path.Combine(proofs, "First.lean"), "import FirstSupport\ntheorem First.correctness : True := " +
    "First.support\n");
File.WriteAllText(Path.Combine(proofs, "Second.lean"), "theorem Second.correctness : True := trivial\n");
File.WriteAllText(Path.Combine(proofs, "Binding.lean.in"),
    "import Extracted\ntheorem Binding.@op@@file@ : True := trivial\n");
File.WriteAllText(Path.Combine(proofs, "Catalog.json"), """
    { "schema": 1, "generatedRoot": "Bindings", "families": [ {
      "template": "Binding.lean.in",
      "dimensions": [ [ { "op": "Add" }, { "op": "Sub" } ],
        [ { "profile": "scalar", "file": "Scalar" }, { "profile": "x64-v3", "file": "Vector" } ] ],
      "gate": { "name": "@op@-@profile@", "method": "Missing::@op@(ulong,ulong)", "profiles": [ "@profile@" ],
                "proof": "@op@@file@.lean", "theorem": "Binding.@op@@file@" } } ] }
    """);
var manifest = Path.Combine(root, "gates.json");
var reviewed = new
{
    constant = "Second.contract", sha256 = new string('a', 64),
    witness = new { theorem = "Second.exampleCall", kind = "method-return" }
};
var assembly = Path.GetRelativePath(root, At("Examples/Assembly/bin/Examples.dll")).Replace('\\', '/');
JsonObject Manifest() => JsonNode.Parse($$"""
    { "schema": 1, "proofRoot": "Proofs", "outputRoot": "Outputs",
      "defaults": { "assembly": {{JsonSerializer.Serialize(assembly)}} },
      "selection": { "all": [ "Shared" ], "ignore": [ "Notes" ] },
      "catalogs": [ "Proofs/Catalog.json" ],
      "gates": [
        { "name": "first", "method": "Missing::First(ulong,ulong)", "profiles": [ "scalar", "x64-v3" ],
          "proof": "First.lean", "theorem": "First.correctness",
          "variants": [ { "name": "again", "assembly": {{JsonSerializer.Serialize(assembly)}},
                          "profiles": [ "scalar" ], "expect": "certifies" } ] },
        { "name": "second", "method": "Missing::Second(ulong,ulong)", "profiles": [ "scalar" ],
          "expectedContract": {{JsonSerializer.Serialize(reviewed)}},
          "proof": "Second.lean", "theorem": "Second.correctness" } ] }
    """)!.AsObject();
void Write(JsonObject document) => File.WriteAllText(manifest, document.ToJsonString());
(int Code, string Output, string Stdout) Gates(params string[] options)
{
    var result = Execute(["dotnet", ExtractorPath, "gates", manifest, .. options]);
    return (result.Code, result.Output, result.Stdout);
}
void Expect(bool holds, string message)
{
    if (!holds) throw new InvalidOperationException(message);
}
void Fails((int Code, string Output, string Stdout) result, string expected, string message) =>
    Expect(result.Code != 0 && result.Output.Contains(expected, StringComparison.Ordinal),
        message + ":\n" + result.Output);
JsonObject Plan(params string[] options)
{
    var result = Gates(["--format", "json", .. options]);
    Expect(result.Code == 0, "Planning failed:\n" + result.Output);
    return JsonNode.Parse(result.Stdout)!.AsObject();
}
string[] Strings(JsonNode? array) => [.. array!.AsArray().Select(node => node!.GetValue<string>())];
(string Id, string[] Rows, double Cost)[] Groups(JsonObject plan) => [.. plan["groups"]!.AsArray()
    .Select(group => (group!["id"]!.GetValue<string>(), Strings(group["rows"]), group["cost"]!.GetValue<double>()))];
string[] all = ["first/scalar/production", "first/x64-v3/production", "first/scalar/again",
    "second/scalar/production", "Add-scalar/scalar/production", "Add-x64-v3/x64-v3/production",
    "Sub-scalar/scalar/production", "Sub-x64-v3/x64-v3/production"];

Write(Manifest());
var bindings = Path.Combine(proofs, "Bindings");
Expect(!Directory.Exists(bindings), "Generated sources existed before the first run");
var counted = Plan("--plan", "3");
Expect(Directory.GetFiles(bindings, "*.lean").Length == 4, "Planning did not generate the catalog's sources first");
// Editing a catalog template regenerates stale binding files, and stray files under generatedRoot are rejected.
var templatePath = Path.Combine(proofs, "Binding.lean.in");
var originalTemplate = File.ReadAllText(templatePath);
var sampleBinding = Directory.GetFiles(bindings, "*.lean").Order(StringComparer.Ordinal).First();
File.WriteAllText(templatePath, "-- refreshed\n" + originalTemplate);
_ = Plan("--plan", "3");
Expect(File.ReadAllText(sampleBinding).StartsWith("-- refreshed\n",
    StringComparison.Ordinal), "leancil gates did not regenerate a stale binding source after a template edit");
File.WriteAllText(templatePath, originalTemplate);
_ = Plan("--plan", "3");
var strayBinding = Path.Combine(bindings, "Stale.lean");
File.WriteAllText(strayBinding, "-- stale\n");
Fails(Gates("--plan", "3"), "No catalog row produces", "leancil gates accepted a stray file in generatedRoot");
File.Delete(strayBinding);
Expect(Strings(counted["selected"]).SequenceEqual(all), "The plan did not select every row in manifest order");
Expect(Groups(counted).Select(group => group.Cost).SequenceEqual([3.0, 2.0, 2.0]) &&
    Groups(counted).Select(group => group.Id).SequenceEqual(["job-1", "job-2", "job-3"]),
    "Without costs, each gate and profile did not count once: " + counted.ToJsonString());
Expect(Groups(counted).Any(group => group.Rows.Contains("first/scalar/production") &&
    group.Rows.Contains("first/scalar/again")), "A variant was planned apart from its production row");
Expect(Gates("--plan", "3", "--format", "json").Stdout == Gates("--plan", "3", "--format", "json").Stdout,
    "The same inputs gave a different plan");

// Recorded seconds: a gate without a record takes its method's median, then the median of all records.
var costs = Path.Combine(root, "costs.json");
File.WriteAllText(costs, """
    { "manifest": "earlier", "revision": null, "rows": [
      { "id": "first/scalar/production", "elapsedSeconds": 10 }, { "id": "first/scalar/again", "elapsedSeconds": 30 },
      { "id": "Add-scalar/scalar/production", "elapsedSeconds": 8 },
      { "id": "second/scalar/production", "elapsedSeconds": 4 } ] }
    """);
var priced = Groups(Plan("--plan", "3", "--costs", costs));
Expect(priced.Select(group => group.Cost).SequenceEqual([40.0, 40.0, 36.0]) &&
    priced[0].Rows.SequenceEqual(["first/scalar/production", "first/scalar/again"]) &&
    priced[1].Rows.SequenceEqual(["first/x64-v3/production"]),
    "Recorded costs were not balanced largest first: " + string.Join("; ", priced.Select(group =>
        $"{group.Id} {group.Cost} {string.Join(' ', group.Rows)}")));
var mean = priced.Average(group => group.Cost);
Expect(priced.Max(group => group.Cost) <= mean + 40, "The largest group exceeds the mean by more than one unit");
Expect(Groups(Plan("--plan", "1", "--costs", costs, "--only", "Add-x64-v3"))[0].Cost == 8 &&
    Groups(Plan("--plan", "1", "--costs", costs, "--only", "Sub-scalar"))[0].Cost == 8,
    "A gate without a record did not take its method's median, or the median of all records");
Expect(Groups(Plan("--plan", "8", "--costs", costs)).Length == 7, "A plan had an empty group");
Console.WriteLine("PASS deterministic plans balanced by recorded cost, with variants kept with production");

Expect(Strings(Plan("--plan", "2", "--only", "first/scalar")["selected"])
    .SequenceEqual(["first/scalar/production", "first/scalar/again"]), "--only did not select by id prefix");
Fails(Gates("--plan", "2", "--only", "fir"), "--only fir names no row", "An --only prefix of no id was accepted");
Expect(Strings(Plan("--plan", "2", "--changed", Path.Combine(proofs, "Binding.lean.in"))["selected"])
    .SequenceEqual(all[4..]), "A changed catalog template did not select exactly its gates");
Expect(Strings(Plan("--plan", "2", "--changed", Path.Combine(proofs, "Catalog.json"))["selected"])
    .SequenceEqual(all[4..]), "A changed catalog did not select exactly its gates");
Expect(Strings(Plan("--plan", "2", "--changed", Path.Combine(proofs, "FirstSupport.lean"))["selected"])
    .SequenceEqual(all[..3]), "A changed proof import did not select exactly the gates that import it");
var support = Path.Combine(proofs, "FirstSupport.lean");
var source = File.ReadAllText(support);
File.Delete(support);
Expect(Strings(Plan("--plan", "2", "--changed", support)["selected"]).SequenceEqual(all),
    "A deleted proof import was lost from changed-file selection");
File.WriteAllText(support, source);

// Deterministic builds can give the PDB a source root outside the checkout.
var mapped = Directory.CreateDirectory(Path.Combine(root, "Mapped")).FullName;
var project = Path.Combine(mapped, "Mapped.csproj");
File.WriteAllText(project, """
    <Project Sdk="Microsoft.NET.Sdk">
      <PropertyGroup><TargetFramework>net11.0</TargetFramework></PropertyGroup>
    </Project>
    """);
var arithmetic = Path.Combine(mapped, "Arithmetic.cs");
File.WriteAllText(arithmetic, "public static class Arithmetic { public static ulong Id(ulong value) => value; }");
var build = Execute(["dotnet", "build", project, "-c", "Release", "-p:PathMap=" + mapped + "=/_"]);
Expect(build.Code == 0, build.Output);
Write(JsonNode.Parse("""
    { "schema": 1, "proofRoot": "Proofs", "outputRoot": "MappedOutputs",
      "gates": [ { "name": "id", "assembly": "Mapped/bin/Mapped.dll",
        "method": "Arithmetic::Id(ulong)", "profiles": [ "scalar" ],
        "proof": "First.lean", "theorem": "First.correctness" } ] }
    """)!.AsObject());
var affected = Strings(Plan("--plan", "1", "--changed", arithmetic)["selected"]);
Expect(Directory.EnumerateFiles(Path.Combine(root, "MappedOutputs"), "identity.json",
    SearchOption.AllDirectories).Any(), "The path-mapped fixture was not extracted");
Expect(affected is ["id/scalar/production"], "A path-mapped PDB hid a changed source");
File.Delete(arithmetic);
Expect(Strings(Plan("--plan", "1", "--changed", arithmetic)["selected"]) is ["id/scalar/production"],
    "A deleted C# source was dropped from the plan");
Console.WriteLine("PASS changed source with a path-mapped PDB");

// Each proof reaches its helpers through another shape of import graph; none of the methods is extracted.
var graph = Directory.CreateDirectory(Path.Combine(root, "Graph")).FullName;
void Source(string path, params string[] imports)
{
    var file = Path.Combine(graph, path);
    Directory.CreateDirectory(Path.GetDirectoryName(file)!);
    File.WriteAllText(file, string.Concat(imports.Select(import => "import " + import + "\n")));
}
foreach (var (path, imports) in new (string, string[])[]
{
    ("lakefile.lean", []), ("Base.lean", []), ("Left.lean", ["Base"]), ("Right.lean", ["Base"]),
    ("Diamond.lean", ["Left", "Right"]), ("Enter.lean", ["Around"]), ("Around.lean", ["Enter"]),
    ("Cycle.lean", ["Enter"]), ("X/Helper.lean", []), ("Y/Helper.lean", []), ("Ambiguous.lean", ["Helper"]),
    ("Qualified.lean", ["X.Helper"]), ("Dangling.lean", ["Gone.Module", "Right"]), ("Witness.lean", []),
    ("Refutation.lean", ["Witness"]), ("Unused.lean", ["Base"]), ("Commented.lean", ["Y.Unused -- import Unused"]),
    ("X/My Lemmas.lean", []), ("X/My.Lemmas.lean", []), ("Lemmas.lean", []),
    ("Spaced.lean", ["X.«My Lemmas»"]), ("Dotted.lean", ["«X».«My.Lemmas»"])
})
    Source(path, imports);
string[] graphProofs = ["Diamond", "Cycle", "Ambiguous", "Qualified", "Dangling", "Commented", "Spaced", "Dotted"];
Write(JsonSerializer.SerializeToNode(new
{
    schema = 1, proofRoot = "Graph", outputRoot = "GraphOutputs", defaults = new { assembly },
    gates = graphProofs.Select(name => new
    {
        name, method = "Missing::" + name + "()", profiles = new[] { "scalar" }, proof = name + ".lean",
        theorem = name + ".correctness",
        variants = name == "Diamond" ? [new { name = "refuted", assembly, expect = "rejected",
            refutation = new { proof = "Refutation.lean", theorem = "Refutation.refuted" } }] : Array.Empty<object>()
    })
})!.AsObject());
string[] GraphRows(params string[] changed) => Strings(Plan(["--plan", "1",
    .. changed.SelectMany(path => new[] { "--changed", Path.Combine(graph, path) })])["selected"]);
string[] diamond = ["Diamond/scalar/production", "Diamond/scalar/refuted"];
foreach (var (changed, rows) in new (string, string[])[]
{
    ("Base.lean", [.. diamond, "Dangling/scalar/production"]), ("Left.lean", diamond),
    ("Around.lean", ["Cycle/scalar/production"]), ("Cycle.lean", ["Cycle/scalar/production"]),
    ("X/Helper.lean", ["Ambiguous/scalar/production", "Qualified/scalar/production"]),
    ("Y/Helper.lean", ["Ambiguous/scalar/production"]), ("Witness.lean", ["Diamond/scalar/refuted"]),
    ("Unused.lean", []),
    // A quoted component is one file name, whatever it holds.
    ("X/My Lemmas.lean", ["Spaced/scalar/production"]), ("X/My.Lemmas.lean", ["Dotted/scalar/production"]),
    ("Lemmas.lean", []),
    // No import names the configuration, and only a changed Lean file is judged without extracting the rows.
    ("lakefile.lean", [.. diamond, .. graphProofs[1..].Select(name => name + "/scalar/production")])
})
{
    var selected = GraphRows(changed);
    Expect(selected.SequenceEqual(rows), $"Changing {changed} selected {string.Join(", ", selected)}");
}
Expect(GraphRows("Witness.lean", "Enter.lean").SequenceEqual(["Diamond/scalar/refuted", "Cycle/scalar/production"]),
    "Two changed helpers did not select the rows of both");
Console.WriteLine("PASS changed helpers through shared, diamond, cyclic, ambiguous, missing, quoted and refutation " +
    "imports");

// The rows share one assembly, and a copy of it without its PDB, so each file is read for several methods.
var sources = Directory.CreateDirectory(Path.Combine(root, "Sources")).FullName;
File.WriteAllText(Path.Combine(sources, "Sources.csproj"), """
    <Project Sdk="Microsoft.NET.Sdk">
      <PropertyGroup><TargetFramework>net11.0</TargetFramework></PropertyGroup>
    </Project>
    """);
foreach (var (name, code) in new[]
{
    ("First", "public static class First { public static ulong Id(ulong value) => Second.Id(value); }"),
    ("Second", "public static class Second { public static ulong Id(ulong value) => value; }"),
    ("Third", "public static class Third { public static ulong Id() => Limits.Largest; }"),
    ("Limits", "public static class Limits { public const ulong Largest = 7; }"),
    ("Spare", "public static class Spare { public static ulong Id(ulong value) => value; }")
})
    File.WriteAllText(Path.Combine(sources, name + ".cs"), code);
build = Execute(["dotnet", "build", Path.Combine(sources, "Sources.csproj"), "-c", "Release"]);
Expect(build.Code == 0, build.Output);
var unsourced = Directory.CreateDirectory(Path.Combine(root, "Unsourced")).FullName;
File.Copy(Path.Combine(sources, "bin", "Sources.dll"), Path.Combine(unsourced, "Sources.dll"));
Write(JsonSerializer.SerializeToNode(new
{
    schema = 1, proofRoot = "Graph", outputRoot = "SourceOutputs",
    gates = new[]
    {
        ("first", "First::Id(ulong)", "Sources/bin"), ("copy", "Second::Id(ulong)", "Unsourced"),
        ("second", "Second::Id(ulong)", "Sources/bin"), ("third", "Third::Id()", "Sources/bin"),
        ("linked", "Second::Id(ulong)", "Sources/bin")
    }.Select(gate => new
    {
        name = gate.Item1, method = gate.Item2, assembly = gate.Item3 + "/Sources.dll", profiles = new[] { "scalar" },
        proof = "Base.lean", theorem = "Base.correctness",
        references = gate.Item1 == "linked" ? ["Mapped/bin/Mapped.dll"] : Array.Empty<string>()
    })
})!.AsObject());
// The sources of a referenced assembly are not read, so any changed source selects the row that references one.
foreach (var (changed, gates) in new (string, string[])[]
{
    ("First", ["first", "copy", "linked"]), ("Second", ["first", "copy", "second", "linked"]),
    ("Third", ["copy", "third", "linked"]), ("Limits", ["first", "copy", "second", "third", "linked"]),
    ("Spare", ["copy", "linked"])
})
{
    var selected = Strings(Plan("--plan", "1", "--changed", Path.Combine(sources, changed + ".cs"))["selected"]);
    Expect(selected.SequenceEqual(gates.Select(name => name + "/scalar/production")),
        $"Changing {changed}.cs selected {string.Join(", ", selected)}");
}
Console.WriteLine("PASS changed sources through called methods, constants, unreached methods, a missing PDB and a " +
    "referenced assembly");
Write(Manifest());
var ignored = Plan("--plan", "2", "--changed", Path.Combine(root, "Notes", "Plan.md"));
Expect(Strings(ignored["selected"]).Length == 0 && Groups(ignored).Length == 0,
    "An ignored path selected rows, or an empty selection did not plan zero groups");
Fails(Gates("--changed", Path.Combine(root, "Notes", "Plan.md")), "No gates depend on the changed paths.",
    "A run with nothing selected passed");
Expect(Strings(Plan("--plan", "2", "--changed", Path.Combine(root, "Shared", "Source.cs"))["selected"])
    .SequenceEqual(all), "A path under an all prefix did not select every row");
Console.WriteLine("PASS --only, changed catalogs, proofs, ignored and all-selecting paths");

void Invalid(string expected, string message, Action<JsonObject> edit)
{
    var document = Manifest();
    edit(document);
    Write(document);
    Fails(Gates("--plan", "1"), expected, message);
}
JsonObject Gate(string name, string method) => JsonNode.Parse($$"""
    { "name": "{{name}}", "method": "{{method}}", "profiles": [ "scalar" ], "proof": "Second.lean",
      "theorem": "Second.correctness" }
    """)!.AsObject();
Invalid("overlaps between all and ignore", "Overlapping selection prefixes were accepted", document =>
    document["selection"]!["ignore"]!.AsArray().Add("Shared/Generated"));
Invalid("under imported or assumed contracts", "A conditional execution witness was accepted", document =>
    document["gates"]![1]!["assumptions"] = "assumptions.json");
Invalid("also generates", "A listed gate for a generated method was accepted", document =>
    document["gates"]!.AsArray().Add(Gate("extra", "Missing::Add(ulong,ulong)")));
Invalid("Invalid or duplicate gate entry Add-scalar", "A listed gate with a generated gate's name was accepted",
    document => document["gates"]!.AsArray().Add(Gate("Add-scalar", "Missing::Other(ulong,ulong)")));
Invalid("overlaps that of", "Overlapping generated roots were accepted", document =>
    document["generatedRoot"] = "Bindings/Variants");
Invalid("or takes it from defaults", "A gate without an assembly or defaults was accepted", document =>
    document.Remove("defaults"));
Write(Manifest());
Console.WriteLine("PASS manifest errors for selection prefixes, catalog collisions and defaults");

// Each group runs from the saved plan; its results carry the manifest digest and the revision.
var planPath = Path.Combine(root, "plan.json");
var saved = Plan("--plan", "2");
File.WriteAllText(planPath, saved.ToJsonString());
var stale = Path.Combine(root, "Outputs", "first", ContentKey("scalar")[..12], "production");
Directory.CreateDirectory(stale);
File.WriteAllText(Path.Combine(stale, "verified.json"), "{}");
File.WriteAllText(Path.Combine(stale, "failed.json"), "{}");
var results = Path.Combine(root, "Results");
foreach (var (id, _, _) in Groups(saved))
{
    var run = Gates("--plan-group", planPath, id, "--results", Path.Combine(results, id, "results.json"));
    Expect(run.Code == 1 && run.Output.Contains("(stage: extraction)"),
        "A group did not run its rows to their extraction failures:\n" + run.Output);
}
Expect(!File.Exists(Path.Combine(stale, "verified.json")) && !File.Exists(Path.Combine(stale, "failed.json")),
    "A row that failed extraction kept an earlier certificate or failure report");
var first = JsonNode.Parse(File.ReadAllText(Path.Combine(results, "job-1", "results.json")))!.AsObject();
Expect(first["manifest"]!.GetValue<string>() == saved["manifest"]!.GetValue<string>() &&
    first["revision"]?.GetValue<string>() == saved["revision"]?.GetValue<string>() &&
    first["rows"]!.AsArray().Select(row => row!["id"]!.GetValue<string>())
        .SequenceEqual(Strings(saved["groups"]![0]!["rows"])),
    "A group's results did not carry the plan's digest, revision and rows");

(int Code, string Output, string Stdout) Require() => Gates("--require-results", results, "--plan", planPath);
void CheckReport(string? problem = null, string[]? omitted = null, string status = "verified")
{
    var run = Gates("--require-results", results, "--plan", planPath, "--format", "json");
    var report = JsonNode.Parse(run.Stdout)!;
    var merged = report["results"]!;
    var rows = merged["rows"]!.AsArray();
    var problems = Strings(report["problems"]);
    Expect(run.Code == (problem is null ? 0 : 1) && report["passed"]!.GetValue<bool>() == (problem is null) &&
        (problem is null ? problems.Length == 0 : problems.Any(message => message.StartsWith(problem))) &&
        JsonNode.DeepEquals(merged["manifest"], saved["manifest"]) &&
        JsonNode.DeepEquals(merged["revision"], saved["revision"]) &&
        rows.Select(row => row!["id"]!.GetValue<string>()).SequenceEqual(all.Except(omitted ?? [])) &&
        rows.All(row => !row!.AsObject().ContainsKey("importAssurance")) &&
        rows.All(row => row!["status"]!.GetValue<string>() == status &&
            row["outcome"]!.GetValue<string>() == (status == "failed" ? "error" : status)),
        "Unexpected merged results: " + run.Output);
}
var failing = Require();
Expect(failing.Code == 1 && all.All(id => failing.Output.Contains($"FAILED {id} (status: failed, stage: extraction)")),
    "Failed rows were not reported by id:\n" + failing.Output);
CheckReport("FAILED ", status: "failed");
string? secondResult = null;
foreach (var file in Directory.GetFiles(results, "*.json", SearchOption.AllDirectories))
{
    var document = JsonNode.Parse(File.ReadAllText(file))!.AsObject();
    foreach (var row in document["rows"]!.AsArray())
    {
        row!["status"] = "verified";
        // The merged outcome is computed from the current verdict even if a shard supplied a stale field.
        row["outcome"] = "unproved";
        if (row["id"]!.GetValue<string>() == all[0])
            row["importAssurance"] = new JsonObject { ["published"] = new JsonArray() };
        if (row["gate"]!.GetValue<string>() == "second") secondResult = file;
    }
    File.WriteAllText(file, document.ToJsonString());
}
CheckReport("FAILED second/scalar/production (missing or different expected contract");
var group = JsonNode.Parse(File.ReadAllText(secondResult!))!;
var pinned = group["rows"]!.AsArray().Single(row => row!["gate"]!.GetValue<string>() == "second")!;
pinned["expectedContract"] = JsonSerializer.SerializeToNode(reviewed with { sha256 = new string('b', 64) });
File.WriteAllText(secondResult!, group.ToJsonString());
CheckReport("FAILED second/scalar/production (missing or different expected contract");
pinned["expectedContract"] = JsonSerializer.SerializeToNode(reviewed);
File.WriteAllText(secondResult!, group.ToJsonString());
CheckReport("FAILED second/scalar/production (missing or different execution witness");
pinned["nonVacuity"] = JsonSerializer.SerializeToNode(new
{
    theorem = reviewed.witness.theorem, kind = reviewed.witness.kind, axioms = new[] { "sorryAx" }
});
File.WriteAllText(secondResult!, group.ToJsonString());
CheckReport("FAILED second/scalar/production (missing or different execution witness");
pinned["nonVacuity"]!["axioms"] = new JsonArray();
File.WriteAllText(secondResult!, group.ToJsonString());
var legacy = Require();
Expect(legacy.Code == 0 && legacy.Output.Contains($"{all.Length} with unknown import information") &&
    !legacy.Output.Contains("with no contract imports"),
    "Results without proof reports must keep import information unknown:\n" + legacy.Output);
CheckReport();

// Use the same premise and assumption builders as the verifier for an interface-only caller.
const string member = "Limits::System.Int32 Limits.ILimits::get_MaxSize()";
var extraction = JsonSerializer.SerializeToElement(new
{
    methods = new[] { "SizeLimit" },
    interfaceContracts = new[] { new
    {
        slot = 0, identity = member, member = "get_MaxSize", contractConstant = "Limits.maxSize", contractKind = "method"
    } }
});
var caller = new Report(1, "", "", "SizeLimit.correctness", [], "", new(), BindingSection.Default,
    contractImports: ContractImportAssumptions(extraction), imports: PublishedImports(extraction),
    interfaceContracts: InterfaceContractAssumptions(extraction), assumedContracts: AssumedContractsOrNull(extraction));
var assurance = ImportAssurance(caller);
Expect(assurance is { published: [], assumed: [member], locallyComposed: false } &&
    ImportAssurance(caller with { assumedContracts = null }) is null &&
    ImportAssurance(caller with { contractImports = [] }) is null,
    "A checked interface contract contributes a premise and an unproved assumption");
var exampleFile = Path.Combine(results, "job-1", "results.json");
var savedExample = File.ReadAllText(exampleFile);
var example = JsonNode.Parse(savedExample)!;
var conditional = example["rows"]!.AsArray().First(row => row!["gate"]!.GetValue<string>() != "second")!;
conditional["status"] = "verified-assuming";
conditional["importAssurance"] = JsonSerializer.SerializeToNode(assurance);
File.WriteAllText(exampleFile, example.ToJsonString());
var gathered = Require();
Expect(gathered.Code == 0 && gathered.Output.Contains("1 verified assuming unproved contracts") &&
    gathered.Output.Contains($"{all.Length - 1} with unknown import information"),
    "The interface caller should be counted as conditional:\n" + gathered.Output);
File.WriteAllText(exampleFile, savedExample);

var second = Path.Combine(results, "job-2", "results.json");
var secondText = File.ReadAllText(second);
File.Delete(second);
var missing = Require();
Expect(missing.Code == 1 && Strings(saved["groups"]![1]!["rows"]).All(id => missing.Output.Contains("MISSING " + id)),
    "Missing results were not reported by id:\n" + missing.Output);
File.WriteAllText(second, secondText);
var copy = Path.Combine(results, "copy", "results.json");
Directory.CreateDirectory(Path.GetDirectoryName(copy)!);
File.WriteAllText(copy, secondText);
Fails(Require(), "DUPLICATE " + Strings(saved["groups"]![1]!["rows"])[0], "A duplicated result was accepted");
CheckReport("DUPLICATE ", Strings(saved["groups"]![1]!["rows"]));
var foreign = JsonNode.Parse(secondText)!.AsObject();
foreign["revision"] = "another";
File.WriteAllText(copy, foreign.ToJsonString());
Fails(Require(), "FOREIGN " + Strings(saved["groups"]![1]!["rows"])[0], "A result of another revision was accepted");
File.Delete(second);
CheckReport("FOREIGN ", Strings(saved["groups"]![1]!["rows"]));
File.WriteAllText(second, secondText);
File.WriteAllText(copy, "{ \"schema\": 1 }");
Fails(Require(), "Not a gates results file", "A file that is not a results file was accepted");
File.Delete(copy);
Expect(Require().Code == 0, "Restored results did not satisfy the plan");
var initFailed = JsonNode.Parse(secondText)!.AsObject();
initFailed["rows"]![0]!["status"] = "failed";
initFailed["rows"]![0]!["stage"] = "kernel replay";
initFailed["rows"]![0]!["failure"] = new JsonObject
{
    ["schema"] = 1, ["kind"] = FailureReports.ProcessInitFailed, ["stage"] = "kernel replay",
    ["theorem"] = "T", ["module"] = "M", ["proof"] = "P.lean", ["output"] = "out",
    ["diagnostics"] = new JsonArray(), ["message"] = "Command failed (-1073741502): leancil-audit",
    ["rerun"] = new JsonArray()
};
File.WriteAllText(second, initFailed.ToJsonString());
var initCheck = Require();
var initRowId = Strings(saved["groups"]![1]!["rows"])[0];
Expect(initCheck.Code == 1 && initCheck.Output.Contains(
    $"FAILED {initRowId} (status: failed, stage: kernel replay, kind: {FailureReports.ProcessInitFailed})"),
    "A process-init-failed row was not distinguished by kind:\n" + initCheck.Output);
File.WriteAllText(second, secondText);
var emptyPlan = Path.Combine(root, "empty.json");
File.WriteAllText(emptyPlan, ignored.ToJsonString());
Expect(Gates("--require-results", Path.Combine(root, "None"), "--plan", emptyPlan).Code == 0,
    "A plan with no rows did not pass");
Write(Manifest().Also(document => document["gates"]![1]!["theorem"] = "Second.other"));
Fails(Gates("--plan-group", planPath, "job-1"), "The plan was made for manifest",
    "A plan of another manifest ran");
Fails(Require(), "The plan was made for manifest", "Results were checked against a plan of another manifest");
Console.WriteLine("PASS plan groups, results headers, stale certificates and required results");

// A row's error names only its own method, though one process attempted every row.
Write(Manifest());
var trace = Path.Combine(root, "Trace");
var failedResults = Path.Combine(root, "failed.json");
var failedRun = Execute(["dotnet", ExtractorPath, "gates", manifest, "--results", failedResults],
    environment: new Dictionary<string, string> { ["LEANCIL_TRACE_DIRECTORY"] = trace });
Expect(failedRun.Code == 1, "Rows whose methods are absent passed:\n" + failedRun.Output);
var failedRows = JsonNode.Parse(File.ReadAllText(failedResults))!["rows"]!.AsArray();
string[] absent = ["Missing::First(ulong,ulong)", "Missing::Second(ulong,ulong)", "Missing::Add(ulong,ulong)",
    "Missing::Sub(ulong,ulong)"];
foreach (var row in failedRows)
{
    var error = row!["error"]!.GetValue<string>();
    var gate = row["gate"]!.GetValue<string>().Split('-')[0];
    var method = $"Missing::{char.ToUpperInvariant(gate[0])}{gate[1..]}(ulong,ulong)";
    Expect(row["stage"]!.GetValue<string>() == "extraction" && row["extraction"]!.GetValue<string>() == "failed" &&
        error.StartsWith("Command failed (1): dotnet ", StringComparison.Ordinal) &&
        absent.Where(name => error.Contains(name, StringComparison.Ordinal)).SequenceEqual([method]),
        $"The row of {method} did not report its own extraction failure:\n{row.ToJsonString()}");
}
var extractions = Directory.GetFiles(trace, "*.jsonl").SelectMany(File.ReadLines)
    .Count(line => Strings(JsonNode.Parse(line)!["command"]).Contains("generated-extraction-batch"));
Expect(failedRows.Count == all.Length && extractions == 1,
    $"{failedRows.Count} failing rows took {extractions} extraction processes");
Console.WriteLine("PASS one extraction process reports the failure of every row");
Directory.Delete(root, recursive: true);

static class JsonObjectExtensions
{
    /// <summary>`document` after `edit` changes it.</summary>
    internal static JsonObject Also(this JsonObject document, Action<JsonObject> edit)
    {
        edit(document);
        return document;
    }
}
