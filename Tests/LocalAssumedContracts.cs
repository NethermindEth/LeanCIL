#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Text.Json;
using System.Text.Json.Nodes;

// A caller assumes the contract of a method of its own assembly: it verifies assuming it, its gate shows
// verified-assuming, and once a gate proves that contract of the method the caller's row is verified-composed.
const string VerifiedAssuming = "verified-assuming";
const string VerifiedComposed = "verified-composed";
var root = At("artifacts/LocalAssumedContracts-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(root);
string[] cli = ["dotnet", ExtractorPath];
var revision = Run(["git", "rev-parse", "HEAD"], Root).Trim();
// Two builds of one assembly identity whose bodies differ, so their SHA-256 pins differ.
string Dependency(string build, string body)
{
    var directory = Path.Combine(root, build);
    Directory.CreateDirectory(directory);
    File.WriteAllText(Path.Combine(directory, "LocalDep.csproj"),
        "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net11.0</TargetFramework>" +
        "<AssemblyName>LocalDep</AssemblyName><Optimize>true</Optimize></PropertyGroup></Project>");
    File.WriteAllText(Path.Combine(directory, "LocalDep.cs"),
        "namespace LocalDep;\npublic static class Source\n{\n    public static ulong Read(ulong value) => " + body +
        ";\n}\n");
    Run(["dotnet", "build", Path.Combine(directory, "LocalDep.csproj"), "-c", "Release"]);
    return Path.Combine(directory, "bin/LocalDep.dll");
}
var firstDependency = Dependency("DependencyOne", "value + 1");
var secondDependency = Dependency("DependencyTwo", "value + 2");
var project = Path.Combine(root, "Fixture");
Directory.CreateDirectory(project);
File.WriteAllText(Path.Combine(project, "Fixture.csproj"),
    "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net11.0</TargetFramework>" +
    "<AssemblyName>LocalFixture</AssemblyName><Optimize>true</Optimize></PropertyGroup><ItemGroup>" +
    "<Reference Include=\"LocalDep\"><HintPath>" + firstDependency + "</HintPath></Reference></ItemGroup></Project>");
File.WriteAllText(Path.Combine(project, "Fixture.cs"), """
namespace LocalFixture;
public static class Ops
{
    public static ulong AddOne(ulong value) => unchecked(value - ulong.MaxValue);
    public static ulong Entry(ulong value) => AddOne(value);
    public static ulong Other(ulong value) => unchecked(value - ulong.MaxValue);
    public static ulong Generic<T>(ulong value) => value + 1;
    public static ulong NeedsInitialization(ulong value) => Initialized.Read(value);
}
public static class Initialized
{
    static readonly ulong Increment;
    static Initialized() => Increment = 1;
    public static ulong Read(ulong value) => value + Increment;
}
public class Counter
{
    public virtual ulong Next(ulong value) => value + 1;
    public ulong Plain(ulong value) => value + 1;
    public ulong Step(ulong value) => Next(value);
    public ulong StepPlain(ulong value) => Plain(value);
    public ulong ViaDependency(ulong value) => LocalDep.Source.Read(value);
    public ulong StepDependency(ulong value) => ViaDependency(value);
    public ulong Outer(ulong value) => StepPlain(value);
    public ulong Left(ulong value) => Right(value);
    public ulong Right(ulong value) => Left(value);
    public ulong Protected(ulong value)
    {
        try { return 1UL / value; }
        catch (System.DivideByZeroException) { return 0; }
    }
    public ulong StepProtected(ulong value) => Protected(value);
    public ulong WithFinally(ulong value)
    {
        ulong result = 0;
        try { result = 1UL / value; }
        finally { result += 1; }
        return result;
    }
    public ulong StepWithFinally(ulong value) => WithFinally(value);
    public ulong CatchCallsPlain(ulong value)
    {
        try { return 1UL / value; }
        catch (System.DivideByZeroException) { return Plain(value); }
    }
    public ulong StepCatchCallsPlain(ulong value) => CatchCallsPlain(value);
}
""");
Run(["dotnet", "build", Path.Combine(project, "Fixture.csproj"), "-c", "Release"]);
var dll = Path.Combine(project, "bin/LocalFixture.dll");

string[] proofs = ["CallerProof", "LocalAddOneProof", "LocalNeverProof", "LocalInlineNeverProof",
    "LocalTrivialCaller", "LocalOfNatNeverProof", "LocalShadowProgram", "LocalShadowNeverProof", "LocalFalseImports",
    "LocalFalseImportsProof"];
var consumer = Path.Combine(root, "Consumer");
Directory.CreateDirectory(consumer);
File.Copy(At("lean-toolchain"), Path.Combine(consumer, "lean-toolchain"));
File.WriteAllText(Path.Combine(consumer, "lakefile.toml"), "name = \"consumer\"\n[[require]]\nname = \"leancil\"\n" +
    "git = " + JsonSerializer.Serialize(Root.Replace('\\', '/')) + "\nrev = \"" + revision + "\"\n" +
    string.Join("", proofs.Select(proof => "[[lean_lib]]\nname = \"" + proof + "\"\n")));
Run(["lake", "update"], consumer);
File.Copy(At("Tests/ContractImports/Caller.lean"), Path.Combine(consumer, "CallerProof.lean"));
foreach (var proof in proofs.Skip(1))
    File.Copy(At("Tests/ContractImports/" + proof + ".lean"), Path.Combine(consumer, proof + ".lean"));
// The declaring modules lie outside the proof root: verification stages them from the extraction.
var contracts = Path.Combine(root, "Contracts");
Directory.CreateDirectory(Path.Combine(contracts, "Other"));
File.Copy(At("Tests/ContractImports/ImportFixture.lean"), Path.Combine(contracts, "LocalContracts.lean"));
File.Copy(At("Tests/ContractImports/LocalVacuous.lean"), Path.Combine(contracts, "LocalVacuous.lean"));
// The same constant names declared by different source: a second file binds them to other content.
File.Copy(At("Tests/ContractImports/ImportFixture.lean"), Path.Combine(contracts, "Other", "LocalContracts.lean"));
File.WriteAllText(Path.Combine(contracts, "Other", "LocalVacuous.lean"),
    File.ReadAllText(At("Tests/ContractImports/LocalVacuous.lean"))
        .Replace("post _ _ _ _ := True", "post _ _ _ _ := False", StringComparison.Ordinal));

const string Assumption = "AddOne returns its argument plus one.";
var assumptions = Path.Combine(contracts, "assumed.json");
void AssumeIn(string file, params object[] entries) => File.WriteAllText(file, JsonSerializer.Serialize(new
{
    schema = 1, modules = new[]
    {
        new { name = "LocalContracts", path = "LocalContracts.lean" },
        new { name = "LocalVacuous", path = "LocalVacuous.lean" }
    },
    contracts = entries
}));
void Assume(params object[] entries) => AssumeIn(assumptions, entries);
object Never(string method) => new
{
    method = "LocalFixture.Counter::" + method + "(ulong)", contract = "LocalVacuous.never",
    assumption = method + " is proved by its own gate."
};
object Entry(string method) => new { method, contract = "ImportFixture.addOne", assumption = Assumption };
string[] Extract(string method, string output) =>
    [.. cli, "extract", dll, "LocalFixture.Ops::" + method + "(ulong)", output, "--assume-contracts", assumptions];
void Reject(string method, string marker)
{
    var output = Path.Combine(root, "Rejected-" + Guid.NewGuid().ToString("N"));
    var rejected = Execute(Extract(method, output));
    if (rejected.Code != 1 || !rejected.Output.Contains(marker, StringComparison.Ordinal) ||
        File.Exists(Path.Combine(output, "identity.json")))
        throw new InvalidOperationException("An invalid assumed contract was accepted: " + rejected.Output);
}
Assume(Entry("LocalFixture.Ops::Generic(ulong)"));
Reject("Entry", "non-generic method other than a constructor");
Assume(Entry("LocalFixture.Ops::Missing(ulong)"));
Reject("Entry", "No method matches selector");
Assume(new { method = "LocalFixture.Ops::AddOne(ulong)", contract = "ImportFixture.addOne" });
Reject("Entry", "names a method, a contract constant, an assumption");
Console.WriteLine("PASS a generic, a missing and an unexplained assumed method reject");

Assume(Entry("LocalFixture.Initialized::Read(ulong)"));
var initialized = Execute(Extract("NeedsInitialization", Path.Combine(root, "Initialized")));
if (initialized.Code != 0 || !initialized.Stdout.Contains("static initialization", StringComparison.Ordinal))
    throw new InvalidOperationException("An assumed body hid its initialization obligation: " + initialized.Output);
Console.WriteLine("PASS an assumed helper reports the skipped initialization check");

Assume(Entry("LocalFixture.Ops::AddOne(ulong)"), Never("Next"), Never("Plain"), Never("ViaDependency"),
    Never("Left"), Never("Right"), Never("StepPlain"), Never("Protected"), Never("WithFinally"),
    Never("CatchCallsPlain"));
// Identical manifest bytes, different module content.
File.Copy(assumptions, Path.Combine(contracts, "Other", "assumed.json"));
var caller = Path.Combine(root, "CallerArtifact");
Run(Extract("Entry", caller));
var identity = JsonDocument.Parse(File.ReadAllText(Path.Combine(caller, "identity.json"))).RootElement;
var import = identity.GetProperty("imports").EnumerateArray().Single();
var addOne = import.GetProperty("identity").GetString()!;
if (!import.TryGetProperty("local", out var local) || local.GetProperty("hasThis").GetBoolean() ||
    import.GetProperty("closureDigest").GetString() != "" ||
    !addOne.EndsWith("::System.UInt64 LocalFixture.Ops::AddOne(System.UInt64)", StringComparison.Ordinal) ||
    !File.ReadAllText(Path.Combine(caller, "ExtractedImports.lean")).Contains("import LocalContracts",
        StringComparison.Ordinal))
    throw new InvalidOperationException("The assumed call was not bound to a local slot: " + import);
var checkedCaller = Execute([.. cli, "check", caller]);
if (checkedCaller.Code != 0) throw new InvalidOperationException("The replay failed: " + checkedCaller.Output);
var original = File.ReadAllText(assumptions);
File.WriteAllText(assumptions, original.Replace(Assumption, "Changed.", StringComparison.Ordinal));
var stale = Execute([.. cli, "check", caller]);
File.WriteAllText(assumptions, original);
if (stale.Code == 0) throw new InvalidOperationException("A changed assumption replayed: " + stale.Output);
Console.WriteLine("PASS a call of an assumed method binds a local slot that check replays and pins");

var verified = Execute([.. cli, "verify", caller, "--proof", Path.Combine(consumer, "CallerProof.lean"),
    "--proof-root", consumer]);
var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(caller, "verified.json"))).RootElement;
var accepted = report.GetProperty("imports").EnumerateArray().Single().GetProperty("acceptedVia").GetString();
var named = report.GetProperty("assumedContracts").EnumerateArray().Single();
var callerDigest = report.GetProperty("localContractDigests").GetProperty("ImportFixture.addOne").GetString();
if (verified.Code != 0 || named.GetProperty("identity").GetString() != addOne ||
    !Sha256Text(callerDigest) ||
    named.GetProperty("assumption").GetString() != Assumption ||
    accepted != "assumed-contract" ||
    !verified.Output.Contains("Verified assuming unproved contracts", StringComparison.Ordinal))
    throw new InvalidOperationException("The caller did not verify assuming the contract: " + verified.Output);
var full = Execute([.. cli, "verify", caller, "--proof", Path.Combine(consumer, "CallerProof.lean"),
    "--proof-root", consumer, "--force-full-verify"]);
if (full.Code != 1 || !full.Output.Contains("cannot check an assumed contract import", StringComparison.Ordinal))
    throw new InvalidOperationException("Full verification accepted a local assumption: " + full.Output);
Console.WriteLine("PASS the caller verifies assuming the contract, its report names it, and full verification refuses");

var gates = Path.Combine(root, "gates.json");
object Gate(string name, string method, string proof, string theorem, string? file = null,
    string? reference = null, string profile = "scalar", string? assembly = null) => new
{
    name, method = (method.Contains("::", StringComparison.Ordinal) ? method : "LocalFixture.Ops::" + method) +
        "(ulong)", profiles = new[] { profile }, proof, theorem, assumptions = file, assembly,
    references = reference is null ? null : new[] { Path.GetRelativePath(root, reference) }
};
void Gates(params object[] entries) => File.WriteAllText(gates, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = "Consumer", outputRoot = "GateOutputs",
    defaults = new { assembly = Path.GetRelativePath(root, dll), assumptions = "Contracts/assumed.json" },
    gates = entries
}));
JsonElement[] RunGates(string results, string[] statuses, params string[] markers)
{
    var run = Execute([.. cli, "gates", gates, "--results", results]);
    var rows = JsonDocument.Parse(File.ReadAllText(results)).RootElement.GetProperty("rows").EnumerateArray()
        .ToArray();
    int expectedCode = statuses.Contains("failed") ? 1 : 0;
    var actual = rows.Select(row => row.GetProperty("status").GetString());
    if (run.Code != expectedCode || !actual.SequenceEqual(statuses) ||
        markers.Any(marker => !run.Output.Contains(marker, StringComparison.Ordinal)))
        throw new InvalidOperationException("Unexpected gate statuses: " + run.Output);
    return rows;
}
var callerGate = Gate("caller", "Entry", "CallerProof.lean", "ExampleProof.correctness");
var calleeGate = Gate("callee", "AddOne", "LocalAddOneProof.lean", "LocalAddOneProof.correctness");
// Selecting by assembly extracts the two callers without running their proofs.
Gates(callerGate, Gate("direct", "Entry", "CallerProof.lean", "ExampleProof.correctness", file: ""));
var selection = Execute([.. cli, "gates", gates, "--plan", "1", "--changed", dll, "--format", "json"]);
if (selection.Code != 0) throw new InvalidOperationException("Assembly selection failed: " + selection.Output);
JsonElement SelectedIdentity(string name) => JsonDocument.Parse(File.ReadAllText(Directory.EnumerateFiles(
    Path.Combine(root, "GateOutputs", name), "identity.json", SearchOption.AllDirectories).Single())).RootElement;
var direct = SelectedIdentity("direct");
if (!SelectedIdentity("caller").TryGetProperty("assumedContractsFile", out _) ||
    direct.TryGetProperty("assumedContractsFile", out _) ||
    direct.GetProperty("methods").GetArrayLength() != 2 || direct.GetProperty("imports").GetArrayLength() != 0)
    throw new InvalidOperationException("Clearing the default did not restore the helper body: " + selection.Output);
var changedModule = Execute([.. cli, "gates", gates, "--plan", "1", "--changed",
    Path.Combine(contracts, "LocalContracts.lean"), "--format", "json"]);
if (changedModule.Code != 0 || !JsonDocument.Parse(changedModule.Stdout).RootElement.GetProperty("selected")
    .EnumerateArray().Select(id => id.GetString()).SequenceEqual(["caller/scalar/production"]))
    throw new InvalidOperationException("A module change selected the wrong entries: " + changedModule.Output);
Console.WriteLine("PASS an empty assumptions path clears the default for just that entry");

void CheckCallerImports(JsonElement row, bool discharged)
{
    var imports = row.GetProperty("importAssurance");
    if (imports.GetProperty("published").GetArrayLength() != 0 ||
        imports.GetProperty("assumed").EnumerateArray().Single().GetString() != addOne ||
        imports.GetProperty("locallyComposed").GetBoolean() != discharged ||
        row.GetProperty("status").GetString() != (discharged ? VerifiedComposed : VerifiedAssuming))
        throw new InvalidOperationException("Incorrect coverage of the local assumption: " + row);
}

Gates(callerGate);
var alone = RunGates(Path.Combine(root, "Alone", "results.json"), [VerifiedAssuming],
    "ASSUMING caller/scalar/production", "1 verified assuming unproved contracts");
CheckCallerImports(alone.Single(), discharged: false);
Console.WriteLine("PASS a gate that assumes an unproved contract is verified-assuming");

Gates(callerGate, calleeGate);
var results = Path.Combine(root, "Composed", "results.json");
var composed = RunGates(results, [VerifiedComposed, "verified"],
    "COMPOSED caller/scalar/production", "1 verified by composing proved contracts", "1 with no contract imports");
CheckCallerImports(composed[0], discharged: true);
var proves = composed[1].GetProperty("proves");
if (proves.GetProperty("identity").GetString() != addOne ||
    proves.GetProperty("contract").GetString() != "ImportFixture.addOne" ||
    proves.GetProperty("closureDigest").GetString() != callerDigest ||
    proves.GetProperty("libraryKey").GetString() != report.GetProperty("libraryKey").GetString() ||
    composed[0].GetProperty("assumes").EnumerateArray().Single().GetProperty("identity").GetString() != addOne)
    throw new InvalidOperationException("The rows did not record the composed contract: " + composed[1]);
string WritePlan(string name, int count)
{
    var path = Path.Combine(root, name + ".json");
    var groups = count.ToString(System.Globalization.CultureInfo.InvariantCulture);
    var planned = Execute([.. cli, "gates", gates, "--plan", groups, "--format", "json"]);
    if (planned.Code != 0) throw new InvalidOperationException("The gate plan failed: " + planned.Output);
    File.WriteAllText(path, planned.Stdout);
    return path;
}
var plan = WritePlan("plan", 2);
var required = Execute([.. cli, "gates", gates, "--require-results", Path.GetDirectoryName(results)!,
    "--plan", plan]);
if (required.Code != 0 || !required.Output.Contains("COMPOSED caller/scalar/production", StringComparison.Ordinal))
    throw new InvalidOperationException("The results check did not compose the rows: " + required.Output);
Console.WriteLine("PASS a gate proving the assumed contract turns its caller verified-composed, here and in the " +
    "results check");

// With the caller and callee rows in separate results files, only the results check can compose them.
void RunSeparateGroups(string path, string directory)
{
    var groups = JsonDocument.Parse(File.ReadAllText(path)).RootElement.GetProperty("groups");
    foreach (var group in groups.EnumerateArray())
    {
        var id = group.GetProperty("id").GetString()!;
        var file = Path.Combine(directory, id + ".json");
        var ran = Execute([.. cli, "gates", gates, "--plan-group", path, id, "--results", file]);
        if (ran.Code != 0 ||
            JsonDocument.Parse(File.ReadAllText(file)).RootElement.GetProperty("rows").GetArrayLength() != 1)
            throw new InvalidOperationException("A plan group did not hold exactly one row: " + ran.Output);
    }
}
var split = Path.Combine(root, "Split");
RunSeparateGroups(plan, split);
var across = Execute([.. cli, "gates", gates, "--require-results", split, "--plan", plan]);
if (across.Code != 0 || !across.Output.Contains("COMPOSED caller/scalar/production", StringComparison.Ordinal))
    throw new InvalidOperationException("The results check did not compose rows across files: " + across.Output);
void CheckMergedCaller(string directory, bool discharged)
{
    var run = Execute([.. cli, "gates", gates, "--require-results", directory, "--plan", plan, "--format", "json"]);
    if (run.Code != (discharged ? 0 : 1))
        throw new InvalidOperationException("Unexpected results check exit: " + run.Output);
    var rows = JsonDocument.Parse(run.Stdout).RootElement.GetProperty("results").GetProperty("rows");
    CheckCallerImports(rows.EnumerateArray().Single(row => row.GetProperty("gate").GetString() == "caller"),
        discharged);
}
CheckMergedCaller(split, discharged: true);
Console.WriteLine("PASS the results check composes a caller and callee proved in separate results files");

// Results can already say composed. Recheck their evidence after collecting only unique rows from this plan.
void CheckUncovered(string name, Action<JsonArray> change, string? problem = null)
{
    var changed = JsonNode.Parse(File.ReadAllText(results))!;
    change(changed["rows"]!.AsArray());
    var directory = Path.Combine(root, name);
    Directory.CreateDirectory(directory);
    File.WriteAllText(Path.Combine(directory, "results.json"), changed.ToJsonString());
    var checkedRows = Execute([.. cli, "gates", gates, "--require-results", directory, "--plan", plan]);
    if (checkedRows.Code != (problem is null ? 0 : 1) ||
        problem is not null && !checkedRows.Output.Contains(problem, StringComparison.Ordinal) ||
        !checkedRows.Output.Contains("ASSUMING caller/scalar/production", StringComparison.Ordinal) ||
        checkedRows.Output.Contains("COMPOSED caller/scalar/production", StringComparison.Ordinal))
        throw new InvalidOperationException(name + " incorrectly discharged a caller: " + checkedRows.Output);
}
foreach (var field in new[] { "libraryKey", "closureDigest" })
{
    CheckUncovered("different-" + field, rows => rows[1]!["proves"]![field] = new string('0', 64));
    CheckUncovered("missing-" + field, rows =>
    {
        rows[0]!["assumes"]![0]!.AsObject().Remove(field);
        rows[1]!["proves"]!.AsObject().Remove(field);
    });
}
CheckUncovered("duplicate-callee", rows => rows.Add(rows[1]!.DeepClone()), "DUPLICATE callee/scalar/production");
CheckUncovered("missing-callee", rows => rows.RemoveAt(1), "MISSING callee/scalar/production");
CheckMergedCaller(Path.Combine(root, "missing-callee"), discharged: false);
Console.WriteLine("PASS composition needs unique rows and matching library and contract digests");

// The same contract proved of another method discharges nothing.
Gates(callerGate, Gate("callee", "Other", "LocalAddOneProof.lean", "LocalAddOneProof.correctness"));
RunGates(Path.Combine(root, "Mismatched", "results.json"), [VerifiedAssuming, "verified"],
    "ASSUMING caller/scalar/production");
Console.WriteLine("PASS a gate proving the contract of another method leaves the caller verified-assuming");

// Each soundness rule of discharge, against a control that composes. The trivial caller verifies
// whatever it assumes, and `never` holds of every method, so only the discharge rules decide.
var stepPlain = Gate("plain-caller", "LocalFixture.Counter::StepPlain", "LocalTrivialCaller.lean",
    "LocalTrivialCaller.correctness");
Gates(stepPlain, Gate("plain", "LocalFixture.Counter::Plain", "LocalNeverProof.lean", "LocalNeverProof.correctness"),
    Gate("virtual-caller", "LocalFixture.Counter::Step", "LocalTrivialCaller.lean", "LocalTrivialCaller.correctness"),
    Gate("virtual", "LocalFixture.Counter::Next", "LocalNeverProof.lean", "LocalNeverProof.correctness"));
var dispatch = RunGates(Path.Combine(root, "Dispatch", "results.json"),
    [VerifiedComposed, "verified", VerifiedAssuming, "verified"],
    "COMPOSED plain-caller/scalar/production", "ASSUMING virtual-caller/scalar/production");
string Obligation(JsonElement row) => JsonDocument.Parse(File.ReadAllText(
    Path.Combine(row.GetProperty("output").GetString()!, "verified.json"))).RootElement
    .GetProperty("imports")[0].GetProperty("deploymentObligation").GetString()!;
var virtualObligation = Obligation(dispatch[2]);
var step = Execute([.. cli, "extract", dll, "LocalFixture.Counter::Step(ulong)", Path.Combine(root, "Virtual"),
    "--assume-contracts", assumptions]);
if (step.Code != 0 || !step.Stdout.Contains(virtualObligation, StringComparison.Ordinal) ||
    !virtualObligation.Contains("every reachable override", StringComparison.Ordinal) ||
    !virtualObligation.Contains("result and effect", StringComparison.Ordinal) ||
    Obligation(dispatch[0]).Contains("override", StringComparison.Ordinal))
    throw new InvalidOperationException("The virtual contract lost its dispatch obligations: " + step.Output);
Console.WriteLine("PASS a proof of a virtual method's own body discharges no callvirt that may reach an " +
    "override, while a non-virtual callee's does");

Gates(stepPlain, Gate("plain", "LocalFixture.Counter::Plain", "LocalInlineNeverProof.lean",
    "LocalInlineNeverProof.correctness"));
RunGates(Path.Combine(root, "Inline", "results.json"), [VerifiedAssuming, "verified"],
    "ASSUMING plain-caller/scalar/production");
Console.WriteLine("PASS a contract declared in the proof module itself discharges nothing");

Gates(stepPlain, Gate("plain", "LocalFixture.Counter::Plain", "LocalNeverProof.lean", "LocalNeverProof.correctness",
    "Contracts/Other/assumed.json"));
RunGates(Path.Combine(root, "OtherContent", "results.json"), [VerifiedAssuming, "verified"],
    "ASSUMING plain-caller/scalar/production");
Console.WriteLine("PASS a proof of a same-named contract declared by other source discharges nothing");

// The source is identical but include_str sees each extraction's own generated program.
var varying = Path.Combine(root, "Varying");
var varyingResults = Path.Combine(varying, "Results");
Directory.CreateDirectory(varyingResults);
File.Copy(Path.Combine(contracts, "LocalContracts.lean"), Path.Combine(varying, "LocalContracts.lean"));
File.WriteAllText(Path.Combine(varying, "LocalVacuous.lean"),
    File.ReadAllText(Path.Combine(contracts, "LocalVacuous.lean")).Replace("post _ _ _ _ := True",
        "post _ _ _ _ := (include_str \"Extracted.lean\") = \"\"", StringComparison.Ordinal));
var varyingFile = Path.Combine(varying, "assumed.json");
AssumeIn(varyingFile, Never("Plain"));
Gates(Gate("caller", "LocalFixture.Counter::StepPlain", "LocalTrivialCaller.lean",
        "LocalTrivialCaller.correctness", varyingFile),
    Gate("callee", "LocalFixture.Counter::Plain", "LocalNeverProof.lean", "LocalNeverProof.correctness",
        varyingFile));
var varyingPlan = Path.Combine(varying, "plan.json");
var varyingSelection = Execute([.. cli, "gates", gates, "--plan", "2", "--format", "json"]);
if (varyingSelection.Code != 0) throw new InvalidOperationException(varyingSelection.Output);
File.WriteAllText(varyingPlan, varyingSelection.Stdout);
JsonElement VerifySeparately(string name)
{
    var file = Path.Combine(varyingResults, name + ".json");
    Run([.. cli, "gates", gates, "--only", name, "--results", file],
        environment: new Dictionary<string, string> { ["LEANCIL_DISABLE_SUCCESS_CACHE"] = "true" });
    return JsonDocument.Parse(File.ReadAllText(file)).RootElement.GetProperty("rows")[0];
}
var differingAssumption = VerifySeparately("caller").GetProperty("assumes")[0];
var differingProof = VerifySeparately("callee").GetProperty("proves");
var varyingCheck = Run([.. cli, "gates", gates, "--require-results", varyingResults, "--plan", varyingPlan]);
if (differingAssumption.GetProperty("modulesDigest").GetString() != differingProof.GetProperty("modulesDigest")
        .GetString() ||
    differingAssumption.GetProperty("closureDigest").GetString() == differingProof.GetProperty("closureDigest")
        .GetString() ||
    !varyingCheck.Contains("ASSUMING caller/scalar/production", StringComparison.Ordinal))
    throw new InvalidOperationException("Different definitions must stay conditional: " + varyingCheck);
Console.WriteLine("PASS identical sources elaborated to different definitions cannot compose");

// Against the composing `LocalNeverProof` control above: a numeral whose instance denotes another method, a
// single-component name that prints as the generated program, and an import premise the proof declares itself
// each leave the caller assuming.
foreach (var (proof, marker) in new[]
{
    ("LocalOfNatNeverProof", "OfNat"), ("LocalShadowNeverProof", "Shadow"), ("LocalFalseImportsProof", "FalseImports")
})
{
    Gates(stepPlain, Gate("plain", "LocalFixture.Counter::Plain", proof + ".lean", proof + ".correctness"));
    var rows = RunGates(Path.Combine(root, marker, "results.json"), [VerifiedAssuming, "failed"],
        "ASSUMING plain-caller/scalar/production");
    if (rows[1].GetProperty("stage").GetString() != "statement identity")
        throw new InvalidOperationException("A forged claim failed before checking its statement: " + rows[1]);
}
Console.WriteLine("PASS a proof about another method index, another program named alike or under its own import " +
    "premise discharges nothing");

// A callee that calls into a reference was proved against that reference's bytes: a caller that pins another
// build of the same assembly identity is not discharged by it, while one that pins the same build is.
var viaDependency = Gate("dependency", "LocalFixture.Counter::ViaDependency", "LocalNeverProof.lean",
    "LocalNeverProof.correctness", reference: firstDependency);
foreach (var (linked, status, marker) in new[]
{
    (secondDependency, VerifiedAssuming, "ASSUMING"),
    (firstDependency, VerifiedComposed, "COMPOSED")
})
{
    Gates(Gate("dependency-caller", "LocalFixture.Counter::StepDependency", "LocalTrivialCaller.lean",
        "LocalTrivialCaller.correctness", reference: linked), viaDependency);
    RunGates(Path.Combine(root, "Dependency-" + marker, "results.json"), [status, "verified"],
        marker + " dependency-caller/scalar/production");
}
Console.WriteLine("PASS a callee proved against one build of a reference discharges only a caller pinning that build");

// No row with import slots can be relocated as a closed callee, even once its own premises were covered.
object Conditional(string method) => Gate(method, "LocalFixture.Counter::" + method, "LocalTrivialCaller.lean",
    "LocalTrivialCaller.correctness");
Gates(Conditional("Left"), Conditional("Right"), Conditional("Outer"), stepPlain,
    Gate("plain", "LocalFixture.Counter::Plain", "LocalNeverProof.lean", "LocalNeverProof.correctness"),
    Conditional("CatchCallsPlain"), Conditional("StepCatchCallsPlain"));
var graph = RunGates(Path.Combine(root, "Graph", "results.json"),
    [VerifiedAssuming, VerifiedAssuming, VerifiedAssuming, VerifiedComposed, "verified",
        VerifiedComposed, VerifiedAssuming]);
if (graph[3].TryGetProperty("proves", out _) || graph[5].TryGetProperty("proves", out _))
    throw new InvalidOperationException("A callee with imports was credited as a closed proof.");
if (!JsonElement.DeepEquals(graph[5].GetProperty("assumes").EnumerateArray().Single(), graph[4].GetProperty("proves")))
    throw new InvalidOperationException("The call in CatchCallsPlain did not import Plain.");
Console.WriteLine("PASS cycles and calls through a composed row stay conditional");

// An unconditional proof cannot replace the generated import premise, even for a vacuous contract.
Gates(Conditional("StepCatchCallsPlain"), Gate("direct-catch", "LocalFixture.Counter::CatchCallsPlain",
    "LocalNeverProof.lean", "LocalNeverProof.correctness"));
var openCallee = RunGates(Path.Combine(root, "DirectCatch", "results.json"), [VerifiedAssuming, "failed"]);
if (openCallee[1].GetProperty("stage").GetString() != "theorem audit" ||
    openCallee[1].TryGetProperty("proves", out _))
    throw new InvalidOperationException("Unexpected audit of an unconditional open callee: " + openCallee[1]);
Console.WriteLine("PASS an unconditional proof of a callee that imports Plain cannot discharge its caller");

void CheckHandlerCaller(JsonElement caller, JsonElement collected, JsonElement proved, bool matches)
{
    var expected = matches ? VerifiedComposed : VerifiedAssuming;
    var premise = caller.GetProperty("assumes").EnumerateArray().Single();
    if (JsonElement.DeepEquals(premise, proved) != matches)
        throw new InvalidOperationException("Wrong contract identity for " + caller);
    foreach (var row in new[] { caller, collected })
    {
        var assurance = row.GetProperty("importAssurance");
        if (row.GetProperty("status").GetString() != expected ||
            row.GetProperty("outcome").GetString() != expected ||
            assurance.GetProperty("locallyComposed").GetBoolean() != matches ||
            !JsonElement.DeepEquals(premise, row.GetProperty("assumes").EnumerateArray().Single()) ||
            !JsonElement.DeepEquals(premise.GetProperty("identity"), assurance.GetProperty("assumed")[0]))
            throw new InvalidOperationException("Inconsistent local composition: " + row);
    }
}

// Both methods use LocalVacuous.never. Only the caller of the proved method can use its proof.
foreach (var (method, other) in new[] { ("Protected", "WithFinally"), ("WithFinally", "Protected") })
{
    Gates(Conditional("Step" + method), Conditional("Step" + other),
        Gate(method, "LocalFixture.Counter::" + method, "LocalNeverProof.lean", "LocalNeverProof.correctness"));
    var together = RunGates(Path.Combine(root, method, "results.json"),
        [VerifiedComposed, VerifiedAssuming, "verified"]);
    if (SelectedIdentity(method).GetProperty("assumedContractsFile").GetProperty("handlerFree").GetBoolean())
        throw new InvalidOperationException("Missing exception clause on " + method);
    var proved = together[2].GetProperty("proves");
    var handlerPlan = WritePlan(method + "Plan", 3);
    var directory = Path.Combine(root, method + "Groups");
    RunSeparateGroups(handlerPlan, directory);
    var collected = Execute([.. cli, "gates", gates, "--require-results", directory, "--plan", handlerPlan,
        "--format", "json"]);
    if (collected.Code != 0) throw new InvalidOperationException("Collection failed: " + collected.Output);
    var merged = JsonDocument.Parse(collected.Stdout).RootElement.GetProperty("results").GetProperty("rows")
        .EnumerateArray().ToDictionary(row => row.GetProperty("gate").GetString()!);
    if (merged[method].GetProperty("status").GetString() != "verified" ||
        merged[method].GetProperty("outcome").GetString() != "verified" ||
        !JsonElement.DeepEquals(proved, merged[method].GetProperty("proves")))
        throw new InvalidOperationException("Collection changed the proved method: " + method);
    CheckHandlerCaller(together[0], merged["Step" + method], proved, matches: true);
    CheckHandlerCaller(together[1], merged["Step" + other], proved, matches: false);
}
Console.WriteLine("PASS catch and finally callees discharge only matching callers together and across groups");

// Two files share a free-text name. Only the second callee has the caller's actual capabilities.
void Profile(string file, bool sha3)
{
    var profile = identity.GetProperty("profile").EnumerateObject().ToDictionary(
        field => JsonNamingPolicy.CamelCase.ConvertName(field.Name), field => (object)field.Value);
    profile["name"] = "same-name";
    profile["architecture"] = "arm64";
    profile["armBase64"] = profile["advSimd"] = profile["vector128Accelerated"] = true;
    profile["armSha3"] = sha3;
    File.WriteAllText(Path.Combine(root, file), JsonSerializer.Serialize(profile));
}
Profile("caller.json", false);
Profile("enabled.json", true);
Profile("disabled.json", false);
foreach (var (profile, status) in new[] { ("enabled", VerifiedAssuming), ("disabled", VerifiedComposed) })
{
    Gates(Gate("caller", "Entry", "CallerProof.lean", "ExampleProof.correctness", profile: "@caller.json"),
        Gate("callee", "AddOne", "LocalAddOneProof.lean", "LocalAddOneProof.correctness",
            profile: "@" + profile + ".json"));
    RunGates(Path.Combine(root, "Profile-" + profile, "results.json"), [status, "verified"]);
}
Console.WriteLine("PASS profiles with equal names compose only when the complete feature settings agree");

// Here the assumption itself, not just a transitive dependency, names a pinned reference's MethodDef.
var pinnedFile = Path.Combine(contracts, "pinned.json");
AssumeIn(pinnedFile, new { method = "LocalDep.Source::Read(ulong)", contract = "LocalVacuous.never",
    assumption = "Read has a separate proof." });
Gates(Gate("uses-reference", "LocalFixture.Counter::ViaDependency", "LocalTrivialCaller.lean",
        "LocalTrivialCaller.correctness", pinnedFile, firstDependency),
    Gate("reference", "LocalDep.Source::Read", "LocalNeverProof.lean", "LocalNeverProof.correctness",
        pinnedFile, assembly: firstDependency));
RunGates(Path.Combine(root, "Pinned", "results.json"), [VerifiedComposed, "verified"]);
Console.WriteLine("PASS a contract assumed of a pinned method composes with a proof rooted in that assembly");
