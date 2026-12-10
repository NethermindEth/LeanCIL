#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Text.Json;

// A caller assumes the contract of a method of its own assembly: it verifies assuming it, its gate shows
// verified-assuming, and once a gate proves that contract of the method the caller's row is verified-composed.
var root = At("artifacts/LocalAssumedContracts-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(root);
string[] cli = ["dotnet", ExtractorPath];
var revision = Run(["git", "rev-parse", "HEAD"], Root).Trim();
var project = Path.Combine(root, "Fixture");
Directory.CreateDirectory(project);
File.WriteAllText(Path.Combine(project, "Fixture.csproj"),
    "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net11.0</TargetFramework>" +
    "<AssemblyName>LocalFixture</AssemblyName><Optimize>true</Optimize></PropertyGroup></Project>");
File.WriteAllText(Path.Combine(project, "Fixture.cs"), """
namespace LocalFixture;
public static class Ops
{
    public static ulong AddOne(ulong value) => unchecked(value - ulong.MaxValue);
    public static ulong Entry(ulong value) => AddOne(value);
    public static ulong Other(ulong value) => unchecked(value - ulong.MaxValue);
    public static ulong Generic<T>(ulong value) => value + 1;
}
""");
Run(["dotnet", "build", Path.Combine(project, "Fixture.csproj"), "-c", "Release"]);
var dll = Path.Combine(project, "bin/LocalFixture.dll");

var consumer = Path.Combine(root, "Consumer");
Directory.CreateDirectory(consumer);
File.Copy(At("lean-toolchain"), Path.Combine(consumer, "lean-toolchain"));
File.WriteAllText(Path.Combine(consumer, "lakefile.toml"), "name = \"consumer\"\n[[require]]\nname = \"leancil\"\n" +
    "git = " + JsonSerializer.Serialize(Root.Replace('\\', '/')) + "\nrev = \"" + revision + "\"\n" +
    "[[lean_lib]]\nname = \"CallerProof\"\n[[lean_lib]]\nname = \"LocalAddOneProof\"\n");
Run(["lake", "update"], consumer);
File.Copy(At("Tests/ContractImports/Caller.lean"), Path.Combine(consumer, "CallerProof.lean"));
File.Copy(At("Tests/ContractImports/LocalAddOneProof.lean"), Path.Combine(consumer, "LocalAddOneProof.lean"));
// The declaring module lies outside the proof root: verification stages it from the extraction.
var contracts = Path.Combine(root, "Contracts");
Directory.CreateDirectory(contracts);
File.Copy(At("Tests/ContractImports/ImportFixture.lean"), Path.Combine(contracts, "LocalContracts.lean"));

const string Assumption = "AddOne returns its argument plus one.";
var assumptions = Path.Combine(contracts, "assumed.json");
void Assume(params object[] entries) => File.WriteAllText(assumptions, JsonSerializer.Serialize(new
{
    schema = 1, modules = new[] { new { name = "LocalContracts", path = "LocalContracts.lean" } },
    contracts = entries
}));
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

Assume(Entry("LocalFixture.Ops::AddOne(ulong)"));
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
var named = report.GetProperty("assumedContracts").EnumerateArray().Single();
if (verified.Code != 0 || named.GetProperty("identity").GetString() != addOne ||
    named.GetProperty("assumption").GetString() != Assumption ||
    report.GetProperty("imports").EnumerateArray().Single().GetProperty("acceptedVia").GetString() != "assumption" ||
    !verified.Output.Contains("Verified assuming unproved contracts", StringComparison.Ordinal))
    throw new InvalidOperationException("The caller did not verify assuming the contract: " + verified.Output);
var full = Execute([.. cli, "verify", caller, "--proof", Path.Combine(consumer, "CallerProof.lean"),
    "--proof-root", consumer, "--force-full-verify"]);
if (full.Code != 1 || !full.Output.Contains("cannot check an assumed contract import", StringComparison.Ordinal))
    throw new InvalidOperationException("Full verification accepted a local assumption: " + full.Output);
Console.WriteLine("PASS the caller verifies assuming the contract, its report names it, and full verification refuses");

var gates = Path.Combine(root, "gates.json");
object Gate(string name, string method, string proof, string theorem) => new
{
    name, method = "LocalFixture.Ops::" + method + "(ulong)", profiles = new[] { "scalar" }, proof, theorem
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
    if (run.Code != 0 || !rows.Select(row => row.GetProperty("status").GetString()).SequenceEqual(statuses) ||
        markers.Any(marker => !run.Output.Contains(marker, StringComparison.Ordinal)))
        throw new InvalidOperationException("Unexpected gate statuses: " + run.Output);
    return rows;
}
var callerGate = Gate("caller", "Entry", "CallerProof.lean", "ExampleProof.correctness");
var calleeGate = Gate("callee", "AddOne", "LocalAddOneProof.lean", "LocalAddOneProof.correctness");
Gates(callerGate);
RunGates(Path.Combine(root, "Alone", "results.json"), [VerifiedAssuming],
    "ASSUMING caller/scalar/production", "1 verified assuming unproved contracts");
Console.WriteLine("PASS a gate that assumes an unproved contract is verified-assuming");

Gates(callerGate, calleeGate);
var results = Path.Combine(root, "Composed", "results.json");
var composed = RunGates(results, [VerifiedComposed, "verified"],
    "COMPOSED caller/scalar/production", "1 verified by composing proved contracts");
var proves = composed[1].GetProperty("proves");
if (proves.GetProperty("identity").GetString() != addOne ||
    proves.GetProperty("contract").GetString() != "ImportFixture.addOne" ||
    composed[0].GetProperty("assumes").EnumerateArray().Single().GetProperty("identity").GetString() != addOne)
    throw new InvalidOperationException("The rows did not record the composed contract: " + composed[1]);
var plan = Path.Combine(root, "plan.json");
var planned = Execute([.. cli, "gates", gates, "--plan", "2", "--format", "json"]);
if (planned.Code != 0) throw new InvalidOperationException("The gate plan failed: " + planned.Output);
File.WriteAllText(plan, planned.Stdout);
var required = Execute([.. cli, "gates", gates, "--require-results", Path.GetDirectoryName(results)!,
    "--plan", plan]);
if (required.Code != 0 || !required.Output.Contains("COMPOSED caller/scalar/production", StringComparison.Ordinal))
    throw new InvalidOperationException("The results check did not compose the rows: " + required.Output);
Console.WriteLine("PASS a gate proving the assumed contract turns its caller verified-composed, here and in the " +
    "results check");

// The same contract proved of another method discharges nothing.
Gates(callerGate, Gate("callee", "Other", "LocalAddOneProof.lean", "LocalAddOneProof.correctness"));
RunGates(Path.Combine(root, "Mismatched", "results.json"), [VerifiedAssuming, "verified"],
    "ASSUMING caller/scalar/production");
Console.WriteLine("PASS a gate proving the contract of another method leaves the caller verified-assuming");

const string VerifiedAssuming = "verified-assuming";
const string VerifiedComposed = "verified-composed";
