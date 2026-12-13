#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ../scripts/Consumer/ConsumerVerification.cs
#:include ../scripts/Checking/LeanDiagnostics.cs

using System.Text.Json;

// A caller proved from contracts it assumes of an interface in an assembly outside the extraction.
string fixture = At("Tests/InterfaceContracts");
string directory = At("artifacts/InterfaceContracts");
if (Directory.Exists(directory)) Directory.Delete(directory, true);
Directory.CreateDirectory(directory);
Run(["dotnet", "build", Path.Combine(fixture, "App/App.csproj"), "-c", "Release"]);
string app = Path.Combine(fixture, "App/bin/InterfaceFixture.App.dll");
string source = Path.Combine(fixture, "Contracts.lean");
string proof = Path.Combine(fixture, "CodeLimit.lean");
string output = Path.Combine(directory, "extraction");
string[] cli = ["dotnet", ExtractorPath];
const string enabled = "InterfaceFixture.IReleaseSpec::get_IsEip155Enabled()=InterfaceFixture.Contracts.eip155";
const string size = "InterfaceFixture.IReleaseSpec::get_MaxCodeSize()=InterfaceFixture.Contracts.maxCodeSize";
string[] Assumed(params string[] contracts) =>
    [.. contracts.SelectMany(contract => new[] { "--assume-interface-contract", contract }),
        "--assume-interface-source", "InterfaceFixture.Contracts=" + source];
string[] Extract(string method, string destination, params string[] extra) =>
    [.. cli, "extract", app, "InterfaceFixture.Rules::" + method, destination, .. extra];

void Reject(string[] command, string diagnostic)
{
    (int Code, string Output, string Stdout, string Stderr) result = Execute(command);
    if (result.Code != 1 || !result.Output.Contains(diagnostic, StringComparison.Ordinal))
        throw new InvalidOperationException("Expected " + diagnostic + ": " + result.Output);
}

const string method = "CodeLimit(InterfaceFixture.IReleaseSpec)";
string extracted = Run(Extract(method, output, Assumed(enabled, size)));
if (!extracted.Contains("Assumed interface contract: every implementation of", StringComparison.Ordinal) ||
    !extracted.Contains("satisfies InterfaceFixture.Contracts.maxCodeSize; no implementation",
        StringComparison.Ordinal))
    throw new InvalidOperationException("Extraction did not report its assumed interface contracts: " + extracted);
JsonElement identity = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "identity.json")));
JsonElement[] slots = [.. identity.GetProperty("interfaceContracts").EnumerateArray()];
if (identity.GetProperty("schema").GetInt32() != 4 || identity.GetProperty("imports").GetArrayLength() != 0 ||
    slots.Length != 2 || slots[0].GetProperty("slot").GetInt32() != 0 || slots[1].GetProperty("slot").GetInt32() != 1 ||
    slots.Any(slot => slot.GetProperty("contractKind").GetString() != "method"))
    throw new InvalidOperationException("Unexpected interface contract slots: " + identity);
string premise = File.ReadAllText(Path.Combine(output, "ExtractedImports.lean"));
if (!premise.Contains("_root_.InterfaceFixture.Contracts.eip155 linked 1", StringComparison.Ordinal) ||
    !premise.Contains("_root_.InterfaceFixture.Contracts.maxCodeSize linked 2", StringComparison.Ordinal))
    throw new InvalidOperationException("The import premise does not name each assumed slot: " + premise);
Run([.. cli, "check", output]);
Reject([.. cli, "check", output, .. Assumed(enabled, size)], "check replays the recorded assumed interface contracts");
Console.WriteLine("PASS interface members bind assumed contract slots and replay under check");

// The assumption is pinned to the module that states it: a weakened contract no longer replays.
string edited = Path.Combine(directory, "edited");
string editedSource = Path.Combine(directory, "Contracts.lean");
File.Copy(source, editedSource);
Run(Extract(method, edited, "--assume-interface-contract", enabled, "--assume-interface-contract", size,
    "--assume-interface-source", "InterfaceFixture.Contracts=" + editedSource));
File.WriteAllText(editedSource, File.ReadAllText(source).Replace("0 ≤ size.toInt", "True", StringComparison.Ordinal));
Reject([.. cli, "check", edited], "Stale or mismatched contract interface source: InterfaceFixture.Contracts");
Console.WriteLine("PASS an edited assumed contract module is rejected on replay");

string verified = Run([.. cli, "verify", output, "--proof", proof,
    "--theorem", "InterfaceFixture.CodeLimit.correctness", "--fresh"]);
if (!verified.Contains("Conditional verification: assumes _root_.CIL.Safety.MethodContract.Holds " +
        "_root_.InterfaceFixture.Contracts.eip155 linked 1", StringComparison.Ordinal) ||
    !verified.Contains("Assumed interface contract: every implementation of", StringComparison.Ordinal))
    throw new InvalidOperationException("Verification did not disclose its assumed interface contracts: " + verified);
JsonElement report = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "verified.json")));
JsonElement[] assumed = [.. report.GetProperty("interfaceContracts").EnumerateArray()];
if (report.GetProperty("contractImports").GetArrayLength() != 2 || assumed.Length != 2 ||
    assumed.Any(contract => contract.GetProperty("acceptedVia").GetString() != "assumed-interface-contract"))
    throw new InvalidOperationException("Verification report omitted its assumed interface contracts: " + report);
Console.WriteLine("PASS caller proof certified conditionally on the assumed interface contracts");

string rejected = Path.Combine(directory, "rejected");
Reject(Extract("Unstated(InterfaceFixture.IReleaseSpec)", rejected, Assumed(enabled)),
    "No assumed interface contract names System.Int64 InterfaceFixture.IReleaseSpec::Unstated()");
Reject(Extract(method, rejected), "Unsupported type: InterfaceFixture.IReleaseSpec");
Reject(Extract(method, rejected, "--assume-interface-contract", enabled),
    "--assume-interface-contract and --assume-interface-source must be supplied together.");
Reject(Extract(method, rejected, Assumed(enabled, enabled)), "Duplicate assumed interface contract");
Reject(Extract(method, rejected, [.. Assumed(enabled, size), "--reference",
        Path.Combine(fixture, "App/bin/InterfaceFixture.Spec.dll")]),
    "Unsupported class instance type: InterfaceFixture.IReleaseSpec");
Console.WriteLine("PASS members without a contract, unpaired options and pinned interfaces are rejected");

// A value-type receiver keeps the constrained-call path: the contract neither admits nor changes it.
string constrained = "FixedLimit(InterfaceFixture.FixedSpec&)";
(int Code, string Output, string Stdout, string Stderr) plain = Execute(Extract(constrained, rejected));
(int Code, string Output, string Stdout, string Stderr) withContract =
    Execute(Extract(constrained, rejected, Assumed(enabled, size)));
if (plain.Code != withContract.Code || plain.Output.Split('\n')[0] != withContract.Output.Split('\n')[0] ||
    withContract.Output.Contains("Assumed interface contract", StringComparison.Ordinal))
    throw new InvalidOperationException("An assumed interface contract changed a constrained call: " +
        plain.Output + "\n" + withContract.Output);
Console.WriteLine("PASS a constrained value-type receiver is unaffected by an assumed interface contract");

// A gate row that relies on an assumed interface contract is never plainly verified, and no other row's proof
// discharges it, so it stays verified-assuming and names no contract it could be composed from.
string consumer = Path.Combine(directory, "Consumer");
Directory.CreateDirectory(consumer);
File.Copy(At("lean-toolchain"), Path.Combine(consumer, "lean-toolchain"));
File.WriteAllText(Path.Combine(consumer, "lakefile.toml"), "name = \"consumer\"\n[[require]]\nname = \"leancil\"\n" +
    "git = " + JsonSerializer.Serialize(Root.Replace('\\', '/')) + "\nrev = \"" +
    Run(["git", "rev-parse", "HEAD"], Root).Trim() + "\"\n[[lean_lib]]\nname = \"CodeLimit\"\n");
Run(["lake", "update"], consumer);
File.Copy(proof, Path.Combine(consumer, "CodeLimit.lean"));
string gates = Path.Combine(directory, "gates.json");
File.WriteAllText(gates, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = "Consumer", outputRoot = "GateOutputs",
    gates = new[]
    {
        new
        {
            name = "code-limit", method = "InterfaceFixture.Rules::" + method, profiles = new[] { "scalar" },
            proof = "CodeLimit.lean", theorem = "InterfaceFixture.CodeLimit.correctness",
            assembly = Path.GetRelativePath(directory, app), interfaceContracts = new[] { enabled, size },
            interfaceSources = new[] { "InterfaceFixture.Contracts=" + source }
        }
    }
}));
string gateResults = Path.Combine(directory, "results.json");
(int Code, string Output, string Stdout, string Stderr) gated = Execute([.. cli, "gates", gates, "--results", gateResults]);
JsonElement gateRow = JsonDocument.Parse(File.ReadAllText(gateResults)).RootElement.GetProperty("rows")
    .EnumerateArray().Single();
if (gated.Code != 0 || gateRow.GetProperty("status").GetString() != "verified-assuming" ||
    gateRow.TryGetProperty("assumes", out JsonElement assumes) && assumes.ValueKind != JsonValueKind.Null ||
    !gateRow.TryGetProperty("assumesInterfaces", out JsonElement interfaces) || interfaces.GetArrayLength() != 2 ||
    gateRow.TryGetProperty("proves", out JsonElement proves) && proves.ValueKind != JsonValueKind.Null ||
    !gated.Output.Contains("ASSUMING code-limit/scalar/production", StringComparison.Ordinal))
    throw new InvalidOperationException("A gate on an assumed interface contract was not verified-assuming: " +
        gated.Output);
Console.WriteLine("PASS a gate on an assumed interface contract is verified-assuming and never composed");

// Composition never discharges through an assumed interface contract. Provider rows prove the contract a consumer
// row assumes and have nothing else to discharge: the results check composes the consumer only when the provider
// assumes no interface contract.
string composition = Path.Combine(directory, "Composition");
Directory.CreateDirectory(composition);
File.Copy(proof, Path.Combine(composition, "CodeLimit.lean"), true);
string compositionGates = Path.Combine(composition, "gates.json");
object CompositionGate(string name) => new
{
    name, method = "InterfaceFixture.Rules::" + method, profiles = new[] { "scalar" }, proof = "CodeLimit.lean",
    theorem = "InterfaceFixture.CodeLimit.correctness", assembly = Path.GetRelativePath(composition, app)
};
File.WriteAllText(compositionGates, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = ".", outputRoot = "GateOutputs",
    gates = new[] { CompositionGate("provider"), CompositionGate("consumer") }
}));
(int Code, string Output, string Stdout, string Stderr) compositionPlan =
    Execute([.. cli, "gates", compositionGates, "--plan", "1", "--format", "json"]);
if (compositionPlan.Code != 0) throw new InvalidOperationException("The gate plan failed: " + compositionPlan.Output);
string compositionPlanPath = Path.Combine(composition, "plan.json");
File.WriteAllText(compositionPlanPath, compositionPlan.Stdout);
JsonElement planned = JsonDocument.Parse(compositionPlan.Stdout).RootElement;
var limitContract = new
{
    identity = "InterfaceFixture.App::InterfaceFixture.Rules::CodeLimit", implementationSha256 = "00",
    profile = "scalar", contract = "InterfaceFixture.CodeLimit.limit", kind = "method", assumptionsSha256 = "00",
    modulesDigest = "00"
};
object CompositionRow(string name, object[] assumes, object? proves, string[]? assumesInterfaces) => new
{
    id = name + "/scalar/production", output = "", proof = "CodeLimit.lean",
    theorem = "InterfaceFixture.CodeLimit.correctness", expect = "verified", status = "verified-assuming",
    stage = "proof", elapsedSeconds = 0.0, gate = name, profile = "scalar", variant = "production", assumes,
    proves, assumesInterfaces
};
string RequireComposition(string label, string[]? providerInterfaces)
{
    string results = Path.Combine(composition, label);
    Directory.CreateDirectory(results);
    File.WriteAllText(Path.Combine(results, "results.json"), JsonSerializer.Serialize(new
    {
        manifest = planned.GetProperty("manifest").GetString(),
        revision = planned.TryGetProperty("revision", out JsonElement revision) ? revision.GetString() : null,
        rows = new[]
        {
            CompositionRow("provider", [], limitContract, providerInterfaces),
            CompositionRow("consumer", [limitContract], null, null)
        }
    }));
    (int Code, string Output, string Stdout, string Stderr) required =
        Execute([.. cli, "gates", compositionGates, "--require-results", results, "--plan", compositionPlanPath]);
    if (required.Code != 0) throw new InvalidOperationException("The results check failed: " + required.Output);
    return required.Output;
}
if (!RequireComposition("Control", null).Contains("COMPOSED consumer/scalar/production", StringComparison.Ordinal))
    throw new InvalidOperationException("The control rows did not compose.");
string leaked = RequireComposition("Interface", ["InterfaceFixture.Spec::IReleaseSpec::get_MaxCodeSize()"]);
if (leaked.Contains("COMPOSED", StringComparison.Ordinal) ||
    !leaked.Contains("ASSUMING consumer/scalar/production", StringComparison.Ordinal) ||
    !leaked.Contains("ASSUMING provider/scalar/production", StringComparison.Ordinal))
    throw new InvalidOperationException("A provider assuming an interface contract discharged a consumer: " + leaked);
Console.WriteLine("PASS a provider that assumes an interface contract discharges no consumer's assumption");
