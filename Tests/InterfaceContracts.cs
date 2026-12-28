#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ../scripts/Consumer/ConsumerVerification.cs
#:include ../scripts/Checking/LeanDiagnostics.cs

using System.Text.Json;
using Mono.Cecil;

// A caller proved from contracts it assumes of an interface in an assembly outside the extraction.
string fixture = At("Tests/InterfaceContracts");
string directory = At("artifacts/InterfaceContracts");
if (Directory.Exists(directory)) Directory.Delete(directory, true);
Directory.CreateDirectory(directory);
Run(["dotnet", "build", Path.Combine(fixture, "App/App.csproj"), "-c", "Release"]);
string app = Path.Combine(fixture, "App/bin/InterfaceFixture.App.dll");
string source = Path.Combine(fixture, "Contracts.lean");
string proof = Path.Combine(fixture, "SizeLimit.lean");
string output = Path.Combine(directory, "extraction");
string[] cli = ["dotnet", ExtractorPath];
const string enabled = "InterfaceFixture.ILimits::get_IsEnabled()=InterfaceFixture.Contracts.enabled";
const string size = "InterfaceFixture.ILimits::get_MaxSize()=InterfaceFixture.Contracts.maxSize";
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

const string method = "SizeLimit(InterfaceFixture.ILimits)";
string extracted = Run(Extract(method, output, Assumed(enabled, size)));
if (!extracted.Contains("Assumed interface contract: every implementation of", StringComparison.Ordinal) ||
    !extracted.Contains("satisfies InterfaceFixture.Contracts.maxSize; no implementation",
        StringComparison.Ordinal))
    throw new InvalidOperationException("Extraction did not report its assumed interface contracts: " + extracted);
JsonElement identity = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "identity.json")));
JsonElement[] slots = [.. identity.GetProperty("assumedCalls").EnumerateArray()];
if (identity.GetProperty("schema").GetInt32() != 5 || identity.GetProperty("imports").GetArrayLength() != 0 ||
    slots.Length != 2 || slots[0].GetProperty("slot").GetInt32() != 0 || slots[1].GetProperty("slot").GetInt32() != 1 ||
    slots.Any(slot => slot.GetProperty("contractKind").GetString() != "method"))
    throw new InvalidOperationException("Unexpected interface contract slots: " + identity);
string premise = File.ReadAllText(Path.Combine(output, "ExtractedImports.lean"));
if (!premise.Contains("_root_.InterfaceFixture.Contracts.enabled linked 1", StringComparison.Ordinal) ||
    !premise.Contains("_root_.InterfaceFixture.Contracts.maxSize linked 2", StringComparison.Ordinal))
    throw new InvalidOperationException("The import premise does not name each assumed slot: " + premise);
Run([.. cli, "check", output]);
Reject([.. cli, "check", output, .. Assumed(enabled, size)], "check replays the recorded call assumptions");
Console.WriteLine("PASS interface members bind assumed contract slots and replay under check");

// The second ILimits is mentioned in metadata but is not the receiver of the call.
string ambiguous = Path.Combine(directory, "Ambiguous.dll");
using (var module = ModuleDefinition.ReadModule(app))
{
    var other = new AssemblyNameReference("InterfaceFixture.Other", new Version(0, 1, 0, 0));
    module.AssemblyReferences.Add(other);
    var alias = new TypeReference("InterfaceFixture", "ILimits", module, other);
    module.GetType("InterfaceFixture.Rules").Fields.Add(
        new FieldDefinition("Other", FieldAttributes.Private | FieldAttributes.Static, alias));
    module.Write(ambiguous);
}
string scoped = Path.Combine(directory, "scoped");
string[] SelectScope(string prefix) =>
    [.. cli, "extract", ambiguous, "InterfaceFixture.Rules::" + method, scoped,
        .. Assumed(prefix + enabled, prefix + size)];
Reject(SelectScope(""), "Ambiguous assumed call assembly");
Reject(SelectScope("[InterfaceFixture.Spec,0.9.0.0]"), "No assembly reference matches the assumed call");
Reject(SelectScope("[InterfaceFixture.Other,0.1.0.0]"), "Unsupported type: InterfaceFixture.ILimits");
var spec = System.Reflection.AssemblyName.GetAssemblyName(Path.Combine(fixture, "App/bin/InterfaceFixture.Spec.dll"));
Run(SelectScope($"[{spec.Name},{spec.Version}]"));
Run([.. cli, "check", scoped]);
Console.WriteLine("PASS only the named assembly supplies the opaque receiver and its assumed members");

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
    "--theorem", "InterfaceFixture.SizeLimit.correctness", "--fresh"]);
if (!verified.Contains("Conditional verification: assumes _root_.CIL.Safety.MethodContract.Holds " +
        "_root_.InterfaceFixture.Contracts.enabled linked 1", StringComparison.Ordinal) ||
    !verified.Contains("Assumed interface contract: every implementation of", StringComparison.Ordinal))
    throw new InvalidOperationException("Verification did not disclose its assumed interface contracts: " + verified);
JsonElement report = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "verified.json")));
JsonElement[] assumed = [.. report.GetProperty("interfaceContracts").EnumerateArray()];
if (!verified.Contains("Verified assuming unproved contracts:", StringComparison.Ordinal) ||
    report.GetProperty("assumedContracts").GetArrayLength() != 2 ||
    report.GetProperty("contractImports").GetArrayLength() != 2 || assumed.Length != 2 ||
    assumed.Any(contract => contract.GetProperty("acceptedVia").GetString() != "assumed-interface-contract"))
    throw new InvalidOperationException("Verification report omitted its assumed interface contracts: " + report);
Console.WriteLine("PASS caller proof certified conditionally on the assumed interface contracts");

string gates = Path.Combine(directory, "gates.json");
string proofs = Path.Combine(directory, "GateProofs");
Directory.CreateDirectory(proofs);
File.Copy(proof, Path.Combine(proofs, "SizeLimit.lean"));
File.Copy(At("lean-toolchain"), Path.Combine(proofs, "lean-toolchain"));
File.WriteAllText(Path.Combine(proofs, "lakefile.toml"),
    "name = \"interface-gate\"\n[[require]]\nname = \"leancil\"\ngit = " +
    JsonSerializer.Serialize(Root.Replace('\\', '/')) + "\nrev = " +
    JsonSerializer.Serialize(Run(["git", "rev-parse", "HEAD"]).Trim()) +
    "\n[[lean_lib]]\nname = \"SizeLimit\"\n");
Run(["lake", "update"], proofs);
File.WriteAllText(gates, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = "GateProofs", outputRoot = "GateOutputs",
    defaults = new
    {
        interfaceSources = new[] { "InterfaceFixture.Contracts=" + Path.GetRelativePath(directory, source) }
    },
    gates = new[] { new
    {
        name = "limits", assembly = Path.GetRelativePath(directory, app),
        method = "InterfaceFixture.Rules::" + method, profiles = new[] { "scalar" },
        proof = "SizeLimit.lean", theorem = "InterfaceFixture.SizeLimit.correctness",
        interfaceContracts = new[] { enabled, size }
    } }
}));
var plan = Execute([.. cli, "gates", gates, "--plan", "1", "--format", "json", "--changed", source]);
if (plan.Code != 0 || JsonSerializer.Deserialize<JsonElement>(plan.Stdout).GetProperty("selected")
    .EnumerateArray().Single().GetString() != "limits/scalar/production")
    throw new InvalidOperationException("Interface source did not select its gate: " + plan.Output);
string results = Path.Combine(directory, "results.json");
string gated = Run([.. cli, "gates", gates, "--results", results]);
JsonElement row = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(results))
    .GetProperty("rows").EnumerateArray().Single();
if (row.GetProperty("status").GetString() != "verified-assuming" ||
    !gated.Contains("ASSUMING limits/scalar/production", StringComparison.Ordinal))
    throw new InvalidOperationException("Gate hid its assumed interface contracts: " + gated);
Console.WriteLine("PASS interface source changes select the gate and the result remains conditional");

// The generated premise module admits only an empty footprint: a getter contract naming memory fails to build.
string footprinted = Path.Combine(directory, "footprinted");
string footprintSource = Path.Combine(directory, "Footprinted", "Contracts.lean");
Directory.CreateDirectory(Path.GetDirectoryName(footprintSource)!);
string contracts = File.ReadAllText(source);
int enabledFootprint = contracts.IndexOf("  footprint _ := []", StringComparison.Ordinal);
File.WriteAllText(footprintSource, contracts[..enabledFootprint] + "  footprint receiver := [(receiver, 1)]" +
    contracts[(enabledFootprint + "  footprint _ := []".Length)..]);
Run(Extract(method, footprinted, "--assume-interface-contract", enabled, "--assume-interface-contract", size,
    "--assume-interface-source", "InterfaceFixture.Contracts=" + footprintSource));
(int Code, string Output, string Stdout, string Stderr) footprintVerify = Execute([.. cli, "verify", footprinted,
    "--proof", proof, "--theorem", "InterfaceFixture.SizeLimit.correctness", "--fresh"]);
if (footprintVerify.Code == 0 || !footprintVerify.Output.Contains("ExtractedImports", StringComparison.Ordinal))
    throw new InvalidOperationException("An interface contract with a footprint verified: " + footprintVerify.Output);
Console.WriteLine("PASS an assumed interface contract with a footprint fails the generated premise module");

string rejected = Path.Combine(directory, "rejected");
Reject(Extract("Unstated(InterfaceFixture.ILimits)", rejected, Assumed(enabled)),
    "No assumed call names System.Int64 InterfaceFixture.ILimits::Unstated()");
Reject(Extract(method, rejected), "Unsupported type: InterfaceFixture.ILimits");
Reject(Extract(method, rejected, "--assume-interface-contract", enabled),
    "Assumed summaries require declaring sources");
Reject(Extract(method, rejected, Assumed(enabled, enabled)), "Duplicate assumed call selection");
Reject(Extract(method, rejected, [.. Assumed(enabled, size), "--reference",
        Path.Combine(fixture, "App/bin/InterfaceFixture.Spec.dll")]),
    "Unsupported class instance type: InterfaceFixture.ILimits");
Console.WriteLine("PASS members without a contract, unpaired options and pinned interfaces are rejected");

// A value-type receiver keeps the constrained-call path: the contract neither admits nor changes it.
string constrained = "FixedLimit(InterfaceFixture.FixedLimits&)";
(int Code, string Output, string Stdout, string Stderr) plain = Execute(Extract(constrained, rejected));
(int Code, string Output, string Stdout, string Stderr) withContract =
    Execute(Extract(constrained, rejected, Assumed(enabled, size)));
if (plain.Code != withContract.Code || plain.Output.Split('\n')[0] != withContract.Output.Split('\n')[0] ||
    withContract.Output.Contains("Assumed interface contract", StringComparison.Ordinal))
    throw new InvalidOperationException("An assumed interface contract changed a constrained call: " +
        plain.Output + "\n" + withContract.Output);
Console.WriteLine("PASS a constrained value-type receiver is unaffected by an assumed interface contract");

string[] effects = ["--assume-interface-effect", "InterfaceFixture.ILimits::get_IsEnabled()",
    "--assume-interface-effect", "InterfaceFixture.ILimits::get_MaxSize()"];
string effectOutput = Path.Combine(directory, "effects");
Run(Extract(method, effectOutput, effects));
Run([.. cli, "check", effectOutput]);
JsonElement effectIdentity = JsonSerializer.Deserialize<JsonElement>(
    File.ReadAllText(Path.Combine(effectOutput, "identity.json")));
JsonElement[] effectBindings = [.. effectIdentity.GetProperty("assumedCalls").EnumerateArray()];
if (effectBindings.Length != 2 || effectBindings.Any(binding =>
        !binding.GetProperty("effect").GetBoolean() || !binding.GetProperty("hasThis").GetBoolean() ||
        binding.GetProperty("slot").ValueKind != JsonValueKind.Number ||
        binding.GetProperty("contractConstant").ValueKind != JsonValueKind.Null) ||
    File.Exists(Path.Combine(effectOutput, "ExtractedImports.lean")))
    throw new InvalidOperationException("Effect-only call-shape slots must not manufacture contract premises.");

string EffectProof(string destination, bool given)
{
    string path = Path.Combine(destination, "Proof.lean");
    File.WriteAllText(path, "import Extracted\nimport CIL.Safety.ExternalExecution\n" +
        (given ? "import ExtractedImports\n" : "") +
        File.ReadAllText(Path.Combine(fixture, "EffectModel.lean")) + "\n" +
        File.ReadAllText(Path.Combine(fixture, given ? "EffectGivenProof.lean" : "EffectProof.lean")));
    return path;
}

using var effectVerification = new Program();
effectVerification.Verify(app, "InterfaceFixture.App", "InterfaceFixture.Rules::" + method,
    EffectProof(effectOutput, given: false), effectOutput,
    theorem: "InterfaceFixture.EffectModel.correctness", existingArtifacts: true);
Console.WriteLine("PASS assumed interface effects preserve normal, null and pending/resume behavior");

string manifestOutput = Path.Combine(directory, "manifest-effects");
Run(Extract(method, manifestOutput, "--external-effects", Path.Combine(fixture, "interface-effects.json")));
Run([.. cli, "check", manifestOutput]);
JsonElement manifestIdentity = JsonSerializer.Deserialize<JsonElement>(
    File.ReadAllText(Path.Combine(manifestOutput, "identity.json")));
if (manifestIdentity.GetProperty("callAssumptions").GetProperty("interfaceEffects").GetArrayLength() != 0 ||
    !manifestIdentity.GetProperty("assumedCalls").EnumerateArray()
        .Select(binding => binding.GetProperty("identity").GetString()).Order()
        .SequenceEqual(effectBindings.Select(binding => binding.GetProperty("identity").GetString()).Order()))
    throw new InvalidOperationException("Manifest and CLI selections must resolve through the same bindings.");
Console.WriteLine("PASS pinned manifest interface effects reuse the same checked binding identities");

string bothOutput = Path.Combine(directory, "summaries-and-effects");
Run(Extract(method, bothOutput, [.. Assumed(enabled, size), .. effects]));
Run([.. cli, "check", bothOutput]);
JsonElement bothIdentity = JsonSerializer.Deserialize<JsonElement>(
    File.ReadAllText(Path.Combine(bothOutput, "identity.json")));
JsonElement[] bothBindings = [.. bothIdentity.GetProperty("assumedCalls").EnumerateArray()];
if (bothBindings.Length != 2 || bothBindings.Any(binding =>
        !binding.GetProperty("effect").GetBoolean() ||
        binding.GetProperty("slot").ValueKind != JsonValueKind.Number ||
        binding.GetProperty("contractConstant").ValueKind != JsonValueKind.String))
    throw new InvalidOperationException("Summaries and effects must share each member's binding identity.");
effectVerification.Verify(app, "InterfaceFixture.App", "InterfaceFixture.Rules::" + method,
    EffectProof(bothOutput, given: true), bothOutput,
    theorem: "InterfaceFixture.EffectModel.correctness", existingArtifacts: true);
Console.WriteLine("PASS mixed summary/effect bindings retain the existing audited import premise");

string sparseOutput = Path.Combine(directory, "sparse-summary");
Run(Extract(method, sparseOutput, [.. Assumed(size), .. effects]));
string sparsePremise = File.ReadAllText(Path.Combine(sparseOutput, "ExtractedImports.lean"));
if (sparsePremise.Contains("_root_.InterfaceFixture.Contracts.enabled", StringComparison.Ordinal) ||
    !sparsePremise.Contains("_root_.InterfaceFixture.Contracts.maxSize linked 2", StringComparison.Ordinal))
    throw new InvalidOperationException("Effect-only slots must not shift or manufacture summary premises.");
effectVerification.Verify(app, "InterfaceFixture.App", "InterfaceFixture.Rules::" + method,
    EffectProof(sparseOutput, given: true), sparseOutput,
    theorem: "InterfaceFixture.EffectModel.correctness", existingArtifacts: true);
Console.WriteLine("PASS sparse summaries retain their actual typed slot in the audited premise");
