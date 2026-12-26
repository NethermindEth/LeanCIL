#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;

var fixture = At("Examples/Monitor");
var assembly = Path.Combine(fixture, "bin/Monitor.dll");
Run(["dotnet", "build", Path.Combine(fixture, "Monitor.csproj"), "-c", "Release"]);
Run(["dotnet", "build", At("Extractor"), "-c", "Release"]);
var methods = new[] { "TryEnter", "Complete", "Fail", "Close", "Wait" };
var outputs = new List<string>();
foreach (var method in methods)
{
    var output = At("artifacts/Monitor/" + method);
    Run(["dotnet", ExtractorPath, "extract", assembly, $"VeilKindExample.RundownClient::{method}()",
        output, "--external-effects", Path.Combine(fixture, "external-effects.json")]);
    Run(["dotnet", ExtractorPath, "check", output]);
    outputs.Add(output);
}
Console.WriteLine("PASS all five unchanged rundown methods extract and recheck with explicit Monitor effects");

var refused = Execute(["dotnet", ExtractorPath, "extract", assembly,
    "VeilKindExample.RundownClient::TryEnter()", At("artifacts/Monitor/DefaultRefusal")]);
if (refused.Code != 1 || !refused.Output.Contains("Unsupported type: System.Object", StringComparison.Ordinal))
    throw new InvalidOperationException("Ordinary extraction must refuse undeclared Monitor effects.");
Console.WriteLine("PASS ordinary extraction still refuses the unsupported lock handle");

var original = File.ReadAllBytes(Path.Combine(fixture, "external-effects.json"));
var changed = At("artifacts/Monitor/changed-effects.json");
using (var descriptor = JsonDocument.Parse(original))
{
    File.WriteAllText(changed, JsonSerializer.Serialize(new {
        schema = 1, opaqueTypes = new[] { "System.Object" },
        calls = descriptor.RootElement.GetProperty("calls").EnumerateArray().Select(call => new {
            assembly = call.GetProperty("assembly").GetString(),
            signature = call.GetProperty("signature").GetString()!.Replace(
                "::Enter(System.Object,System.Boolean&)", "::Enter(System.Object)", StringComparison.Ordinal)
        }).ToArray()
    }));
}
var missing = Execute(["dotnet", ExtractorPath, "extract", assembly,
    "VeilKindExample.RundownClient::TryEnter()", At("artifacts/Monitor/MissingSignature"),
    "--external-effects", changed]);
if (missing.Code != 1 || !missing.Output.Contains(
    "Rejected external call: System.Void System.Threading.Monitor::Enter(System.Object,System.Boolean&)",
    StringComparison.Ordinal))
    throw new InvalidOperationException("An external effect of another signature must not admit this call.");
Console.WriteLine("PASS another Monitor overload cannot substitute for the compiled call");

var driftDescriptor = At("artifacts/Monitor/drift-effects.json");
File.WriteAllBytes(driftDescriptor, original);
var driftOutput = At("artifacts/Monitor/DescriptorDrift");
Run(["dotnet", ExtractorPath, "extract", assembly, "VeilKindExample.RundownClient::Wait()",
    driftOutput, "--external-effects", driftDescriptor]);
File.AppendAllText(driftDescriptor, "\n");
var drift = Execute(["dotnet", ExtractorPath, "check", driftOutput]);
if (drift.Code != 1 || !drift.Output.Contains(
    "External-effects manifest changed since extraction.", StringComparison.Ordinal))
    throw new InvalidOperationException("Recheck must reject external descriptor drift.");
Console.WriteLine("PASS changing the descriptor invalidates extraction replay");

using var verification = new Program();
string Proof(string output, string control, bool lockSafety = true)
{
    var proof = Path.Combine(output, "Proof.lean");
    File.WriteAllText(proof, "import Extracted\n" +
        File.ReadAllText(Path.Combine(fixture, "MonitorModel.lean")) + "\n" +
        (lockSafety ? File.ReadAllText(Path.Combine(fixture, "LockSafety.lean")) + "\n" : "") +
        File.ReadAllText(Path.Combine(fixture, "GateMemory.lean")) + "\n" +
        File.ReadAllText(Path.Combine(fixture, control + ".lean")));
    return proof;
}
foreach (var (method, output) in methods.Zip(outputs))
{
    var proof = Proof(output, method);
    verification.Verify(assembly, "Monitor", $"VeilKindExample.RundownClient::{method}()", proof,
        output, theorem: "RundownProof.correctness", existingArtifacts: true);
}
Console.WriteLine("PASS original CIL methods compose with the explicitly assumed Monitor model");

var mutantRoot = At("artifacts/Monitor/MissingRelease");
Directory.CreateDirectory(mutantRoot);
var mutantAssembly = Path.Combine(mutantRoot, "Monitor.dll");
using (var module = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(assembly))))
{
    var admission = module.Types.Single(type => type.FullName == "VeilKindExample.RundownClient")
        .Methods.Single(method => method.Name == "TryEnter");
    var release = admission.Body.Instructions.Single(instruction =>
        instruction.OpCode == OpCodes.Call && instruction.Operand is MethodReference method &&
        method.FullName == "System.Void System.Threading.Monitor::Exit(System.Object)");
    release.OpCode = OpCodes.Pop;
    release.Operand = null;
    module.Write(mutantAssembly);
}
var mutantOutput = Path.Combine(mutantRoot, "extracted");
Run(["dotnet", ExtractorPath, "extract", mutantAssembly, "VeilKindExample.RundownClient::TryEnter()",
    mutantOutput, "--external-effects", Path.Combine(fixture, "external-effects.json")]);
Run(["dotnet", ExtractorPath, "check", mutantOutput]);
verification.Verify(mutantAssembly, "Monitor", "VeilKindExample.RundownClient::TryEnter()",
    Proof(mutantOutput, "MissingRelease", lockSafety: false), mutantOutput,
    theorem: "RundownProof.correctness", existingArtifacts: true);
Console.WriteLine("PASS removing Exit still extracts, but provably violates the original release expectation");
