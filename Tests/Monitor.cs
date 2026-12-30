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
using Mono.Cecil.Cil;

string fixture = At("Examples/Monitor");
string directory = At("artifacts/Monitor");
if (Directory.Exists(directory)) Directory.Delete(directory, true);
Directory.CreateDirectory(directory);
Run(["dotnet", "build", Path.Combine(fixture, "Monitor.csproj"), "-c", "Release"]);
string app = Path.Combine(fixture, "bin/Monitor.dll");
string manifest = Path.Combine(fixture, "external-effects.json");
string[] cli = ["dotnet", ExtractorPath];
const string owner = "MonitorExample.MonitorCalls";
const string divide = owner + "::Divide(object,int)";
const string enter = owner + "::EnterWithFlag(object,bool&)";
const string exit = owner + "::Exit(object)";
const string acquire = "System.Void System.Threading.Monitor::Enter(System.Object,System.Boolean&)";
const string release = "System.Void System.Threading.Monitor::Exit(System.Object)";

string Mutate(string name, Action<TypeDefinition> edit)
{
    string path = Path.Combine(directory, name + ".dll");
    using var module = ModuleDefinition.ReadModule(app);
    edit(module.GetType(owner));
    module.Write(path);
    return path;
}

void Reject(string[] command, string diagnostic)
{
    var result = Execute(command);
    if (result.Code != 1 || !result.Output.Contains(diagnostic, StringComparison.Ordinal))
        throw new InvalidOperationException("Expected " + diagnostic + ": " + result.Output);
}

void RejectCaller(string assembly, string method, string diagnostic) =>
    Reject([.. cli, "extract", assembly, method, Path.Combine(directory, "rejected"),
        "--external-effects", manifest], diagnostic);

string unselected = Path.Combine(directory, "unselected");
Reject([.. cli, "extract", app, divide, unselected], "Unsupported type: System.Object");
const string unreached = "System.Object requires a selected Monitor call in this method";
RejectCaller(Mutate("Dead", type =>
{
    var body = type.Methods.Single(method => method.Name == "Exit").Body;
    body.Instructions.Insert(0, Instruction.Create(OpCodes.Ret));
}), exit, unreached);
string delegated = Mutate("Delegated", type =>
{
    var code = type.Methods.Single(method => method.Name == "Divide").Body.Instructions;
    code.Single(site => site.Operand is MethodReference { FullName: release }).Operand =
        type.Methods.Single(method => method.Name == "Exit");
});
RejectCaller(delegated, divide, "Unsupported managed Monitor argument");
RejectCaller(Mutate("Indirect", type =>
{
    var body = type.Methods.Single(method => method.Name == "EnterWithFlag").Body.Instructions;
    body.Remove(body.Single(site => site.OpCode.Code == Code.Ldarg_1));
    body.Single(site => site.OpCode.Code == Code.Call).Operand = type.Methods.Single(method => method.Name == "Exit");
}), enter, "Unsupported managed Monitor argument");
RejectCaller(Mutate("GateAddress", type =>
{
    var method = type.Methods.Single(method => method.Name == "Exit");
    method.Body.Instructions.Insert(0, Instruction.Create(OpCodes.Ldarga_S, method.Parameters[0]));
    method.Body.Instructions.Insert(1, Instruction.Create(OpCodes.Pop));
}), exit, "Unsupported address of a class instance argument");
RejectCaller(Mutate("LocalAddress", type =>
{
    var body = type.Methods.Single(method => method.Name == "Divide").Body;
    body.Instructions.Insert(0, Instruction.Create(OpCodes.Ldloca_S, body.Variables[0]));
    body.Instructions.Insert(1, Instruction.Create(OpCodes.Pop));
}), divide, "Unsupported address of a class instance local");
RejectCaller(Mutate("WrongScope", type =>
{
    var reference = type.Module.AssemblyReferences.Single(assembly => assembly.Name == "System.Threading");
    reference.Version = new Version(10, 0, 0, 0);
}), divide, "External effect assembly or signature mismatch");
RejectCaller(Mutate("WrongOwner", type =>
{
    var target = type.Methods.Single(method => method.Name == "Exit").Body.Instructions
        .Select(site => site.Operand).OfType<MethodReference>().Single().DeclaringType;
    target.Namespace = "System";
    target.Name = "Threading.Monitor";
}), exit, "Unsupported external effect call");

string selection = Path.Combine(directory, "selection.json");
void RejectManifest(string signature, string diagnostic, params string[] opaqueTypes)
{
    var assembly = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(manifest))
        .GetProperty("calls")[0].GetProperty("assembly").GetString();
    var calls = new[] { new { assembly, signature } };
    var selected = new { schema = 1, opaqueTypes, calls };
    File.WriteAllText(selection, JsonSerializer.Serialize(selected));
    Reject([.. cli, "extract", app, divide, unselected, "--external-effects", selection], diagnostic);
}
RejectManifest(acquire, "External managed dependency");
RejectManifest(acquire, "empty opaqueTypes list", "System.Object");
RejectManifest(acquire.Replace("Boolean&", "Boolean"), "integer parameters");
RejectManifest(acquire.Replace("Boolean&", "Byte&"), "integer parameters");
RejectManifest(release.Replace("::Exit", "::Wait"), "integer parameters");

// Only the reached Exit receives a link. Lean requires one at each use of the same identity.
string shared = Mutate("Shared", type =>
{
    var body = type.Methods.Single(method => method.Name == "Exit").Body.Instructions;
    var target = (MethodReference)body.Single(site => site.OpCode.Code == Code.Call).Operand;
    body.Add(Instruction.Create(OpCodes.Ldarg_0));
    body.Add(Instruction.Create(OpCodes.Call, target));
    body.Add(Instruction.Create(OpCodes.Ret));
});
RejectCaller(shared, exit, "Unreachable use of a selected Monitor member");
string replay = Path.Combine(directory, "replay");
File.Copy(manifest, selection, overwrite: true);
Run([.. cli, "extract", app, exit, replay, "--external-effects", selection]);
Run([.. cli, "check", replay]);
File.AppendAllText(selection, " ");
Reject([.. cli, "check", replay], "External effects manifest digest mismatch");
Console.WriteLine("PASS Monitor selection requires a reached direct call and replays the exact manifest");

void VerifyCaller(string assembly, string method, string name, params string[] signatures)
{
    const string theorem = "MonitorExample.correctness";
    string output = Path.Combine(directory, name);
    Run([.. cli, "extract", assembly, method, output, "--external-effects", manifest]);
    Run([.. cli, "check", output]);
    JsonElement Read(string file) =>
        JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, file)));
    var effects = Read("identity.json").GetProperty("externalEffects");
    var bindings = effects.GetProperty("bindings");
    var reached = bindings.EnumerateArray().Select(binding => binding.GetProperty("signature").GetString());
    bool hasContract = bindings.EnumerateArray().Any(binding =>
        binding.GetProperty("contractConstant").ValueKind != JsonValueKind.Null);
    if (hasContract || !reached.Order(StringComparer.Ordinal).SequenceEqual(signatures.Order(StringComparer.Ordinal)))
        throw new InvalidOperationException("Unexpected Monitor slots: " + bindings);

    string proof = Path.Combine(directory, name + ".lean");
    File.WriteAllText(proof, File.ReadAllText(Path.Combine(fixture, "MonitorModel.lean")) + "\n" +
        File.ReadAllText(Path.Combine(fixture, name + ".lean")));
    Run([.. cli, "verify", output, "--proof", proof, "--theorem", theorem]);
    var report = Read("verified.json");
    var audited = report.GetProperty("externalEffects");
    if (report.GetProperty("theorem").GetString() != theorem ||
        report.GetProperty("axioms").EnumerateArray().Any(axiom => !ApprovedAxioms.Contains(axiom.GetString())) ||
        audited.TryGetProperty("path", out _) || audited.GetProperty("sha256").GetString() != Sha(manifest) ||
        !JsonElement.DeepEquals(bindings, audited.GetProperty("bindings")))
        throw new InvalidOperationException("Unexpected Monitor proof certificate for " + name);
    Console.WriteLine("PASS " + name + " verifies against the selected Monitor calls");
}

VerifyCaller(app, divide, "LockSafety", acquire, release);
VerifyCaller(app, exit, "InvalidExit", release);
VerifyCaller(app, enter, "EnterWithFlag", acquire);
// Preserve the finally and its stack effect while dropping the release.
string missing = Mutate("MissingRelease", type =>
{
    var body = type.Methods.Single(method => method.Name == "Divide").Body;
    var call = body.Instructions.Single(site => site.OpCode.Code == Code.Call &&
        site.Operand is MethodReference { FullName: release });
    call.OpCode = OpCodes.Pop;
    call.Operand = null;
});
VerifyCaller(missing, divide, "MissingRelease", acquire);
