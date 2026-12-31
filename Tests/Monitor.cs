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

string Mutate(string name, Action<TypeDefinition> edit, string typeName = owner)
{
    string path = Path.Combine(directory, name + ".dll");
    using var module = ModuleDefinition.ReadModule(app);
    edit(module.GetType(typeName));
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
RejectCaller(shared, exit, "Unreachable use of an imported member");
string replay = Path.Combine(directory, "replay");
File.Copy(manifest, selection, overwrite: true);
Run([.. cli, "extract", app, exit, replay, "--external-effects", selection]);
Run([.. cli, "check", replay]);
File.AppendAllText(selection, " ");
Reject([.. cli, "check", replay], "External effects manifest digest mismatch");
Console.WriteLine("PASS Monitor selection requires a reached direct call and replays the exact manifest");

void Verify(string assembly, string method, string name, string[] signatures,
    string effectsPath, string model, string theorem)
{
    string output = Path.Combine(directory, name);
    Run([.. cli, "extract", assembly, method, output, "--external-effects", effectsPath]);
    Run([.. cli, "check", output]);
    JsonElement Read(string file) =>
        JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, file)));
    var effects = Read("identity.json").GetProperty("externalEffects");
    var bindings = effects.GetProperty("bindings");
    var reached = bindings.EnumerateArray().Select(binding => binding.GetProperty("signature").GetString());
    int slot = 0;
    foreach (var binding in bindings.EnumerateArray())
    {
        var signature = binding.GetProperty("signature").GetString();
        var identity = binding.GetProperty("assembly").GetString() + "::" + signature;
        if (binding.GetProperty("slot").GetInt32() != slot++ ||
            binding.GetProperty("identity").GetString() != identity ||
            binding.GetProperty("contractConstant").ValueKind != JsonValueKind.Null)
            throw new InvalidOperationException("Unexpected effect binding: " + binding);
    }
    if (!reached.Order(StringComparer.Ordinal).SequenceEqual(signatures.Order(StringComparer.Ordinal)))
        throw new InvalidOperationException("Unexpected external slots: " + bindings);

    string proof = Path.Combine(directory, name + ".lean");
    File.WriteAllText(proof, File.ReadAllText(Path.Combine(fixture, model)) + "\n" +
        File.ReadAllText(Path.Combine(fixture, name + ".lean")));
    Run([.. cli, "verify", output, "--proof", proof, "--theorem", theorem]);
    var report = Read("verified.json");
    var audited = report.GetProperty("externalEffects");
    if (report.GetProperty("theorem").GetString() != theorem ||
        report.GetProperty("axioms").EnumerateArray().Any(axiom => !ApprovedAxioms.Contains(axiom.GetString())) ||
        audited.TryGetProperty("path", out _) || audited.GetProperty("sha256").GetString() != Sha(effectsPath) ||
        !JsonElement.DeepEquals(bindings, audited.GetProperty("bindings")))
        throw new InvalidOperationException("Unexpected proof certificate for " + name);
    Console.WriteLine("PASS " + name + " verifies against its selected calls");
}

void VerifyCaller(string assembly, string method, string name, params string[] signatures) =>
    Verify(assembly, method, name, signatures, manifest, "MonitorModel.lean", "MonitorExample.correctness");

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

const string cell = "MonitorExample.AtomicCell";
const string read = cell + "::Read()";
const string exchange = cell + "::CompareExchange(int,int)";
const string readSignature = "System.Int32 System.Threading.Volatile::Read(System.Int32&)";
const string exchangeSignature =
    "System.Int32 System.Threading.Interlocked::CompareExchange(System.Int32&,System.Int32,System.Int32)";
const string addressError = "Unsupported field address on a class instance";
string atomic = Path.Combine(fixture, "atomic-effects.json");
void RejectAtomic(string assembly, string method, string diagnostic) =>
    Reject([.. cli, "extract", assembly, method, unselected, "--external-effects", atomic], diagnostic);

Reject([.. cli, "extract", app, read, unselected], "External managed dependency");
RejectCaller(app, read, "External managed dependency");
RejectAtomic(app, divide, "Unsupported type: System.Object");
Reject([.. cli, "extract", app, cell + "::Address()", unselected], addressError);
RejectAtomic(app, cell + "::Address()", addressError);
RejectAtomic(app, cell + "::ReadThenAddress()", addressError);
RejectAtomic(app, cell + "::ReadReference(int&)", "Selected atomic call requires a live Int32 class field");
RejectManifest(readSignature.Replace("Int32&", "Int64&"), "integer parameters");
RejectManifest(exchangeSignature.Replace("::CompareExchange", "::Exchange"), "integer parameters");

string ChangeCall(string name, Action<MethodBody, Instruction> edit, string methodName = "Read") => Mutate(name, type =>
{
    var body = type.Methods.Single(method => method.Name == methodName).Body;
    edit(body, body.Instructions.Single(site => site.OpCode.Code == Code.Call));
}, cell);

void RejectField(string name, Action<FieldDefinition> edit) =>
    RejectAtomic(ChangeCall(name, (_, site) => edit((FieldDefinition)site.Previous.Operand)), read, addressError);

RejectField("AtomicStatic", field => field.IsStatic = true);
RejectField("AtomicReadonly", field => field.IsInitOnly = true);
RejectField("AtomicLiteral", field => field.IsLiteral = true);
RejectField("AtomicAccess", field => field.Attributes = FieldAttributes.FieldAccessMask);
RejectField("AtomicRva", field => field.InitialValue = [1, 0, 0, 0]);
RejectField("AtomicModifier", field =>
    field.FieldType = new RequiredModifierType(field.DeclaringType, field.FieldType));
RejectAtomic(ChangeCall("AtomicMemberRef", (_, site) =>
{
    var field = (FieldDefinition)site.Previous.Operand;
    site.Previous.Operand = new FieldReference(field.Name, field.FieldType, field.DeclaringType);
}), read, addressError);
RejectAtomic(ChangeCall("AtomicOtherClass", (body, site) =>
{
    var module = body.Method.Module;
    var other = new TypeDefinition("MonitorExample", "OtherCell", TypeAttributes.Public, module.TypeSystem.Object);
    module.Types.Add(other);
    body.Method.DeclaringType.BaseType = other;
    var field = new FieldDefinition("value", FieldAttributes.Public, module.TypeSystem.Int32);
    other.Fields.Add(field);
    site.Previous.Operand = field;
}), read, addressError);
RejectAtomic(ChangeCall("AtomicInstance", (body, site) =>
{
    body.Instructions.Insert(0, Instruction.Create(OpCodes.Ldarg_0));
    ((MethodReference)site.Operand).HasThis = true;
}), read, "External effect assembly or signature mismatch");
RejectAtomic(ChangeCall("AtomicVarArg", (_, site) =>
    ((MethodReference)site.Operand).CallingConvention = MethodCallingConvention.VarArg),
    read, "Unsupported external effect call");
RejectAtomic(ChangeCall("AtomicVirtual", (_, site) => site.OpCode = OpCodes.Callvirt),
    read, "callvirt requires an adjacent concrete constrained receiver");
RejectAtomic(ChangeCall("AtomicOwner", (_, site) =>
{
    var type = ((MethodReference)site.Operand).DeclaringType;
    type.Namespace = "System";
    type.Name = "Threading.Volatile";
}), read, "Unsupported external effect call");
RejectAtomic(ChangeCall("AtomicScopeFlags", (_, site) =>
{
    var type = ((MethodReference)site.Operand).DeclaringType;
    ((AssemblyNameReference)type.Scope).Attributes = AssemblyAttributes.DisableJITCompileOptimizer;
}), read, "Unsupported assembly identity flags in image row");
RejectAtomic(ChangeCall("AtomicOlderScope", (_, site) =>
{
    var type = ((MethodReference)site.Operand).DeclaringType;
    var threading = (AssemblyNameReference)type.Scope;
    var older = new AssemblyNameReference(threading.Name, new Version(10, 0, 0, 0))
    {
        PublicKeyToken = threading.PublicKeyToken
    };
    type.Module.AssemblyReferences.Add(older);
    type.Scope = older;
}), read, "External effect assembly or signature mismatch");
RejectAtomic(ChangeCall("AtomicEntry", (body, site) =>
    body.Instructions.Add(Instruction.Create(OpCodes.Br_S, site))), read, addressError);
RejectAtomic(ChangeCall("AtomicArgumentEntry", (body, site) =>
    body.Instructions.Add(Instruction.Create(OpCodes.Br_S, site.Previous)), "CompareExchange"), exchange, addressError);
RejectAtomic(ChangeCall("AtomicNonInteger", (_, site) => site.Previous.OpCode = OpCodes.Ldarg_0,
    "CompareExchange"), exchange, addressError);
RejectAtomic(ChangeCall("AtomicCopy", (body, site) =>
{
    var il = body.GetILProcessor();
    il.InsertBefore(site, Instruction.Create(OpCodes.Dup));
    il.InsertBefore(site, Instruction.Create(OpCodes.Pop));
}), read, addressError);
RejectAtomic(ChangeCall("AtomicOffset", (body, site) =>
{
    var il = body.GetILProcessor();
    il.InsertBefore(site, Instruction.Create(OpCodes.Ldc_I4_1));
    il.InsertBefore(site, Instruction.Create(OpCodes.Add));
}), read, addressError);
RejectAtomic(ChangeCall("AtomicLeave", (body, site) =>
{
    var il = body.GetILProcessor();
    var load = Instruction.Create(OpCodes.Ldarg_0);
    var address = Instruction.Create(OpCodes.Ldflda, (FieldReference)site.Previous.Operand);
    il.InsertBefore(site, Instruction.Create(OpCodes.Leave_S, load));
    il.InsertBefore(site, load);
    il.InsertBefore(site, address);
}), read, addressError);

void VerifyAtomic(string method, string name, string signature) =>
    Verify(app, cell + "::" + method, name, [signature], atomic, "AtomicModel.lean", "AtomicExample.correctness");

VerifyAtomic("Read()", "AtomicRead", readSignature);
VerifyAtomic("ReadFresh()", "AtomicFresh", readSignature);
VerifyAtomic("CompareExchange(int,int)", "AtomicExchange", exchangeSignature);
VerifyAtomic("IncrementIfUnchanged()", "AtomicIncrement", exchangeSignature);
