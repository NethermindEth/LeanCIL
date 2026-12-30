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
const string effectOption = "--assume-interface-effect";
const string enabledMember = "InterfaceFixture.ILimits::get_IsEnabled()";
const string sizeMember = "InterfaceFixture.ILimits::get_MaxSize()";
const string enabled = enabledMember + "=InterfaceFixture.Contracts.enabled";
const string size = sizeMember + "=InterfaceFixture.Contracts.maxSize";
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

JsonElement ReadJson(string path, string file) =>
    JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(path, file)));

const string method = "SizeLimit(InterfaceFixture.ILimits)";
string extracted = Run(Extract(method, output, Assumed(enabled, size)));
if (!extracted.Contains("Assumed interface contract: every implementation of", StringComparison.Ordinal) ||
    !extracted.Contains("satisfies InterfaceFixture.Contracts.maxSize; no implementation",
        StringComparison.Ordinal))
    throw new InvalidOperationException("Extraction did not report its assumed interface contracts: " + extracted);
JsonElement identity = ReadJson(output, "identity.json");
JsonElement[] slots = [.. identity.GetProperty("interfaceContracts").EnumerateArray()];
if (identity.GetProperty("schema").GetInt32() != 4 || identity.GetProperty("imports").GetArrayLength() != 0 ||
    slots.Length != 2 || slots[0].GetProperty("slot").GetInt32() != 0 ||
    slots[1].GetProperty("slot").GetInt32() != 1 ||
    slots.Any(slot => slot.GetProperty("contractKind").GetString() != "method"))
    throw new InvalidOperationException("Unexpected interface contract slots: " + identity);
string premise = File.ReadAllText(Path.Combine(output, "ExtractedImports.lean"));
if (!premise.Contains("_root_.InterfaceFixture.Contracts.enabled linked 1", StringComparison.Ordinal) ||
    !premise.Contains("_root_.InterfaceFixture.Contracts.maxSize linked 2", StringComparison.Ordinal))
    throw new InvalidOperationException("The import premise does not name each assumed slot: " + premise);
Run([.. cli, "check", output]);
Reject([.. cli, "check", output, .. Assumed(enabled, size)], "check replays the recorded assumed interface contracts");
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
Reject(SelectScope(""), "Ambiguous assumed interface assembly");
Reject(SelectScope("[InterfaceFixture.Spec,0.9.0.0]"), "No assembly reference matches the assumed interface");
Reject(SelectScope("[InterfaceFixture.Other,0.1.0.0]"), "Unsupported type: InterfaceFixture.ILimits");
var spec = System.Reflection.AssemblyName.GetAssemblyName(Path.Combine(fixture, "App/bin/InterfaceFixture.Spec.dll"));
Run(SelectScope($"[{spec.Name},{spec.Version}]"));
Run([.. cli, "check", scoped]);
Console.WriteLine("PASS only the named assembly supplies the opaque receiver and its assumed members");

const string adjusted = "AdjustedLimit(InterfaceFixture.ILimits)";
const string scale = "InterfaceFixture.ILimits::Scale(System.Int32,System.Int64)";

void CheckUnreachableInterfaceCalls()
{
    string destination = Path.Combine(directory, "unreachable");
    string[] Append(string name, Action<ModuleDefinition, ILProcessor, MethodReference> emit)
    {
        using var module = ModuleDefinition.ReadModule(app);
        var methods = module.GetType("InterfaceFixture.Rules").Methods;
        var body = methods.Single(member => member.Name == "AdjustedLimit").Body;
        var getter = methods.Single(member => member.Name == "SizeLimit").Body.Instructions
            .Select(site => site.Operand).OfType<MethodReference>().Single(member => member.Name == "get_MaxSize");
        var il = body.GetILProcessor();
        emit(module, il, getter);
        il.Emit(OpCodes.Ret);
        var changed = Path.Combine(directory, name + ".dll");
        module.Write(changed);
        return [.. cli, "extract", changed, "InterfaceFixture.Rules::" + adjusted, destination, effectOption,
            $"[{spec.Name},{spec.Version}]" + scale];
    }

    static void Call(ILProcessor il, MethodReference member)
    {
        il.Emit(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Callvirt, member);
    }

    Run(Append("DeadGetter", (_, il, getter) => Call(il, getter)));
    Run([.. cli, "check", destination]);
    var effects = ReadJson(destination, "identity.json").GetProperty("externalEffects");
    var only = effects.GetProperty("bindings").EnumerateArray().Single();
    if (only.GetProperty("signature").GetString() != "System.Int32 " + scale)
        throw new InvalidOperationException("A dead getter changed the linked interface effect.");
    var checkedBody = Path.Combine(destination, "CheckedBody.lean");
    File.WriteAllText(checkedBody, File.ReadAllText(Path.Combine(destination, "Extracted.lean")) + """

        #guard Extracted.method0Links.length == 1
        #guard Extracted.method0.code.reverse[1]? == some (.unadmitted 0x6f)
        """);
    Run(["lake", "env", "lean", checkedBody], cwd: FixturePackage(), streamOutput: true,
        progress: "Checking an unlinked getter on an opaque interface");

    string[] ExternalMember(string name, Func<TypeReference, TypeReference> signature, bool result = false) =>
        Append(name, (module, il, getter) =>
        {
            var other = new AssemblyNameReference("InterfaceFixture.Other", new Version(1, 0, 0, 0));
            module.AssemblyReferences.Add(other);
            var owner = new TypeReference("InterfaceFixture", "Library", module, other);
            var type = signature(getter.DeclaringType);
            var member = new MethodReference("Member", result ? type : module.TypeSystem.Void, owner);
            if (!result) member.Parameters.Add(new ParameterDefinition(type));
            il.Emit(OpCodes.Ldftn, member);
            il.Emit(OpCodes.Pop);
            il.Emit(OpCodes.Ldc_I4_0);
        });

    Run(ExternalMember("OpaqueParameter", type => type));
    Run([.. cli, "check", destination]);
    Run(["lake", "env", "lean", Path.Combine(destination, "Extracted.lean")], cwd: FixturePackage(),
        streamOutput: true, progress: "Checking an unlinked static member with an opaque parameter");
    const string unresolved = "Unresolved type in unreachable external signature";
    Reject(ExternalMember("OpaqueResult", type => type, result: true), unresolved);
    Reject(ExternalMember("OpaqueArray", type => new ArrayType(type)), unresolved);
    Reject(ExternalMember("OpaqueByRef", type => new ByReferenceType(type)), unresolved);

    Reject(Extract(method, destination, effectOption, enabledMember),
        "No assumed interface contract names System.Int32 " + sizeMember);
    Reject(Append("WrongType", (module, il, getter) =>
    {
        var owner = new TypeReference("InterfaceFixture", "IOther", module, getter.DeclaringType.Scope);
        Call(il, new MethodReference(getter.Name, getter.ReturnType, owner) { HasThis = true });
    }), "Unreachable callvirt has no receiver definition");
    Reject(Append("WrongAssembly", (module, il, getter) =>
    {
        var other = new AssemblyNameReference("InterfaceFixture.Other", new Version(1, 0, 0, 0));
        module.AssemblyReferences.Add(other);
        var owner = new TypeReference("InterfaceFixture", "ILimits", module, other);
        Call(il, new MethodReference(getter.Name, getter.ReturnType, owner) { HasThis = true });
    }), "Unreachable callvirt has no receiver definition");
    Reject(Append("WrongDispatch", (_, il, getter) =>
    {
        il.Emit(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Call, getter);
    }), "Unsupported unreachable interface call");
    Reject(Append("WrongSignature", (_, il, getter) =>
    {
        Call(il, new MethodReference("Self", getter.DeclaringType, getter.DeclaringType) { HasThis = true });
    }), "Unsupported unreachable interface call");
    Reject(Append("OtherGeneric", (module, il, getter) =>
    {
        var owner = new TypeReference("InterfaceFixture", "Library", module, getter.DeclaringType.Scope);
        var open = new MethodReference("Identity", module.TypeSystem.Void, owner);
        var parameter = new GenericParameter("T", open);
        open.GenericParameters.Add(parameter);
        open.ReturnType = parameter;
        open.Parameters.Add(new ParameterDefinition(parameter));
        var closed = new GenericInstanceMethod(open);
        closed.GenericArguments.Add(getter.ReturnType);
        il.Emit(OpCodes.Ldc_I4_0);
        il.Emit(OpCodes.Call, closed);
    }), "Unreachable call has no definition in an assumed interface assembly");
    Console.WriteLine("PASS a dead interface member keeps its checked owner and adds no call link");
}

void CheckInterfaceEffects()
{
    string selected = Path.Combine(directory, "selected");
    string fromFile = Path.Combine(directory, "manifest");
    string manifest = Path.Combine(directory, "effects.json");
    void Select(string result)
    {
        var call = new { kind = "interface", assembly = spec.FullName, signature = result + " " + scale };
        var selection = new { schema = 1, opaqueTypes = Array.Empty<string>(), calls = new[] { call } };
        File.WriteAllText(manifest, JsonSerializer.Serialize(selection));
    }

    Reject(Extract(adjusted, selected, effectOption, scale, effectOption, scale), "Duplicate interface effect");
    Reject([.. cli, "extract", ambiguous, "InterfaceFixture.Rules::" + adjusted, selected, effectOption, scale],
        "Ambiguous assumed interface assembly");
    Select("System.Int64");
    Reject(Extract(adjusted, fromFile, "--external-effects", manifest),
        "External effect assembly or signature mismatch");
    Select("System.Int32");
    Reject(Extract("IgnoredLimit(InterfaceFixture.ILimits)", fromFile, "--external-effects", manifest),
        "Unreached interface effect");
    Reject(Extract(adjusted, fromFile, "--external-effects", manifest, effectOption, scale),
        "Duplicate interface effect");

    Run(Extract(adjusted, selected, effectOption, scale));
    Run([.. cli, "check", selected]);
    Reject([.. cli, "check", selected, effectOption, scale], "check replays the recorded interface effects");
    Run(Extract(adjusted, fromFile, "--external-effects", manifest));
    Run([.. cli, "check", fromFile]);
    var direct = ReadJson(selected, "identity.json");
    var pinned = ReadJson(fromFile, "identity.json");
    var effects = direct.GetProperty("externalEffects");
    var bindings = effects.GetProperty("bindings");
    var binding = bindings.EnumerateArray().Single();
    bool sameCall = JsonElement.DeepEquals(bindings, pinned.GetProperty("externalEffects").GetProperty("bindings")) &&
        direct.GetProperty("generatedSha256").GetString() == pinned.GetProperty("generatedSha256").GetString();
    bool exactSlot = effects.GetProperty("interfaceEffects").EnumerateArray().Single().GetString() == scale &&
        binding.GetProperty("slot").GetInt32() == 0 && binding.GetProperty("kind").GetString() == "interface" &&
        binding.GetProperty("signature").GetString() == "System.Int32 " + scale &&
        binding.GetProperty("assembly").GetString() == spec.FullName;
    bool hasContract = binding.GetProperty("contractConstant").ValueKind != JsonValueKind.Null ||
        direct.GetProperty("interfaceContracts").GetArrayLength() != 0 ||
        File.Exists(Path.Combine(selected, "ExtractedImports.lean"));
    if (!sameCall || !exactSlot || hasContract)
        throw new InvalidOperationException("Both effect selectors must emit the same single slot without a premise.");

    Run([.. cli, "verify", selected, "--proof", Path.Combine(fixture, "EffectCaller.lean"),
        "--theorem", "InterfaceFixture.Effects.correctness"]);
    var reported = ReadJson(selected, "verified.json").GetProperty("externalEffects").GetProperty("bindings");
    if (!JsonElement.DeepEquals(bindings, reported))
        throw new InvalidOperationException("Verification omitted the selected interface effect.");
    Console.WriteLine("PASS both effect selectors bind the same checked and resumable interface call");
}

void CheckContractEffects()
{
    string unused = Path.Combine(directory, "unused");
    Run(Extract(method, unused, [.. Assumed(enabled, size), effectOption,
        "InterfaceFixture.ILimits::get_MaxSize(System.Int32)"]));
    Run([.. cli, "check", unused]);
    var selection = ReadJson(unused, "identity.json").GetProperty("externalEffects");
    string ordinary = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
    if (selection.GetProperty("bindings").GetArrayLength() != 0 ||
        File.ReadAllText(Path.Combine(unused, "Extracted.lean")) != ordinary)
        throw new InvalidOperationException("An unused interface overload changed a contracted call.");

    string mixed = Path.Combine(directory, "mixed");
    Run(Extract(method, mixed, [.. Assumed(size), effectOption, enabledMember, effectOption, sizeMember]));
    Run([.. cli, "check", mixed]);
    var captured = ReadJson(mixed, "identity.json");
    var summary = captured.GetProperty("interfaceContracts").EnumerateArray().Single();
    var bindings = captured.GetProperty("externalEffects").GetProperty("bindings");
    bool pairedSecond = bindings.GetArrayLength() == 2 &&
        bindings[0].GetProperty("contractConstant").ValueKind == JsonValueKind.Null &&
        bindings[1].GetProperty("contractConstant").GetString() == "InterfaceFixture.Contracts.maxSize" &&
        bindings[1].GetProperty("slot").GetInt32() == 1 && summary.GetProperty("slot").GetInt32() == 1;
    string obligation = File.ReadAllText(Path.Combine(mixed, "ExtractedImports.lean"));
    if (!pairedSecond || !obligation.Contains("InterfaceFixture.Contracts.maxSize linked 2", StringComparison.Ordinal))
        throw new InvalidOperationException("An effect-only call shifted the following summary to the wrong slot.");

    string paired = Path.Combine(directory, "paired");
    Run(Extract(method, paired, [.. Assumed(enabled, size), effectOption, enabledMember]));
    if (File.ReadAllText(Path.Combine(paired, "ExtractedImports.lean")) != premise)
        throw new InvalidOperationException("Selecting an effect changed the contract obligations.");
    Run([.. cli, "verify", paired, "--proof", proof, "--theorem", "InterfaceFixture.SizeLimit.correctness"]);
    var pairedReport = ReadJson(paired, "verified.json");
    var effect = pairedReport.GetProperty("externalEffects").GetProperty("bindings").EnumerateArray().Single();
    if (pairedReport.GetProperty("interfaceContracts").GetArrayLength() != 2 ||
        pairedReport.GetProperty("assumedContracts").GetArrayLength() != 2 ||
        effect.GetProperty("contractConstant").GetString() != "InterfaceFixture.Contracts.enabled")
        throw new InvalidOperationException("The effect must leave the caller's verification conditional.");
    Console.WriteLine("PASS interface effects share the assumed contract slots and retain their proof obligations");
}

CheckUnreachableInterfaceCalls();
CheckInterfaceEffects();
CheckContractEffects();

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
JsonElement report = ReadJson(output, "verified.json");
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
    "--assume-interface-source", "InterfaceFixture.Contracts=" + footprintSource, effectOption, enabledMember));
(int Code, string Output, string Stdout, string Stderr) footprintVerify = Execute([.. cli, "verify", footprinted,
    "--proof", proof, "--theorem", "InterfaceFixture.SizeLimit.correctness", "--fresh"]);
if (footprintVerify.Code == 0 || !footprintVerify.Output.Contains("ExtractedImports", StringComparison.Ordinal))
    throw new InvalidOperationException("An interface contract with a footprint verified: " + footprintVerify.Output);
Console.WriteLine("PASS an assumed interface contract with a footprint fails the generated premise module");

string rejected = Path.Combine(directory, "rejected");
Reject(Extract("Unstated(InterfaceFixture.ILimits)", rejected, Assumed(enabled)),
    "No assumed interface contract names System.Int64 InterfaceFixture.ILimits::Unstated()");
Reject(Extract(method, rejected), "Unsupported type: InterfaceFixture.ILimits");
Reject(Extract(method, rejected, "--assume-interface-contract", enabled),
    "--assume-interface-contract and --assume-interface-source must be supplied together.");
Reject(Extract(method, rejected, Assumed(enabled, enabled)), "Duplicate assumed interface contract");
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
