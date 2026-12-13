#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include PreparedLeanFixtures.cs
#:include GeneratedEvidence.cs

using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;

// `ArrayElementReferences.Element` returned as `ref readonly int`, the signature Roslyn gives
// `ref readonly int Element(int[] values, int index) => ref values[index]`. `Read` reads through it and `Write` stores
// through it, which C# rejects and the extractor refuses.
var root = At("artifacts/ReadOnlyReturns");
Directory.CreateDirectory(root);
var evidence = new GeneratedEvidence(root);
var source = At("Examples/Assembly/bin/Examples.dll");
const string owner = "Examples.ArrayElementReferences";
const string elementSelector = "ArrayElementReferences::Element(System.Int32[],System.Int32)";
const string readSelector = "ArrayElementReferences::Read(System.Int32[],System.Int32)";
const string writeSelector = "ArrayElementReferences::Write(System.Int32[],System.Int32,System.Int32)";
const string inAttribute = "System.Runtime.InteropServices.InAttribute";
const string returnRejection = "System.Runtime's modreq(InAttribute) directly on a closed by-reference return";
const string writeRejection = "Unsupported write through a `ref readonly` return";

static MethodDefinition Method(ModuleDefinition module, string name) =>
    module.GetType(owner).Methods.Single(method => method.Name == name);
static TypeReference Marker(ModuleDefinition module, string space, string name, IMetadataScope? scope = null) =>
    new(space, name, module, scope ?? module.TypeSystem.CoreLibrary);

// Writes the fixture with Element's return replaced and, when given, a further change.
string Fixture(string name, Func<ModuleDefinition, TypeReference, TypeReference> returned,
    Action<ModuleDefinition>? change = null)
{
    var directory = Path.Combine(root, name);
    Directory.CreateDirectory(directory);
    var path = Path.Combine(directory, "Examples.dll");
    using var module = ModuleDefinition.ReadModule(source);
    var element = Method(module, "Element");
    element.ReturnType = returned(module, element.ReturnType);
    change?.Invoke(module);
    module.Write(path);
    return path;
}

var readOnly = Fixture("readonly", (module, reference) =>
    new RequiredModifierType(Marker(module, "System.Runtime.InteropServices", "InAttribute"), reference));
RequireLeanFixtures("CIL.Extraction.Translation");
var runtime = Assembly.LoadFile(readOnly).GetType(owner)!;
if (!Equals(runtime.GetMethod("Read")!.Invoke(null, [new[] { 3, 5 }, 1]), 5))
    throw new Exception("Incorrect runtime read through a readonly return");

// The entry and its reading caller extract; the kernel binds the modified row and runs both.
foreach (var (name, selector, result) in new[]
{
    ("Element", elementSelector, ".reference (.address ⟨0, 4⟩)"),
    ("Read", readSelector, ".scalar (.i32 5)")
})
{
    var output = Path.Combine(root, name);
    Run(["dotnet", ExtractorPath, "extract", readOnly, selector, output]);
    var extracted = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
    // The identity keeps the modifier; the run-time return is the plain reference.
    if (!extracted.Contains("modreq(" + inAttribute + ") " + owner + "::Element(", StringComparison.Ordinal) ||
        !extracted.Contains("returnType := .byref (.primitive .int32)", StringComparison.Ordinal))
        throw new Exception("The readonly return is not named with its modifier and run as a reference: " + name);
    var proof = Path.Combine(root, name + ".lean");
    File.WriteAllText(proof, extracted + $$"""

        private def inputMemory : CIL.Safety.Memory := {
          allocations := fun identity => if identity == 0 then
            some ⟨.managedHeap, ⟨8, 4, []⟩, true, [8]⟩ else none
          cells := fun _ offset => ⟨if offset == 0 then 3 else if offset == 4 then 5 else 0, true⟩
          views := [⟨0, 0, 8, true, true⟩]
          nextIdentity := 1 }
        theorem readonly_return :
            (match CIL.Safety.invoke Extracted.program 128 0
              [.array ⟨.address ⟨0, 0⟩, 2, .signed32⟩, .scalar (.i32 1)] inputMemory with
             | .ok outcome => outcome.2 == [{{result}}] && (outcome.1.cells 0 4).bits == 5
             | .error _ => false) = true := by decide +kernel
        #print axioms readonly_return
        """);
    evidence.Add(proof, "PASS certified readonly return: " + name);
}

// A caller may not write through the returned reference, nor pass it where the callee may.
string Refused(string fixture, string selector)
{
    var result = Execute(["dotnet", ExtractorPath, "extract", fixture, selector,
        Path.Combine(Path.GetDirectoryName(fixture)!, "Rejected")]);
    if (result.Code == 0) throw new Exception("Accepted a write through a readonly return: " + fixture);
    return result.Output;
}
var store = Refused(readOnly, writeSelector);
if (!store.Contains(writeRejection, StringComparison.Ordinal) || !store.Contains("stind.i4", StringComparison.Ordinal))
    throw new Exception("Incorrect readonly store rejection:\n" + store);
Console.WriteLine("PASS readonly return rejection: store");

// `Read` hands the reference to a helper: a plain `ref` parameter is refused, an `in` one is admitted.
MethodDefinition Helper(ModuleDefinition module, bool readOnlyParameter)
{
    var helper = new MethodDefinition("ReadReference",
        Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int32);
    var parameter = new ParameterDefinition(new ByReferenceType(module.TypeSystem.Int32));
    if (readOnlyParameter)
    {
        parameter.Attributes = Mono.Cecil.ParameterAttributes.In;
        var attribute = Marker(module, "System.Runtime.CompilerServices", "IsReadOnlyAttribute");
        parameter.CustomAttributes.Add(new CustomAttribute(
            new MethodReference(".ctor", module.TypeSystem.Void, attribute) { HasThis = true }));
    }
    helper.Parameters.Add(parameter);
    var il = helper.Body.GetILProcessor();
    il.Emit(OpCodes.Ldarg_0);
    il.Emit(OpCodes.Ldind_I4);
    il.Emit(OpCodes.Ret);
    module.GetType(owner).Methods.Add(helper);
    var read = Method(module, "Read");
    read.Body.Instructions.Clear();
    read.Body.Variables.Clear();
    var body = read.Body.GetILProcessor();
    body.Emit(OpCodes.Ldarg_0);
    body.Emit(OpCodes.Ldarg_1);
    body.Emit(OpCodes.Call, Method(module, "Element"));
    body.Emit(OpCodes.Call, helper);
    body.Emit(OpCodes.Ret);
    return helper;
}
foreach (var readOnlyParameter in new[] { false, true })
{
    var name = readOnlyParameter ? "in-parameter" : "ref-parameter";
    var fixture = Fixture(name, (module, reference) =>
        new RequiredModifierType(Marker(module, "System.Runtime.InteropServices", "InAttribute"), reference),
        module => Helper(module, readOnlyParameter));
    if (readOnlyParameter)
    {
        Run(["dotnet", ExtractorPath, "extract", fixture, readSelector, Path.Combine(root, name, "Extracted")]);
        Console.WriteLine("PASS readonly return passed as an `in` argument");
        continue;
    }
    var passed = Refused(fixture, readSelector);
    if (!passed.Contains(writeRejection, StringComparison.Ordinal) ||
        !passed.Contains("passed to a writable parameter", StringComparison.Ordinal))
        throw new Exception("Incorrect readonly argument rejection:\n" + passed);
    Console.WriteLine("PASS readonly return rejection: writable argument");
}

// Only System.Runtime's modreq(InAttribute) directly on a by-reference return is admitted, both as an entry and
// behind the call that reaches it.
foreach (var mutation in new[] { "modopt", "other-modreq", "by-value", "nested", "foreign-scope", "flattened-name" })
{
    string modified = "";
    var fixture = Fixture("reject-" + mutation, (module, reference) =>
    {
        var marker = Marker(module, "System.Runtime.InteropServices", "InAttribute");
        var element = ((ByReferenceType)reference).ElementType;
        TypeReference result = mutation switch
        {
            "modopt" => new OptionalModifierType(marker, reference),
            "other-modreq" => new RequiredModifierType(
                Marker(module, "System.Runtime.CompilerServices", "IsVolatile"), reference),
            "by-value" => new RequiredModifierType(marker, element),
            "nested" => new ByReferenceType(new RequiredModifierType(marker, element)),
            "flattened-name" => new RequiredModifierType(Marker(module, "", inAttribute), reference),
            _ => new RequiredModifierType(Marker(module, "System.Runtime.InteropServices", "InAttribute",
                new AssemblyNameReference("Forged", new Version(11, 0, 0, 0))), reference)
        };
        modified = result.FullName;
        return result;
    });
    var entry = Refused(fixture, elementSelector);
    if (!entry.Contains(returnRejection, StringComparison.Ordinal) ||
        !entry.Contains(modified, StringComparison.Ordinal))
        throw new Exception($"Incorrect readonly return modifier rejection: {mutation}\n{entry}");
    var caller = Refused(fixture, readSelector);
    if (!caller.Contains(modified, StringComparison.Ordinal))
        throw new Exception($"Incorrect readonly return modifier caller rejection: {mutation}\n{caller}");
    Console.WriteLine("PASS readonly return modifier rejection: " + mutation);
}

evidence.Check(replay: false);
