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

// `ArrayElementReferences.Element` returned as `ref readonly int`, the signature Roslyn gives
// `ref readonly int Element(int[] values, int index) => ref values[index]`. `Read` reads through it. `Write` stores
// through it, which C# rejects but the CLR runs as an ordinary by-reference write, and so does the model.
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
var written = new[] { 3, 5 };
if (!Equals(runtime.GetMethod("Write")!.Invoke(null, [written, 1, 7]), 7) || written[1] != 7)
    throw new Exception("Incorrect runtime write through a readonly return");

// The entry and its callers extract; the kernel binds the modified row and runs each, the store as a plain write.
foreach (var (name, selector, extra, result, stored) in new[]
{
    ("Element", elementSelector, "", ".reference (.address ⟨0, 4⟩)", 5),
    ("Read", readSelector, "", ".scalar (.i32 5)", 5),
    ("Write", writeSelector, ", .scalar (.i32 7)", ".scalar (.i32 7)", 7)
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
              [.array ⟨.address ⟨0, 0⟩, 2, .signed32⟩, .scalar (.i32 1){{extra}}] inputMemory with
             | .ok outcome => outcome.2 == [{{result}}] && (outcome.1.cells 0 4).bits == {{stored}}
             | .error _ => false) = true := by decide +kernel
        #print axioms readonly_return
        """);
    evidence.Add(proof, "PASS certified readonly return: " + name);
}

// Refuses the fixture's selector and returns the message.
string Refused(string fixture, string selector)
{
    var result = Execute(["dotnet", ExtractorPath, "extract", fixture, selector,
        Path.Combine(Path.GetDirectoryName(fixture)!, "Rejected")]);
    if (result.Code == 0) throw new Exception("Accepted a modified return: " + fixture);
    return result.Output;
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
