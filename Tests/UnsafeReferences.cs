#!/usr/bin/env dotnet
#:property PublishAot=false
#:property AllowUnsafeBlocks=true
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ../scripts/Checking/BatchVerification.cs
#:include GeneratedEvidence.cs
#:include RejectedEvidence.cs

using Mono.Cecil;
using System.Reflection;
using System.Runtime.CompilerServices;

using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var queue = new GeneratedQueue(verification, assembly);
var root = At("artifacts/UnsafeReferences");
const string memory = """
def memory : CIL.Safety.Memory := { Tests.caller with
  allocations := fun id => if id = 0 then some ⟨.callerStack, ⟨32, 1, []⟩, true, [32]⟩ else none
  cells := fun _ _ => ⟨37, false⟩
  views := [⟨0, 0, 32, true, true⟩] }
""";
void Prove(string name, string selector, string claim)
{
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Proof.lean");
    File.WriteAllText(proof, "import Extracted\nimport Tests.Support\nnamespace ExampleProof\n" + memory +
        "\ntheorem correctness : " + claim + " := by rfl\n#print axioms correctness\nend ExampleProof\n");
    if (name is "Word" or "Half" or "Vector" or "Mutable" or "Pointer")
        File.AppendAllText(proof, """

            /-- The compiled reinterpretation keeps its call and resolves to reference formation. -/
            theorem ExampleProof.cast_call :
                (Extracted.method0.code[1]?).bind (fun
                  | .call method _ => CIL.Extraction.runtimeModel Extracted.environment .call method
                  | _ => none) = some (.memory .asRef) := by decide +kernel
            #print axioms ExampleProof.cast_call

            """);
    queue.Add(new(selector, proof, output),
        () => Console.WriteLine("PASS checked byref reinterpretation: " + name));
}
foreach (var name in new[] { "Word", "Half", "Vector", "Mutable" })
    Prove(name, $"UnsafeReferences::{name}(Examples.FourLimbs&)",
        "CIL.Safety.invoke Extracted.program 4 0 [Tests.reference] memory = .ok (memory.enterActivation, [Tests.reference])");
Prove("Null", "UnsafeReferences::Word(Examples.FourLimbs&)",
    "CIL.Safety.invoke Extracted.program 4 0 [.reference .null] memory = .ok (memory.enterActivation, [.reference .null])");
Prove("Pointer", "UnsafeReferences::Pointer(byte*)",
    "CIL.Safety.invoke Extracted.program 4 0 [Tests.reference] memory = .ok (memory.enterActivation, [Tests.reference])");
Prove("Expired", "UnsafeReferences::Word(Examples.FourLimbs&)",
    "CIL.Safety.invoke Extracted.program 4 0 [Tests.reference] (CIL.Safety.expire memory 0) = .error ⟨0, 0, .memory .expiredLifetime (.address ⟨0, 0⟩) 0⟩");
Prove("VectorUninitialized", "UnsafeReferences::ReadHalf(Examples.FourLimbs&)",
    "CIL.Safety.invoke Extracted.program 8 0 [Tests.reference] memory = .ok (memory.enterActivation, [.scalar (.snapshot .vector128 (List.replicate 16 (37, false)))])");
Prove("VectorBounds", "UnsafeReferences::ReadHalf(Examples.FourLimbs&)", """
    CIL.Safety.invoke Extracted.program 8 0 [Tests.reference]
      { memory with
        allocations := fun id => if id = 0 then some ⟨.callerStack, ⟨8, 1, []⟩, true, [8]⟩ else none
        views := [⟨0, 0, 8, true, true⟩] } =
      .error ⟨0, 2, .memory .outsideAllocation (.address ⟨0, 0⟩) 16⟩
    """);
verification.Verify(assembly, "Examples", "UnsafeReferences::Word(Examples.FourLimbs&)",
    At("Examples/Proofs/UnsafeReference.lean"), Path.Combine(root, "Preservation"));
Console.WriteLine("PASS reference reinterpretation preserves arbitrary caller memory and provenance");
Prove("Store", "UnsafeReferences::Store(Examples.FourLimbs&,ulong,ulong,ulong,ulong)", """
    (CIL.Safety.invoke Extracted.program 32 0
      [Tests.reference, .scalar (.i64 1), .scalar (.i64 2), .scalar (.i64 3), .scalar (.i64 18446744073709551615)] memory).map
      (fun (final, values) => (values, [0, 8, 16, 24].map fun offset =>
        CIL.Safety.loadValue final (.address ⟨0, offset⟩) 8)) =
      .ok ([.scalar (.i64 18446744073709551615)], [.ok (.i64 1), .ok (.i64 2), .ok (.i64 3), .ok (.i64 18446744073709551615)])
    """);
Prove("Uninitialized", "UnsafeReferences::Read(Examples.FourLimbs&)",
    "CIL.Safety.invoke Extracted.program 8 0 [Tests.reference] memory = .error ⟨0, 2, .memory .uninitialized (.address ⟨0, 0⟩) 8⟩");
Prove("PastEnd", "UnsafeReferences::PastEnd(Examples.FourLimbs&)",
    "CIL.Safety.invoke Extracted.program 8 0 [Tests.reference] memory = .error ⟨0, 4, .memory .outsideAllocation (.address ⟨0, 32⟩) 8⟩");

var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.UnsafeReferences")!;
var bytes = new byte[32];
foreach (var name in new[]
    { "AreSame", "Less", "Greater", "ByteOffset", "AddSigned", "AddUnsigned", "Subtract", "SubtractUnsigned" })
{
    var offset = name is "AddSigned" or "AddUnsigned" or "Subtract" or "SubtractUnsigned";
    var unsigned = name is "AddUnsigned" or "SubtractUnsigned";
    var selector = $"UnsafeReferences::{name}(System.Byte&," +
        (offset ? unsigned ? "System.UIntPtr)" : "System.IntPtr)" : "System.Byte&)");
    var method = runtime.GetMethod(name)!;
    long expected;
    if (name == "ByteOffset")
        expected = method.CreateDelegate<ReferenceDifference>()(ref bytes[5], ref bytes[2]);
    else if (offset)
    {
        ref var result = ref (unsigned
            ? ref method.CreateDelegate<UnsignedReferenceOffset>()(ref bytes[5], 3)
            : ref method.CreateDelegate<SignedReferenceOffset>()(ref bytes[5], 3));
        expected = Unsafe.ByteOffset(ref bytes[0], ref result);
    }
    else expected = method.CreateDelegate<ReferenceComparison>()(ref bytes[5], ref bytes[2]) ? 1 : 0;
    var argument = offset ? ".scalar (.i64 3)" : ".reference (.address ⟨0, 2⟩)";
    var resultBits = unchecked((ulong)expected);
    var resultValue = offset ? $".reference (.address ⟨0, {expected}⟩)" :
        $".scalar (.{(name == "ByteOffset" ? "i64" : "i32")} {resultBits})";
    Prove(name, selector,
        $"CIL.Safety.invoke Extracted.program 8 0 [.reference (.address ⟨0, 5⟩), {argument}] memory = " +
        $".ok (memory.enterActivation, [{resultValue}])");
}
void Boundary(string name, string theorem, string arguments, string result, string initial = "memory")
{
    File.AppendAllText(Path.Combine(root, name, "Proof.lean"), $$"""

        namespace ExampleProof
        /-- Reference helpers retain checked allocation boundaries without granting authority. -/
        theorem {{theorem}} : CIL.Safety.invoke Extracted.program 8 0
            {{arguments}} ({{initial}}) = {{result}} := by rfl
        #print axioms {{theorem}}
        end ExampleProof

        """);
}
const string backward = ".ok (memory.enterActivation, [.scalar (.i64 (-3))])";
Boundary("ByteOffset", "readonly_difference",
    "[.readOnlyReference (.address ⟨0, 5⟩), .readOnlyReference (.address ⟨0, 2⟩)]", backward);
Boundary("ByteOffset", "difference_needs_no_authority",
    "[.reference (.address ⟨0, 5⟩), .reference (.address ⟨0, 2⟩)]",
    ".ok ({ memory.enterActivation with views := [] }, [.scalar (.i64 (-3))])", "{ memory with views := [] }");
Boundary("ByteOffset", "end_pointer_difference",
    "[.reference (.address ⟨0, 32⟩), .reference (.address ⟨0, 0⟩)]",
    ".ok (memory.enterActivation, [.scalar (.i64 (-32))])");
Boundary("ByteOffset", "cross_allocation_unsupported",
    "[.reference (.address ⟨0, 5⟩), .reference (.address ⟨1, 2⟩)]",
    ".error ⟨0, 2, .unsupported \"Cross-allocation pointer arithmetic\"⟩",
    "{ memory with nextIdentity := 2, allocations := fun identity => if identity < 2 then " +
    "some ⟨.callerStack, ⟨32, 1, []⟩, true, [32]⟩ else none }");
Boundary("ByteOffset", "expired_difference",
    "[.reference (.address ⟨0, 5⟩), .reference (.address ⟨0, 2⟩)]",
    ".error ⟨0, 0, .memory .expiredLifetime (.address ⟨0, 5⟩) 0⟩", "CIL.Safety.expire memory 0");
Boundary("AreSame", "null_equality", "[.reference .null, .reference .null]",
    ".ok (memory.enterActivation, [.scalar (.i32 1)])");
Boundary("AddSigned", "negative_byte_offset", "[.reference (.address ⟨0, 5⟩), .scalar (.i64 (-3))]",
    ".ok (memory.enterActivation, [.reference (.address ⟨0, 2⟩)])");
Boundary("AddUnsigned", "end_byte_offset", "[.reference (.address ⟨0, 5⟩), .scalar (.i64 27)]",
    ".ok (memory.enterActivation, [.reference (.address ⟨0, 32⟩)])");
Boundary("AddUnsigned", "outside_byte_offset", "[.reference (.address ⟨0, 5⟩), .scalar (.i64 28)]",
    ".error ⟨0, 2, .memory .invalidReference (.address ⟨0, 5⟩) 0⟩");
Boundary("Subtract", "negative_subtraction", "[.reference (.address ⟨0, 5⟩), .scalar (.i64 (-3))]",
    ".ok (memory.enterActivation, [.reference (.address ⟨0, 8⟩)])");
Boundary("SubtractUnsigned", "native_wrapping_subtraction",
    "[.reference (.address ⟨0, 5⟩), .scalar (.i64 18446744073709551615)]",
    ".ok (memory.enterActivation, [.reference (.address ⟨0, 6⟩)])");
Boundary("SubtractUnsigned", "readonly_subtraction",
    "[.readOnlyReference (.address ⟨0, 5⟩), .scalar (.i64 3)]",
    ".ok (memory.enterActivation, [.readOnlyReference (.address ⟨0, 2⟩)])");
var words = new ulong[4];
foreach (var (name, offsetType, scalar) in new[]
{
    ("SubtractElements32", "System.Int32", "i32"),
    ("SubtractElementsNative", "System.IntPtr", "i64"),
    ("SubtractElementsUnsigned", "System.UIntPtr", "i64")
})
{
    var method = runtime.GetMethod(name)!;
    ref var result = ref (scalar == "i32"
        ? ref method.CreateDelegate<WordOffset32>()(ref words[3], 2)
        : ref offsetType == "System.IntPtr"
            ? ref method.CreateDelegate<WordOffsetNative>()(ref words[3], 2)
            : ref method.CreateDelegate<WordOffsetUnsigned>()(ref words[3], 2));
    var expected = Unsafe.ByteOffset(ref words[0], ref result);
    Prove(name, $"UnsafeReferences::{name}(System.UInt64&,{offsetType})",
        $"CIL.Safety.invoke Extracted.program 8 0 [.reference (.address ⟨0, 24⟩), .scalar (.{scalar} 2)] " +
        $"memory = .ok (memory.enterActivation, [.reference (.address ⟨0, {expected}⟩)])");
    Boundary(name, "negative_native_stride", $"[.reference (.address ⟨0, 8⟩), .scalar (.{scalar} (-1))]",
        ".ok (memory.enterActivation, [.reference (.address ⟨0, 16⟩)])");
    Boundary(name, "outside_subtraction", $"[.reference (.address ⟨0, 8⟩), .scalar (.{scalar} 2)]",
        ".error ⟨0, 2, .memory .invalidReference (.address ⟨0, 8⟩) 0⟩");
}
Prove("SubtractAggregate", "UnsafeReferences::SubtractAggregate(Examples.FourLimbs&,System.IntPtr)",
    "CIL.Safety.invoke Extracted.program 8 0 [.reference (.address ⟨0, 32⟩), .scalar (.i64 1)] " +
    "memory = .ok (memory.enterActivation, [.reference (.address ⟨0, 0⟩)])");
ref var wrapped = ref runtime.GetMethod("SubtractElementsUnsigned")!.CreateDelegate<WordOffsetUnsigned>()
    (ref words[1], nuint.MaxValue);
if (Unsafe.ByteOffset(ref words[1], ref wrapped) != 8)
    throw new InvalidOperationException("Unsigned element subtraction did not wrap at native width");
Prove("SubtractVector",
    "UnsafeReferences::SubtractVector(System.Runtime.Intrinsics.Vector128`1<System.UInt64>&,System.UIntPtr)",
    "CIL.Safety.invoke Extracted.program 8 0 [.reference (.address ⟨0, 16⟩), .scalar (.i64 1)] " +
    "memory = .ok (memory.enterActivation, [.reference (.address ⟨0, 0⟩)])");
foreach (var (name, width) in new[]
{
    ("AddPointer", 8), ("AddPointerAggregate", 32),
    ("SubtractPointer", 8), ("SubtractPointerAggregate", 32)
})
{
    var subtract = name.StartsWith("Subtract", StringComparison.Ordinal);
    var origin = subtract ? width : 0;
    var expected = subtract ? 0 : width;
    unsafe
    {
        fixed (byte* start = bytes)
        {
            var operation = runtime.GetMethod(name)!.CreateDelegate<PointerOffset>();
            if ((byte*)operation(start + origin, 1) - start != expected ||
                (byte*)operation(start + expected, -1) != start + origin)
                throw new InvalidOperationException("Pointer element offset differs from runtime: " + name);
        }
    }
    Prove(name, $"UnsafeReferences::{name}(byte*,int)",
        $"CIL.Safety.invoke Extracted.program 8 0 [.reference (.address ⟨0, {origin}⟩), " +
        $".scalar (.i32 1)] memory = .ok (memory.enterActivation, [.reference (.address ⟨0, {expected}⟩)])");
    Boundary(name, "negative_element_offset",
        $"[.reference (.address ⟨0, {expected}⟩), .scalar (.i32 (-1))]",
        $".ok (memory.enterActivation, [.reference (.address ⟨0, {origin}⟩)])");
    Boundary(name, "outside_element_offset", "[Tests.reference, .scalar (.i32 5)]",
        ".error ⟨0, 2, .memory .invalidReference (.address ⟨0, 0⟩) 0⟩");
    Boundary(name, "null_element_offset", "[.reference .null, .scalar (.i32 0)]",
        ".error ⟨0, 2, .memory .nullDereference .null 0⟩");
}
queue.Flush();

var controls = new GeneratedEvidence(Path.Combine(root, "OffsetControls"));
foreach (var (name, theorem) in new[]
{
    ("ByteOffset", "method0_models_validated"),
    ("AddPointer", "method0_models_validated"), ("Store", "method0_models_validated"),
    ("AddPointerAggregate", "method0_models_validated"),
    ("SubtractPointer", "method0_models_validated"), ("SubtractPointerAggregate", "method0_models_validated")
})
{
    var path = Path.Combine(root, name, "OffsetControl.lean");
    var source = File.ReadAllText(Path.Combine(root, name, "Extracted.lean"));
    File.WriteAllText(path, NarrowEvidence(source, theorem));
    controls.Add(path, "PASS narrowed pointer offset control: " + name, theorem);
}
controls.Check(replay: false);
var rejected = new RejectedEvidence(Path.Combine(root, "EvidenceRejections"));
const string wrongWidth = "methodArguments := [.primitive .uint32]";
const string wordWidth = "methodArguments := [.primitive .uint64]";
const string signedOffset = "parameters := method.parameters.set 1 (.primitive .intPtr)";
const string unsignedOffset = "parameters := method.parameters.set 1 (.primitive .uintPtr)";
foreach (var (name, pc, fields) in new[]
{
    ("AddSigned", 2, unsignedOffset), ("AddUnsigned", 2, signedOffset),
    ("Subtract", 2, "name := name!\"AddByteOffset\""), ("SubtractUnsigned", 2, signedOffset),
    ("AddPointer", 2, wrongWidth), ("SubtractPointer", 2, "name := name!\"Add\""),
    ("Store", 7, "name := name!\"Subtract\""),
    ("SubtractElements32", 2, signedOffset), ("SubtractElementsUnsigned", 2, "name := name!\"Add\""),
    ("SubtractVector", 2, signedOffset), ("SubtractAggregate", 2, wordWidth),
    ("AddPointerAggregate", 2, wordWidth), ("SubtractPointerAggregate", 2, wordWidth)
})
{
    var source = File.ReadAllText(Path.Combine(root, name, "Extracted.lean"));
    var path = Path.Combine(root, name, "WrongOperation.lean");
    File.WriteAllText(path, ForgeModelEmission(source, pc, ChangedCallOperand(pc, fields)));
    rejected.Add(path, $"PASS offset call emission rejection: {name}", "RuntimeModelsAgree");
}
foreach (var methodName in new[] { "AddPointer", "SubtractPointer" })
{
    var pointerSource = NarrowEvidence(File.ReadAllText(Path.Combine(root, methodName, "Extracted.lean")),
        "method0_models_validated");
    foreach (var (name, before, after) in new[]
    {
        ("offset-type", ".primitive .int32",
            ".primitive .uint32"),
        ("return", "returnType := .pointer (.void)",
            "returnType := .byref (.primitive .uint64)"),
        ("identity", "target := .external externalIdentity0", "target := .external \"forged\""),
        ("scope", "owner := .atom Extraction.runtimeScope", "owner := .atom \"forged\"")
    })
    {
        if (!pointerSource.Contains(before, StringComparison.Ordinal))
            throw new InvalidOperationException("Missing pointer offset mutation: " + name);
        var path = Path.Combine(root, methodName, "Wrong-" + name + ".lean");
        File.WriteAllText(path, pointerSource.Replace(before, after, StringComparison.Ordinal));
        rejected.Add(path, "PASS exact pointer offset rejection: " + methodName + "/" + name, "RuntimeModelsAgree");
    }
}
var byteOffsetSource = NarrowEvidence(File.ReadAllText(Path.Combine(root, "ByteOffset", "Extracted.lean")),
    "method0_models_validated");
foreach (var (name, before, after) in new[]
{
    ("operation", "method0Reachable method0 := by decide",
        "method0Reachable { method0 with code := method0.code.set 2 .sub } := by decide"),
    ("scope", "owner := .atom Extraction.runtimeScope", "owner := .atom \"forged\""),
    ("identity", "target := .external externalIdentity0", "target := .external \"forged\""),
    ("result", "returnType := .primitive .intPtr",
        "returnType := .primitive .uintPtr"),
    ("generic", "typeArguments := [.primitive .byte]",
        "typeArguments := [.byref (.primitive .byte) ]"),
    ("array-storage", ".primitive .byte",
        ".array (.primitive .byte)")
})
{
    if (!byteOffsetSource.Contains(before, StringComparison.Ordinal))
        throw new InvalidOperationException("Missing identity mutation target: " + name);
    var path = Path.Combine(root, "ByteOffset", "Wrong-" + name + ".lean");
    File.WriteAllText(path, byteOffsetSource.Replace(before, after, StringComparison.Ordinal));
    rejected.Add(path, $"PASS exact ByteOffset evidence rejection: {name}", "RuntimeModelsAgree");
}
rejected.Check(parallel: true);

foreach (var mutation in new[] { "reference-field", "class", "pointer", "arity", "parameter", "return", "instance", "scope", "version" })
{
    var output = Path.Combine(root, "Reject-" + mutation);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var method = module.GetType("Examples.UnsafeReferences").Methods.Single(m => m.Name == "Word");
        var call = (GenericInstanceMethod)method.Body.Instructions.Single(i => i.Operand is MethodReference).Operand;
        switch (mutation)
        {
            case "reference-field": module.GetType("Examples.FourLimbs").Fields[0].FieldType = module.TypeSystem.String; break;
            case "class": call.GenericArguments[1] = module.TypeSystem.String; break;
            case "pointer": call.GenericArguments[1] = new PointerType(module.TypeSystem.UInt64); break;
            case "arity": call.GenericArguments.Add(module.TypeSystem.UInt64); break;
            case "parameter": call.Parameters[0].ParameterType = module.TypeSystem.UInt64; break;
            case "return": call.ReturnType = new ByReferenceType(call.ElementMethod.GenericParameters[0]); break;
            case "instance": call.ElementMethod.HasThis = true; break;
            case "scope": call.DeclaringType.Scope = module; break;
            case "version": ((AssemblyNameReference)call.DeclaringType.Scope).Version = new Version(12, 0, 0, 0); break;
        }
        module.Write(dll);
    }
    File.Delete(Path.Combine(output, "Extracted.lean"));
    var result = Execute(Extract("extract", dll, "Examples", "UnsafeReferences::Word(Examples.FourLimbs&)", output));
    if (result.Code == 0 || File.Exists(Path.Combine(output, "Extracted.lean")))
        throw new InvalidOperationException("Unsafe byref mutation accepted: " + mutation);
    Console.WriteLine("PASS unsafe byref rejection: " + mutation);
}

foreach (var mutation in new[] { "parameter", "return", "generic", "scope" })
{
    var output = Path.Combine(root, "Reject-ByteOffset-" + mutation);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var method = module.GetType("Examples.UnsafeReferences").Methods.Single(method => method.Name == "ByteOffset");
        var call = (GenericInstanceMethod)method.Body.Instructions.Single(i => i.Operand is MethodReference).Operand;
        switch (mutation)
        {
            case "parameter": call.Parameters[1].ParameterType = module.TypeSystem.IntPtr; break;
            case "return": call.ReturnType = module.TypeSystem.UIntPtr; break;
            case "generic": call.GenericArguments[0] = module.TypeSystem.String; break;
            case "scope": call.DeclaringType.Scope = module; break;
        }
        module.Write(dll);
    }
    File.Delete(Path.Combine(output, "Extracted.lean"));
    var result = Execute(Extract("extract", dll, "Examples",
        "UnsafeReferences::ByteOffset(System.Byte&,System.Byte&)", output));
    if (result.Code == 0 || File.Exists(Path.Combine(output, "Extracted.lean")))
        throw new InvalidOperationException("Unsafe ByteOffset mutation accepted: " + mutation);
    Console.WriteLine("PASS unsafe ByteOffset metadata rejection: " + mutation);
}

delegate bool ReferenceComparison(ref byte origin, ref byte target);
unsafe delegate byte* PointerOffset(byte* source, int offset);
delegate nint ReferenceDifference(ref byte origin, ref byte target);
delegate ref byte SignedReferenceOffset(ref byte origin, nint offset);
delegate ref byte UnsignedReferenceOffset(ref byte origin, nuint offset);
delegate ref ulong WordOffset32(ref ulong origin, int offset);
delegate ref ulong WordOffsetNative(ref ulong origin, nint offset);
delegate ref ulong WordOffsetUnsigned(ref ulong origin, nuint offset);
