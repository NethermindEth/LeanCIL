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
#:include BulkCallEvidence.cs

using System.Reflection;
using System.Runtime.InteropServices;
using Mono.Cecil;
using Mono.Cecil.Cil;

// Each case runs on the CLR first; the extracted method must give the same result, view or exception.
// Allocation 0 of the Lean memory stands for `data`, whose byte at offset i is i + 10.
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/ReadOnlyMemories");
Directory.CreateDirectory(root);
var evidence = new GeneratedEvidence(root);
using var metadata = ModuleDefinition.ReadModule(assembly);
var signatures = metadata.GetType("Examples.ReadOnlyMemories").Methods.ToDictionary(method => method.Name,
    method => method.FullName);
var runtime = Assembly.LoadFile(assembly).GetType("Examples.ReadOnlyMemories")!;
byte[] data = [10, 11, 12, 13, 14, 15, 16, 17];
ReadOnlyMemory<byte> whole = data;
Memory<byte> writable = data;

// A fault names the pc of the call that raises it; a case without one returns normally.
(string Method, object?[] Arguments, int? FaultPc)[] cases =
[
    ("First", [whole], null),
    ("First", [default(ReadOnlyMemory<byte>)], null),
    ("SliceAt", [whole, 3, 1], null),
    ("SliceAt", [whole, 9, 0], 2),
    ("SliceAt", [whole, 7, 1], 9),
    ("RangeLength", [whole, 2, 5], null),
    ("RangeLength", [whole, 4, 5], 3),
    ("RangeLength", [whole, -1, 2], 3),
    ("RangeLength", [whole, 0, -1], 3),
    ("SliceAt", [whole, -1, 0], 2),
    ("Empty", [whole], null),
    ("Empty", [default(ReadOnlyMemory<byte>)], null),
    ("Wrap", [data], null),
    ("Wrap", [null], null),
    ("Construct", [data, 1, 3], null),
    ("Construct", [data, 6, 3], 3),
    ("Construct", [null, 0, 0], null),
    ("Construct", [null, 1, 0], 3),
    ("ConstructInPlace", [data, 2, 6], null),
    ("ConstructInPlace", [data, 3, 6], 4),
    ("AsMemoryLength", [data, 3], null),
    ("AsMemoryLength", [data, 9], 2),
    ("AsMemoryLength", [null, 0], null),
    ("AsMemoryLength", [null, 1], 2),
    ("ReadOnly", [new Memory<byte>(data)], null),
    ("Write", [new Memory<byte>(data), 8, (byte)1], 5),
    ("DefaultLength", [], null),
    ("EmptyIsEmpty", [], null),
    ("WritableSlice", [writable, 2, 5], null),
    ("WritableSlice", [writable, 4, 5], 3),
    ("WritableSliceFrom", [writable, 3], null),
    ("WritableSliceFrom", [writable, 9], 2),
    ("WritableLength", [writable], null),
    ("WritableLength", [default(Memory<byte>)], null),
    ("WritableIsEmpty", [writable], null),
    ("WritableIsEmpty", [default(Memory<byte>)], null),
    ("WritableEmpty", [], null),
    ("WritableWrap", [data], null),
    ("WritableWrap", [null], null),
    ("WritableConstruct", [data, 1, 3], null),
    ("WritableConstruct", [data, 6, 3], 3),
    ("WritableConstructWhole", [data], null),
    ("WritableConstructWhole", [null], null),
    ("AsMemoryWhole", [data], null),
    ("AsMemoryCounted", [data, 2, 5], null),
    ("AsMemoryCounted", [data, 4, 5], 3),
];

// The model operation of one retained call per method, by pc.
var models = new Dictionary<string, (int Pc, string Operation)>(StringComparer.Ordinal)
{
    ["First"] = (7, ".spanReadOnly"),
    ["SliceAt"] = (2, ".spanSlice 1 false false"),
    ["RangeLength"] = (3, ".spanSlice 1 false true"),
    ["Empty"] = (1, ".observeView .spanEmpty"),
    ["Wrap"] = (1, ".arraySpan .unsigned8 false .whole"),
    ["ConstructInPlace"] = (6, ".spanLength"),
    ["AsMemoryLength"] = (2, ".arraySpan .unsigned8 true .fromStart"),
    ["ReadOnly"] = (1, ".spanReadOnly"),
    ["Write"] = (1, ".spanReinterpret 1 1 true"),
    ["DefaultLength"] = (3, ".spanLength"),
    ["EmptyIsEmpty"] = (0, ".spanEmpty 1 false"),
};

// Lean stores a memory as its byte view, so the extractor refuses a body that moves a span into memory storage or a
// memory into span storage.
foreach (var (method, local) in new[]
{
    ("SpanIntoMemory", "System.ReadOnlyMemory`1<System.Byte>"),
    ("MemoryIntoSpan", "System.ReadOnlySpan`1<System.Byte>")
})
{
    var output = Path.Combine(root, "Rejected-" + method);
    Directory.CreateDirectory(output);
    var patched = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var body = module.GetType("Examples.ReadOnlyMemories").Methods.Single(member => member.Name == method).Body;
        var reset = body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Initobj);
        if (reset.Previous.OpCode.Code is not (Code.Ldloca or Code.Ldloca_S) ||
            ((TypeReference)reset.Operand).FullName != local)
            throw new InvalidOperationException("Missing default store fixture: " + method);
        var processor = body.GetILProcessor();
        processor.Replace(reset.Previous, processor.Create(OpCodes.Ldarg_0));
        processor.Replace(reset, processor.Create(OpCodes.Stloc_0));
        module.Write(patched);
    }
    var result = Execute(["dotnet", ExtractorPath, "extract", patched, signatures[method], output]);
    if (result.Code == 0 || !result.Output.Contains("Unsupported exchange of a memory and a span: IL_0001: stloc.0",
            StringComparison.Ordinal))
        throw new Exception("A store between memory and span storage was not rejected: " + method + "\n" +
            result.Output);
    Console.WriteLine("PASS store between memory and span storage rejected: " + method);
}

foreach (var (method, marker) in new[]
{
    ("TextLength", "Unsupported type: System.ReadOnlyMemory`1<System.Char>"),
    ("ManagedLength", "Unsupported type: System.Buffers.MemoryManager`1<System.Byte>"),
    ("FieldBytes", "Unsupported memory field: System.ReadOnlyMemory`1<System.Byte>"),
    ("ViewBytes", "Unsupported memory field: System.ReadOnlyMemory`1<System.Byte>"),
    ("HolderBytes", "Unsupported class instance field type: System.ReadOnlyMemory`1<System.Byte>"),
    ("ElementLength", "Unsupported array shape or element type: System.ReadOnlyMemory`1<System.Byte>[]")
})
{
    var result = Execute(["dotnet", ExtractorPath, "extract", assembly, signatures[method],
        Path.Combine(root, "Rejected-" + method)]);
    if (result.Code == 0 || !result.Output.Contains(marker, StringComparison.Ordinal))
        throw new Exception("An unsupported memory was not rejected: " + method + "\n" + result.Output);
    Console.WriteLine("PASS unsupported memory rejected: " + method);
}

var claims = new Dictionary<string, List<string>>(StringComparer.Ordinal);
foreach (var (method, arguments, faultPc) in cases)
{
    var expected = ClrOutcome(runtime, method, arguments, faultPc);
    var call = $"(CIL.Safety.invoke Extracted.program 64 0 [{string.Join(", ", arguments.Select(Lean))}] " +
        "inputMemory).map Prod.snd";
    if (!claims.TryGetValue(method, out var list)) claims.Add(method, list = []);
    list.Add($"{call} = {expected}");
}

// A write through `Memory<byte>.Span` stores into the array's storage.
var written = data.ToArray();
runtime.GetMethod("Write")!.Invoke(null, [new Memory<byte>(written), 2, (byte)99]);
if (written[2] != 99) throw new Exception("CLR Write did not store through the memory's span");
claims["Write"].Add("(match CIL.Safety.invoke Extracted.program 64 0 " +
    $"[{Lean(new Memory<byte>(data))}, {Lean(2)}, {Lean((byte)99)}] inputMemory with " +
    "| .ok (memory, values) => values.isEmpty && memory.cells 0 2 == ⟨99, true⟩ " +
    "| .error _ => false) = true");

RequireLeanFixtures("CIL.Extraction.Translation", "CIL.Safety.StepComposition");
foreach (var (method, statements) in claims)
{
    var output = Path.Combine(root, method);
    Run(["dotnet", ExtractorPath, "extract", assembly, signatures[method], output]);
    var proof = Path.Combine(root, method + ".lean");
    File.WriteAllText(proof, $$"""
        import CIL.Safety.StepComposition
        {{File.ReadAllText(Path.Combine(output, "Extracted.lean"))}}

        /-- Allocation 0 holds the eight bytes of `data`, 10 through 17. -/
        private def inputMemory : CIL.Safety.Memory := { CIL.Safety.Memory.empty with
          allocations := fun identity => if identity == 0 then
            some ⟨.callerStack, ⟨8, 1, []⟩, true, []⟩ else none
          cells := fun _ offset => ⟨BitVec.ofNat 8 (offset + 10), true⟩
          views := [⟨0, 0, 8, true, true⟩]
          nextIdentity := 1 }

        /-- The extracted method agrees with the CLR on every case. -/
        theorem memory_cases :
            {{string.Join(" ∧\n    ", statements)}} := by
          and_intros <;> first | rfl | decide +kernel
        #print axioms memory_cases
        """);
    if (models.TryGetValue(method, out var model))
        File.AppendAllText(proof, BulkCallEvidence(0, model.Pc, model.Operation));
    evidence.Add(proof, "PASS byte memory agrees with the CLR: " + method);
}

evidence.Check(replay: false);

partial class Program
{
    // The Lean value standing for a CLR argument or result over `data` (allocation 0).
    static string Lean(object? value) => value switch
    {
        null => ".object .null",
        byte[] { Length: 8 } => ".array ⟨.address ⟨0, 0⟩, 8, .unsigned8⟩",
        int number => number < 0 ? $".scalar (.i32 (BitVec.ofInt 32 ({number})))" : $".scalar (.i32 {number})",
        byte number => $".scalar (.i32 {number})",
        bool flag => $".scalar (.i32 {(flag ? 1 : 0)})",
        ReadOnlyMemory<byte> memory => View(memory, false),
        Memory<byte> memory => View(memory, true),
        _ => throw new InvalidOperationException("No Lean value for " + value.GetType())
    };

    // An array-backed memory is the view of its segment; the default memory is the empty null view.
    static string View(ReadOnlyMemory<byte> memory, bool writable)
    {
        var access = writable ? "true" : "false";
        if (MemoryMarshal.TryGetArray(memory, out var segment) && segment.Array is { Length: 8 })
            return $".bufferSpan ⟨.address ⟨0, {segment.Offset}⟩, {segment.Count}, 1, {access}⟩";
        if (memory.Equals(default(ReadOnlyMemory<byte>))) return $".bufferSpan ⟨.null, 0, 1, {access}⟩";
        throw new InvalidOperationException("Memory without array backing");
    }

    // The CLR result as the Lean outcome, or the located fault of an exception the model raises.
    static string ClrOutcome(Type runtime, string method, object?[] arguments, int? faultPc)
    {
        var target = runtime.GetMethod(method)!;
        try
        {
            var result = target.Invoke(null, arguments);
            if (faultPc is not null) throw new Exception($"CLR {method} returned where a fault was expected");
            return target.ReturnType == typeof(void) ? ".ok []" : $".ok [{Lean(result)}]";
        }
        catch (TargetInvocationException failure) when (faultPc is { } pc)
        {
            var thrown = failure.InnerException switch
            {
                ArgumentOutOfRangeException => ".argumentOutOfRange",
                IndexOutOfRangeException => ".indexOutOfRange",
                var other => throw new Exception($"CLR {method} threw {other}")
            };
            return $".error ⟨0, {pc}, .thrown {thrown}⟩";
        }
    }
}
