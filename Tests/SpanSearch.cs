#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ../scripts/Checking/BatchVerification.cs
#:include GeneratedEvidence.cs
#:include ModelOperandChecks.cs

using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using Mono.Cecil;

using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/SpanSearch");
Directory.CreateDirectory(root);
using var metadata = ModuleDefinition.ReadModule(assembly);
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.SpanSearch")!;
var queue = new GeneratedQueue(verification, assembly);
var bytes = Enumerable.Range(0, Size).Select(Cell).ToArray();
var methods = metadata.GetType("Examples.SpanSearch").Methods.Where(method => method.IsPublic).ToArray();
foreach (var method in methods)
{
    var name = method.Name;
    var prefix = name == "PrefixNonZero";
    var writable = method.Parameters[0].ParameterType.Name == "Span`1";
    var element = prefix ? MetadataType.Byte : method.Parameters[1].ParameterType.MetadataType;
    var width = Width(element);
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Proof.lean");
    var runtimeMethod = runtime.GetMethod(name)!;
    // An element of at most four bytes takes an int32 operand, extended as its type says; eight bytes take an int64.
    string Operand(long value) => width == 8 ? $".scalar (.i64 {unchecked((ulong)value)})"
        : $".scalar (.i32 {unchecked((uint)value)})";
    string View(int start, int length, int elementWidth) =>
        $".bufferSpan ⟨.address ⟨0, {start}⟩, {length}, {elementWidth}, {writable.ToString().ToLowerInvariant()}⟩";
    string Run(int start, int length, long value, string memory = "memory") =>
        $"(CIL.Safety.invoke Extracted.program {Size} 0 [{View(start, length, width)}" +
        $"{(prefix ? "" : ", " + Operand(value))}] {memory})";
    string Faults(string run, string fault) =>
        $"(match {run} with | .error ⟨_, _, {fault}⟩ => true | _ => false) = true";
    int Find(int start, int length, long value)
    {
        var raw = bytes.AsSpan(start, length * width);
        return element switch
        {
            MetadataType.Byte => Typed<byte>(runtimeMethod, writable, raw, value),
            MetadataType.SByte => Typed<sbyte>(runtimeMethod, writable, raw, value),
            MetadataType.Char => Typed<char>(runtimeMethod, writable, raw, value),
            MetadataType.Int32 => Typed<int>(runtimeMethod, writable, raw, value),
            MetadataType.UInt64 => Typed<ulong>(runtimeMethod, writable, raw, value),
            _ => throw new InvalidOperationException("Unexpected element: " + element)
        };
    }
    // Wider elements start at odd offsets too, where one byte of an element matches and another differs.
    (int Start, int Length, long Value)[] cases = prefix ? [(1, 4, 0), (18, 4, 0), (20, 28, 0)] : width switch
    {
        1 => [(1, 0, 0), (1, 8, 0), (1, 24, 0), (20, 8, 7), (20, 9, 7), (1, 30, 7), (0, Size, 0)],
        2 => [(0, 0, 0), (0, 10, 0), (0, 12, 0), (20, 4, 0x0707), (20, 5, 0x0707), (19, 3, 0x0700), (0, Size / 2, 0)],
        4 => [(0, 0, 0), (0, 5, 0), (0, 6, 0), (20, 2, 0x07070707), (20, 3, 0x07070707), (18, 2, 0x07070000),
            (0, Size / 4, 0)],
        _ => [(0, 0, 0), (0, 2, 0), (0, 3, 0), (20, 1, 0x0707070707070707), (20, 2, 0x0707070707070707),
            (0, Size / 8, 0)]
    };
    // A negative value keeps only its low byte, which no zero byte equals.
    if (element == MetadataType.SByte) cases = [.. cases, (1, 8, -1)];
    var claims = new List<string>();
    if (element == MetadataType.SByte)
    {
        const string allMinusOne = "{ memory with cells := fun _ _ => ⟨255, true⟩ }";
        claims.Add($"{Run(1, 8, -1, allMinusOne)}.map Prod.snd = .ok [.scalar (.i32 (-1))]");
    }
    foreach (var (start, length, value) in cases)
    {
        var result = prefix ? (runtimeMethod.CreateDelegate<Prefix>()(bytes.AsSpan(start, length)) ? 1 : 0)
            : Find(start, length, value);
        claims.Add($"{Run(start, length, value)}.map Prod.snd = .ok [.scalar (.i32 {(uint)result})]");
    }
    if (prefix)
        claims.Add(Faults(Run(1, 3, 0), ".thrown .argumentOutOfRange"));
    else
    {
        var (whole, some) = width == 1 ? (46, 8) : (Size / width, 16 / width);
        claims.Add($"(CIL.Safety.invoke Extracted.program {Size} 0 [.bufferSpan ⟨.null, 0, {width}, " +
            $"{writable.ToString().ToLowerInvariant()}⟩, {Operand(0)}] memory).map Prod.snd = " +
            ".ok [.scalar (.i32 4294967295)]");
        claims.Add(Faults(Run(1, some, 0, "uninitialized"), ".memory .uninitialized _ _"));
        claims.Add(Faults(Run(1, some, 0, "unreadable"), ".memory .unreadable _ _"));
        claims.Add(Faults(Run(width == 1 ? 1 : 0, whole, 0, "lateUninitialized"), ".memory .uninitialized _ _"));
        // A view of another element width is not this call's operand.
        claims.Add(Faults($"(CIL.Safety.invoke Extracted.program {Size} 0 [{View(0, 2, width == 1 ? 2 : 1)}, " +
            $"{Operand(0)}] memory)", ".invalidState"));
    }
    File.WriteAllText(proof, "import Extracted\nimport CIL.Safety.Execution\nnamespace ExampleProof\n" + $$"""
        /-- Zero bytes, then sevens from offset 20, then bytes equal to their offsets from 28. -/
        def memory : CIL.Safety.Memory := { CIL.Safety.Memory.empty with
          allocations := fun identity => if identity == 0 then
            some ⟨.callerStack, ⟨{{Size}}, 1, []⟩, true, [{{Size}}]⟩ else none
          cells := fun _ offset =>
            ⟨BitVec.ofNat 8 (if offset < 20 then 0 else if offset < 28 then 7 else offset), true⟩
          views := [⟨0, 0, {{Size}}, true, true⟩]
          nextIdentity := 1 }
        /-- Missing initialization faults the search. -/
        def uninitialized : CIL.Safety.Memory := { memory with
          cells := fun _ _ => ⟨0, false⟩ }
        /-- Every byte of the span is read, including bytes after the first mismatch. -/
        def lateUninitialized : CIL.Safety.Memory := { memory with
          cells := fun allocation offset =>
            if offset == 40 then ⟨0, false⟩ else memory.cells allocation offset }
        /-- A span value grants no read authority over its storage. -/
        def unreadable : CIL.Safety.Memory := { memory with views := [] }
        /-- The search agrees with runtime results and faults on any unreadable span byte. -/
        """ + "\ntheorem correctness :\n" + string.Join(" ∧\n", claims) +
        " := by\n  repeat' apply And.intro\n  all_goals rfl\n" +
        "#print axioms correctness\nend ExampleProof\n");
    ModelOperandChecks.Append(proof, method, SearchModel);
    queue.Add(new(method.FullName, proof, output), () => Console.WriteLine("PASS span search: " + name));
}
queue.Flush();

static byte Cell(int offset) => (byte)(offset < 20 ? 0 : offset < 28 ? 7 : offset);

static int Width(MetadataType element) => element switch
{
    MetadataType.Byte or MetadataType.SByte => 1,
    MetadataType.Char or MetadataType.Int16 or MetadataType.UInt16 => 2,
    MetadataType.Int32 or MetadataType.UInt32 => 4,
    MetadataType.Int64 or MetadataType.UInt64 => 8,
    _ => throw new InvalidOperationException("Unexpected element: " + element)
};

// The runtime reads the same bytes as elements of T, and the value as the low bytes of the operand.
static int Typed<T>(MethodInfo search, bool writable, Span<byte> raw, long value) where T : unmanaged
{
    var elements = MemoryMarshal.Cast<byte, T>(raw);
    var typed = Unsafe.As<long, T>(ref value);
    return writable ? search.CreateDelegate<WritableSearch<T>>()(elements, typed)
        : search.CreateDelegate<Search<T>>()(elements, typed);
}

// The search model takes only the element width from the overload: both receivers run the same search.
static string? SearchModel(MethodReference call) =>
    call is GenericInstanceMethod { GenericArguments: [var element] } &&
    call.DeclaringType.FullName == "System.MemoryExtensions" && call.Name == "IndexOfAnyExcept"
        ? $".memory (.spanIndexOfAnyExcept {Width(element.MetadataType)})" : null;

partial class Program
{
    const int Size = 48;
    delegate int Search<T>(ReadOnlySpan<T> elements, T value);
    delegate int WritableSearch<T>(Span<T> elements, T value);
    delegate bool Prefix(ReadOnlySpan<byte> bytes);
}
