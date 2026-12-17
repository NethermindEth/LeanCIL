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
using System.Runtime.InteropServices;
using Mono.Cecil;

using var verification = new Program();
verification.EnsureExtractorBuilt();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/ArrayResults");
Directory.CreateDirectory(root);
using var metadata = ModuleDefinition.ReadModule(assembly);
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.ArrayResults")!;
var queue = new GeneratedQueue(verification, assembly);
var methods = metadata.GetType("Examples.ArrayResults").Methods.Where(method => method.IsPublic).ToArray();
string[] refused = ["EmptyStrings", "EmptyEnums", "CopyEnums"];
foreach (var method in methods.Where(method => !refused.Contains(method.Name)))
{
    var name = method.Name;
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Proof.lean");
    var runtimeMethod = runtime.GetMethod(name)!;
    var writable = method.Parameters is [{ ParameterType.Name: "Span`1" }];
    string Span(int start, int length, int width = 1) =>
        $".bufferSpan ⟨.address ⟨0, {start}⟩, {length}, {width}, {writable.ToString().ToLowerInvariant()}⟩";
    string Run(string arguments, string memory = "memory") =>
        $"(CIL.Safety.invoke Extracted.program {Fuel} 0 [{arguments}] {memory})";
    string Faults(string run, string fault) =>
        $"(match {run} with | .error ⟨_, _, {fault}⟩ => true | _ => false) = true";
    string Returns(string arguments, string element, int length, ReadOnlySpan<byte> payload,
        string memory = "memory") =>
        $"returned [{arguments}] {memory} = some ({length}, {element}, true, [{string.Join(", ", payload.ToArray())}])";
    string Scalar(string arguments, int value) =>
        $"{Run(arguments)}.map Prod.snd = .ok [.scalar (.i32 {unchecked((uint)value)})]";
    var claims = new List<string>();
    switch (name)
    {
        case "Empty":
            Require(runtimeMethod.CreateDelegate<Func<byte[]>>()().Length == 0, name);
            claims.Add(Returns("", ".unsigned8", 0, []));
            break;
        case "EmptyCharacters":
            Require(runtimeMethod.CreateDelegate<Func<char[]>>()().Length == 0, name);
            claims.Add(Returns("", ".character", 0, []));
            break;
        case "EmptyLength":
            claims.Add(Scalar("", runtimeMethod.CreateDelegate<Func<int>>()()));
            break;
        case "Copy" or "ReadOnlyCopy":
            foreach (var (start, length) in new[] { (1, 0), (1, 1), (3, 5), (0, Size) })
            {
                var source = Bytes().AsSpan(start, length);
                var copy = name == "Copy" ? runtimeMethod.CreateDelegate<Copies>()(source)
                    : runtimeMethod.CreateDelegate<ReadOnlyCopies>()(source);
                claims.Add(Returns(Span(start, length), ".unsigned8", copy.Length, copy));
            }
            var none = name == "Copy" ? runtimeMethod.CreateDelegate<Copies>()(default)
                : runtimeMethod.CreateDelegate<ReadOnlyCopies>()(default);
            Require(none.Length == 0, name);
            claims.Add(Returns($".bufferSpan ⟨.null, 0, 1, {writable.ToString().ToLowerInvariant()}⟩",
                ".unsigned8", 0, []));
            // The copy reads its source and writes only the fresh array, so the source needs no write authority.
            claims.Add(Returns(Span(3, 5), ".unsigned8", 5, Bytes().AsSpan(3, 5), "readOnly"));
            claims.Add(Faults(Run(Span(1, 8), "uninitialized"), ".memory .uninitialized _ _"));
            claims.Add(Faults(Run(Span(1, 8), "lateUninitialized"), ".memory .uninitialized _ _"));
            claims.Add(Faults(Run(Span(1, 8), "unreadable"), ".memory .unreadable _ _"));
            // A view of another element width is not this call's operand.
            claims.Add(Faults(Run(Span(0, 2, width: 2)), ".invalidState"));
            break;
        case "CopyCharacters":
            foreach (var (start, length) in new[] { (0, 0), (2, 3), (1, 4), (0, Size / 2) })
            {
                var copy = runtimeMethod.CreateDelegate<CharacterCopies>()(
                    MemoryMarshal.Cast<byte, char>(Bytes().AsSpan(start, length * 2)));
                claims.Add(Returns(Span(start, length, width: 2), ".character", copy.Length,
                    MemoryMarshal.AsBytes(copy.AsSpan())));
            }
            break;
        case "CopyIntegers":
            foreach (var (start, length) in new[] { (0, 0), (4, 2), (1, 3), (0, Size / 4) })
            {
                var copy = runtimeMethod.CreateDelegate<IntegerCopies>()(
                    MemoryMarshal.Cast<byte, int>(Bytes().AsSpan(start, length * 4)));
                claims.Add(Returns(Span(start, length, width: 4), ".signed32", copy.Length,
                    MemoryMarshal.AsBytes(copy.AsSpan())));
            }
            break;
        case "CopyMiddle":
            foreach (var (start, length) in new[] { (0, 5), (3, 8) })
            {
                var copy = runtimeMethod.CreateDelegate<ReadOnlyCopies>()(Bytes().AsSpan(start, length));
                claims.Add(Returns(Span(start, length), ".unsigned8", copy.Length, copy));
            }
            Require(Throws<ArgumentOutOfRangeException>(() =>
                runtimeMethod.CreateDelegate<ReadOnlyCopies>()(Bytes().AsSpan(0, 4))), name);
            claims.Add(Faults(Run(Span(0, 4)), ".thrown .argumentOutOfRange"));
            break;
        case "StackCopy":
            foreach (var first in new byte[] { 0, 5, 255 })
            {
                var copy = runtimeMethod.CreateDelegate<Func<byte, byte[]>>()(first);
                claims.Add(Returns($".scalar (.i32 {first})", ".unsigned8", copy.Length, copy));
            }
            break;
        // A write to either the copy or its source leaves the other as it was.
        case "SourceAfterCopyWrite" or "CopyAfterSourceWrite":
            claims.Add(Scalar(Span(3, 4), runtimeMethod.CreateDelegate<Reads>()(Bytes().AsSpan(3, 4))));
            Require(Throws<IndexOutOfRangeException>(() =>
                runtimeMethod.CreateDelegate<Reads>()(Bytes().AsSpan(1, 0))), name);
            claims.Add(Faults(Run(Span(1, 0)), ".thrown .indexOutOfRange"));
            break;
        default:
            throw new InvalidOperationException("No claims for " + name);
    }
    File.WriteAllText(proof, "import Extracted\nimport CIL.Safety.Execution\nnamespace ExampleProof\n" + $$"""
        /-- Each byte holds its own offset, so every copy moves distinct values. -/
        def memory : CIL.Safety.Memory := { CIL.Safety.Memory.empty with
          allocations := fun identity => if identity == 0 then
            some ⟨.callerStack, ⟨{{Size}}, 1, []⟩, true, [{{Size}}]⟩ else none
          cells := fun _ offset => ⟨BitVec.ofNat 8 offset, true⟩
          views := [⟨0, 0, {{Size}}, true, true⟩]
          nextIdentity := 1
          stackLimit := 64 }
        /-- Missing initialization faults the read of the source. -/
        def uninitialized : CIL.Safety.Memory := { memory with
          cells := fun _ _ => ⟨0, false⟩ }
        /-- Every byte of the span is read, including its last. -/
        def lateUninitialized : CIL.Safety.Memory := { memory with
          cells := fun allocation offset =>
            if offset == 8 then ⟨0, false⟩ else memory.cells allocation offset }
        /-- A span value grants no read authority over its storage. -/
        def unreadable : CIL.Safety.Memory := { memory with views := [] }
        /-- Storage that may be read but not written. -/
        def readOnly : CIL.Safety.Memory := { memory with views := [⟨0, 0, {{Size}}, true, false⟩] }
        /-- The array a run returns: its length and element type, whether its reference starts an
            allocation the caller did not hold, and the bytes its payload holds in the final memory. -/
        def returned (arguments : List CIL.Safety.Value) (initial : CIL.Safety.Memory) :
            Option (Nat × CIL.ArrayElement × Bool × List (BitVec 8)) :=
          match CIL.Safety.invoke Extracted.program {{Fuel}} 0 arguments initial with
          | .ok (final, [.array view]) =>
            match view.reference, (view.span false).bytes final with
            | .address reference, .ok bytes =>
              some (view.length, view.elementType,
                reference.offset == 0 && decide (1 ≤ reference.allocation), bytes)
            | _, _ => none
          | _ => none
        /-- The returned arrays agree with the runtime's, and an unreadable source faults. -/
        """ + "\ntheorem correctness :\n" + string.Join(" ∧\n", claims) +
        " := by\n  repeat' apply And.intro\n  all_goals rfl\n" +
        "#print axioms correctness\nend ExampleProof\n");
    ModelOperandChecks.Append(proof, method, ArrayModel);
    queue.Add(new(method.FullName, proof, output), () => Console.WriteLine("PASS array result: " + name));
}
queue.Flush();
foreach (var name in refused)
{
    var method = methods.Single(method => method.Name == name);
    var call = method.Body.Instructions.Select(instruction => instruction.Operand)
        .OfType<MethodReference>().Single(reference => reference.Name is "Empty" or "ToArray");
    var output = Path.Combine(root, "Rejected", name);
    Directory.CreateDirectory(output);
    var extracted = Path.Combine(output, "Extracted.lean");
    File.Delete(extracted);
    var rejected = Execute(Extract("extract", assembly, "Examples", method.FullName, output, "scalar"));
    if (rejected.Code == 0 || File.Exists(extracted) ||
        !rejected.Stderr.Contains($"Rejected external call: {call.FullName}", StringComparison.Ordinal))
    {
        throw new InvalidOperationException($"Expected rejection at {call.FullName} in {name}. {rejected.Output}");
    }
}
Console.WriteLine("PASS reference and enum array results rejected");

static byte[] Bytes() => [.. Enumerable.Range(0, Size).Select(offset => (byte)offset)];

static void Require(bool condition, string name)
{
    if (!condition)
    {
        throw new InvalidOperationException("Unexpected runtime result in " + name);
    }
}

static bool Throws<TException>(Action action) where TException : Exception
{
    try
    {
        action();
        return false;
    }
    catch (TException)
    {
        return true;
    }
}

// Each model takes only the array storage of the call's closed element.
static string? ArrayModel(MethodReference call) => call switch
{
    GenericInstanceMethod { Name: "Empty", DeclaringType.FullName: "System.Array", GenericArguments: [var element] } =>
        ".emptyArray " + Element(element),
    { Name: "ToArray", DeclaringType: GenericInstanceType { GenericArguments: [var element] } } =>
        ".spanToArray " + Element(element),
    _ => null
};

static string Element(TypeReference type) => type.MetadataType switch
{
    MetadataType.Byte => ".unsigned8",
    MetadataType.Char => ".character",
    MetadataType.Int32 => ".signed32",
    MetadataType.Int64 => ".signed64",
    _ => throw new InvalidOperationException("Unexpected element: " + type.FullName)
};

partial class Program
{
    const int Size = 48;
    const int Fuel = 200;
    delegate byte[] Copies(Span<byte> source);
    delegate byte[] ReadOnlyCopies(ReadOnlySpan<byte> source);
    delegate char[] CharacterCopies(ReadOnlySpan<char> source);
    delegate int[] IntegerCopies(Span<int> source);
    delegate int Reads(Span<byte> source);
}
