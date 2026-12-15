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
    var writable = name == "WritableIndex";
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Proof.lean");
    var runtimeMethod = runtime.GetMethod(name)!;
    string Run(int start, int length, byte value, string memory = "memory") =>
        $"(CIL.Safety.invoke Extracted.program {Size} 0 [.bufferSpan ⟨.address ⟨0, {start}⟩, {length}, 1, " +
        $"{writable.ToString().ToLowerInvariant()}⟩{(prefix ? "" : $", .scalar (.i32 {value})")}] {memory})";
    string Faults(string run, string fault) =>
        $"(match {run} with | .error ⟨_, _, {fault}⟩ => true | _ => false) = true";
    var claims = new List<string>();
    foreach (var (start, length, value) in prefix
        ? new (int, int, byte)[] { (1, 4, 0), (18, 4, 0), (20, 28, 0) }
        : [(1, 0, 0), (1, 8, 0), (1, 24, 0), (20, 8, 7), (20, 9, 7), (1, 30, 7), (0, Size, 0)])
    {
        var span = bytes.AsSpan(start, length);
        var result = prefix ? (runtimeMethod.CreateDelegate<Prefix>()(span) ? 1 : 0)
            : writable ? runtimeMethod.CreateDelegate<WritableSearch>()(span, value)
            : runtimeMethod.CreateDelegate<Search>()(span, value);
        claims.Add($"{Run(start, length, value)}.map Prod.snd = .ok [.scalar (.i32 {(uint)result})]");
    }
    if (prefix)
        claims.Add(Faults(Run(1, 3, 0), ".thrown .argumentOutOfRange"));
    else
    {
        claims.Add($"(CIL.Safety.invoke Extracted.program {Size} 0 [.bufferSpan ⟨.null, 0, 1, " +
            $"{writable.ToString().ToLowerInvariant()}⟩, .scalar (.i32 0)] memory).map Prod.snd = " +
            ".ok [.scalar (.i32 4294967295)]");
        claims.Add(Faults(Run(1, 8, 0, "uninitialized"), ".memory .uninitialized _ _"));
        claims.Add(Faults(Run(1, 8, 0, "unreadable"), ".memory .unreadable _ _"));
        claims.Add(Faults(Run(1, 46, 0, "lateUninitialized"), ".memory .uninitialized _ _"));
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

// The search model takes no operand from the overload: both receivers run the same byte search.
static string? SearchModel(MethodReference call) =>
    call.DeclaringType.FullName == "System.MemoryExtensions" && call.Name == "IndexOfAnyExcept"
        ? ".memory .spanIndexOfAnyExcept" : null;

partial class Program
{
    const int Size = 48;
    delegate int Search(ReadOnlySpan<byte> bytes, byte value);
    delegate int WritableSearch(Span<byte> bytes, byte value);
    delegate bool Prefix(ReadOnlySpan<byte> bytes);
}
