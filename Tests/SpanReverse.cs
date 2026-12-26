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
var root = At("artifacts/SpanReverse");
Directory.CreateDirectory(root);
using var metadata = ModuleDefinition.ReadModule(assembly);
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.SpanReverse")!;
var queue = new GeneratedQueue(verification, assembly);
var methods = metadata.GetType("Examples.SpanReverse").Methods.Where(method => method.IsPublic).ToArray();
foreach (var method in methods)
{
    var name = method.Name;
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Proof.lean");
    var runtimeMethod = runtime.GetMethod(name)!;
    string Span(int start, int length, bool writable = true) =>
        $".bufferSpan ⟨.address ⟨0, {start}⟩, {length}, 1, {writable.ToString().ToLowerInvariant()}⟩";
    string Run(string span, string memory = "memory") =>
        $"(CIL.Safety.invoke Extracted.program {Size} 0 [{span}] {memory})";
    string Faults(string run, string fault) =>
        $"(match {run} with | .error ⟨_, _, {fault}⟩ => true | _ => false) = true";
    // The bytes of the whole allocation after the call, as the runtime leaves its own copy.
    string Cells(string run, byte[] expected) =>
        $"{run}.map (fun result => (List.range {Size}).map fun offset => (result.1.cells 0 offset).bits) = " +
        $".ok [{string.Join(", ", expected)}]";
    var claims = new List<string>();
    foreach (var (start, length) in name == "Middle"
        ? new (int, int)[] { (0, 5), (3, 5), (10, 30) }
        : [(1, 0), (1, 1), (1, 2), (1, 7), (4, 8), (0, Size)])
    {
        var bytes = Enumerable.Range(0, Size).Select(offset => (byte)offset).ToArray();
        var span = bytes.AsSpan(start, length);
        if (name == "First")
        {
            if (length == 0) continue;
            var first = runtimeMethod.CreateDelegate<Reads>()(span);
            claims.Add($"{Run(Span(start, length))}.map Prod.snd = .ok [.scalar (.i32 {first})]");
        }
        else
        {
            runtimeMethod.CreateDelegate<Reverses>()(span);
        }
        claims.Add(Cells(Run(Span(start, length)), bytes));
    }
    if (name == "Middle")
        claims.Add(Faults(Run(Span(0, 4)), ".thrown .argumentOutOfRange"));
    else if (name == "InPlace")
    {
        var untouched = Enumerable.Range(0, Size).Select(offset => (byte)offset).ToArray();
        claims.Add(Cells(Run(".bufferSpan ⟨.null, 0, 1, true⟩"), untouched));
        // The runtime touches no byte of a span of at most one, so neither read nor write authority is needed.
        claims.Add($"{Run(Span(1, 1), "unreadable")}.map Prod.snd = .ok []");
        claims.Add($"{Run(Span(1, 1), "uninitialized")}.map Prod.snd = .ok []");
        claims.Add(Faults(Run(Span(1, 8), "uninitialized"), ".memory .uninitialized _ _"));
        claims.Add(Faults(Run(Span(1, 8), "lateUninitialized"), ".memory .uninitialized _ _"));
        claims.Add(Faults(Run(Span(1, 8), "unreadable"), ".memory .unreadable _ _"));
        claims.Add(Faults(Run(Span(1, 8), "readOnly"), ".memory .unwritable _ _"));
        claims.Add(Faults(Run(Span(1, 8, writable: false)), ".invalidState"));
    }
    File.WriteAllText(proof, "import Extracted\nimport CIL.Safety.Execution\nnamespace ExampleProof\n" + $$"""
        /-- Each byte holds its own offset, so every reversal moves distinct values. -/
        def memory : CIL.Safety.Memory := { CIL.Safety.Memory.empty with
          allocations := fun identity => if identity == 0 then
            some ⟨.callerStack, ⟨{{Size}}, 1, []⟩, true, [{{Size}}]⟩ else none
          cells := fun _ offset => ⟨BitVec.ofNat 8 offset, true⟩
          views := [⟨0, 0, {{Size}}, true, true⟩]
          nextIdentity := 1 }
        /-- Missing initialization faults the snapshot. -/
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
        /-- The reversal agrees with the runtime's bytes and faults without authority over the span. -/
        """ + "\ntheorem correctness :\n" + string.Join(" ∧\n", claims) +
        " := by\n  repeat' apply And.intro\n  all_goals rfl\n" +
        "#print axioms correctness\nend ExampleProof\n");
    ModelOperandChecks.Append(proof, method, ReverseModel);
    queue.Add(new(method.FullName, proof, output), () => Console.WriteLine("PASS span reversal: " + name));
}
queue.Flush();

// The reversal model takes no operand from the call.
static string? ReverseModel(MethodReference call) =>
    call.DeclaringType.FullName == "System.MemoryExtensions" && call.Name == "Reverse"
        ? ".memory .spanReverse" : null;

partial class Program
{
    const int Size = 48;
    delegate void Reverses(Span<byte> bytes);
    delegate byte Reads(Span<byte> bytes);
}
