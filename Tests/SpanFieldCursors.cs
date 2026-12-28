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

using System.Reflection;
using Mono.Cecil;

// Byref-like cursors keep a span in a field: the constructor stores it, and each method loads it back.
// Cursors also move whole: returned from a constructing call, copied between locals and read through a
// reference, each copy carrying the view with its own position.
using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/SpanFieldCursors");
Directory.CreateDirectory(root);
using var metadata = ModuleDefinition.ReadModule(assembly);
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.SpanFieldCursors")!;
var queue = new GeneratedQueue(verification, assembly);
byte[] Bytes() => [.. Enumerable.Range(0, 48).Select(index => (byte)(index * 37 + 128))];
string Run(string name, int length, bool writable, string memory, string extra = "") =>
    "CIL.Safety.invoke Extracted.program 512 0 " +
    $"[.bufferSpan ⟨.address ⟨0, 1⟩, {length}, 1, {writable.ToString().ToLowerInvariant()}⟩{extra}] {memory}";
string Faults(string run, string fault) =>
    $"(match {run} with | .error ⟨_, _, {fault}⟩ => true | _ => false) = true";
var methods = metadata.GetType("Examples.SpanFieldCursors").Methods;
foreach (var method in methods.Where(method => method.IsPublic || method.Name == "ReadParameter"))
{
    var name = method.Name;
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Proof.lean");
    var claims = new List<string>();
    if (name == "ReadParameter")
    {
        string Invoke(string argument) => $"CIL.Safety.invoke Extracted.program 512 0 [{argument}] memory";
        const string position = "List.replicate 4 (0, true)";
        string Cursor(int width, bool writable, string prefix = position) =>
            Invoke($".holder ([], {prefix} ++ List.replicate 4 (97, false)) ⟨.address ⟨0, 1⟩, 2, {width}, " +
                $"{writable.ToString().ToLowerInvariant()}⟩");
        claims.Add($"({Cursor(1, false)}).map Prod.snd = .ok [.scalar (.i32 {Bytes()[1]})]");
        claims.Add(Faults(Cursor(1, false, "List.replicate 4 (97, false)"), ".memory .uninitialized _ _"));
        claims.Add(Faults(Cursor(2, false), ".invalidState"));
        claims.Add(Faults(Cursor(1, true), ".invalidState"));
        claims.Add(Faults(Invoke(".scalar (.aggregate (List.replicate 24 0))"), ".invalidState"));
    }
    else if (name == "PutTwo")
    {
        var runtimeMethod = runtime.GetMethod(name)!;
        var bytes = Bytes();
        runtimeMethod.CreateDelegate<PutBytes>()(bytes.AsSpan(1, 4), 7, 9);
        claims.Add($"({Run(name, 4, true, "memory", ", .scalar (.i32 7), .scalar (.i32 9)")}).map (fun result => " +
            "(result.2, (CIL.Safety.read result.1 ⟨0, 0⟩ 48 1).toOption)) = " +
            $".ok ([], some [{string.Join(", ", bytes)}])");
        claims.Add(Faults(Run(name, 1, true, "memory", ", .scalar (.i32 7), .scalar (.i32 9)"), ".thrown _"));
        claims.Add(Faults(Run(name, 4, true, "readOnlyMemory", ", .scalar (.i32 7), .scalar (.i32 9)"),
            ".memory .unwritable _ _"));
    }
    else
    {
        var read = runtime.GetMethod(name)!.CreateDelegate<ReadBytes>();
        foreach (var length in new[] { 2, 5 })
            claims.Add($"({Run(name, length, false, "memory")}).map Prod.snd = " +
                $".ok [.scalar (.i32 {read(Bytes().AsSpan(1, length))})]");
        // Every reader but RemainingAfterOne reads a second element, through a moved cursor for those
        // that copy, open or peek one, so a one-byte span runs past its end.
        claims.Add(Faults(Run(name, name == "RemainingAfterOne" ? 0 : 1, false, "memory"), ".thrown _"));
        claims.Add(Faults(Run(name, 2, false, "uninitialized"), ".memory .uninitialized _ _"));
    }
    File.WriteAllText(proof, "import Extracted\nimport CIL.Safety.Execution\nnamespace ExampleProof\n" + """
        /-- Caller storage whose bytes differ at every offset. -/
        def memory : CIL.Safety.Memory := { CIL.Safety.Memory.empty with
          allocations := fun identity => if identity == 0 then
            some ⟨.callerStack, ⟨48, 1, []⟩, true, [48]⟩ else none
          cells := fun _ offset => ⟨BitVec.ofNat 8 (offset * 37 + 128), true⟩
          views := [⟨0, 0, 48, true, true⟩]
          nextIdentity := 1 }
        /-- Uninitialized caller bytes. -/
        def uninitialized : CIL.Safety.Memory := { memory with
          cells := fun _ offset => ⟨BitVec.ofNat 8 (offset * 37 + 128), false⟩ }
        /-- A writable span value grants no storage authority. -/
        def readOnlyMemory : CIL.Safety.Memory := { memory with
          views := [⟨0, 0, 48, true, false⟩] }
        /-- The cursor reads and writes through the span its field holds, as the runtime does. -/
        """ + "\ntheorem correctness :\n" + string.Join(" ∧\n", claims) +
        " := by\n  repeat' apply And.intro\n  all_goals cil_kernel_rfl\n" +
        "#print axioms correctness\nend ExampleProof\n");
    queue.Add(new(method.FullName, proof, output), () => Console.WriteLine("PASS span field cursor: " + name));
}
queue.Flush();

partial class Program
{
    delegate int ReadBytes(ReadOnlySpan<byte> bytes);
    delegate void PutBytes(Span<byte> bytes, byte first, byte second);
}
