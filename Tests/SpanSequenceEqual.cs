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
#:include BulkCallEvidence.cs
#:include RejectedEvidence.cs

using System.Reflection;
using Mono.Cecil;

using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/SpanSequenceEqual");
Directory.CreateDirectory(root);
using var metadata = ModuleDefinition.ReadModule(assembly);
var methods = metadata.GetType("Examples.SpanSequenceEquals").Methods;
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.SpanSequenceEquals")!;
RuntimeChecks(runtime);
var queue = new GeneratedQueue(verification, assembly);
foreach (var method in methods.Where(method => method.IsPublic))
{
    var name = method.Name;
    var width = name == "EqualLongs" ? 8 : 1;
    var writable = name == "EqualWritable";
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Proof.lean");
    var claims = new List<string>();
    string Run(int left, int leftLength, int right, int rightLength, string memory = "memory") =>
        "(CIL.Safety.invoke Extracted.program 32 0 [" +
        $".bufferSpan ⟨.address ⟨0, {left}⟩, {leftLength}, {width}, {writable.ToString().ToLowerInvariant()}⟩, " +
        $".bufferSpan ⟨.address ⟨1, {right}⟩, {rightLength}, {width}, false⟩] {memory}).map Prod.snd";
    void Returns(string run, bool equal) => claims.Add($"{run} = .ok [.scalar (.i32 {(equal ? 1 : 0)})]");
    // Allocation 1 repeats allocation 0's bytes, except at offset 8.
    Returns(Run(0, 8 / width, 0, 8 / width), true);
    Returns(Run(0, 16 / width, 0, 16 / width), false);
    Returns(Run(0, 8 / width, 0, 16 / width), false);
    Returns(Run(16, 16 / width, 16, 16 / width), true);
    Returns(Run(32, 0, 32, 0), true);
    if (name == "Equal")
    {
        Returns(Run(9, 6, 9, 6), true);
        Returns(Run(1, 6, 2, 6), false);
        Returns(Run(2, 5, 20, 3, "uninitialized"), false);
        claims.Add($"{Run(2, 5, 20, 5, "uninitialized")} = " +
            ".error ⟨0, 2, .memory .uninitialized (.address ⟨0, 2⟩) 5⟩");
        claims.Add("(CIL.Safety.invoke Extracted.program 32 0 " +
            "[.bufferSpan ⟨.null, 0, 1, false⟩, .bufferSpan ⟨.null, 0, 1, false⟩] memory).map Prod.snd = " +
            ".ok [.scalar (.i32 1)]");
    }
    File.WriteAllText(proof, $$"""
        import Extracted
        import CIL.Safety.StepComposition
        namespace ExampleProof
        /-- Two allocations hold the same bytes, except that the second differs at offset 8. -/
        def memory : CIL.Safety.Memory := { CIL.Safety.Memory.empty with
          allocations := fun identity => if identity < 2 then
            some ⟨.callerStack, ⟨32, 1, []⟩, true, [32]⟩ else none
          cells := fun identity offset =>
            ⟨BitVec.ofNat 8 (if identity == 1 && offset == 8 then 255 else offset), true⟩
          views := [⟨0, 0, 32, true, true⟩, ⟨1, 0, 32, true, true⟩]
          nextIdentity := 2 }
        /-- Uninitialized bytes cannot be compared, but unequal lengths read none. -/
        def uninitialized : CIL.Safety.Memory := { memory with
          cells := fun _ offset => ⟨BitVec.ofNat 8 offset, false⟩ }
        /-- Comparing returns whether the lengths and bytes agree, and reads only equal-length views. -/
        theorem correctness :
        {{string.Join(" ∧\n", claims)}} := by and_intros <;> rfl
        #print axioms correctness
        end ExampleProof
        """);
    // A writable receiver is converted to a read-only span before the call.
    File.AppendAllText(proof, BulkCallEvidence(0, writable ? 3 : 2, $".spanEqual {width}"));
    queue.Add(new(method.FullName, proof, output), () => Console.WriteLine("PASS checked span comparison: " + name));
}
queue.Flush();

partial class Program
{
    delegate bool EqualBytes(ReadOnlySpan<byte> left, ReadOnlySpan<byte> right);

    static void RuntimeChecks(Type runtime)
    {
        var equal = runtime.GetMethod("Equal")!.CreateDelegate<EqualBytes>();
        var left = Enumerable.Range(0, 32).Select(index => (byte)index).ToArray();
        var right = left.ToArray();
        right[8] = 255;
        if (!equal(left.AsSpan(0, 8), right.AsSpan(0, 8)) || equal(left.AsSpan(0, 16), right.AsSpan(0, 16)) ||
            equal(left.AsSpan(0, 8), right.AsSpan(0, 16)) || !equal([], []) || equal(left.AsSpan(1, 6), right.AsSpan(2, 6)))
            throw new Exception("Runtime comparison differs from the modelled cases");
    }
}
