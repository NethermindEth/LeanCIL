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
#:include RejectedEvidence.cs

using System.Reflection;
using Mono.Cecil;

using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/Lists");
Directory.CreateDirectory(root);
using var metadata = ModuleDefinition.ReadModule(assembly);
var methods = metadata.GetType("Examples.Lists").Methods.ToDictionary(method => method.Name);
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.Lists")!;
var cases = new ListCase[]
{
    new("AddAndRead", [5, 7, 1], 9),
    new("AddAndRead", [5, 7, 0], 7),
    new("AddAndRead", [5, 7, 2], null),
    new("AddAndRead", [5, 7, -1], null),
    new("Overwrite", [4, 1, 9], 19),
    new("Overwrite", [0, 0, -3], -28),
    new("Overwrite", [4, 2, 9], null),
    new("Overwrite", [-1, 0, 9], null),
    new("CountAfterClear", [3], 2),
    new("NarrowElements", [300], 44),
    new("MixedElements", [70000], 110464),
    new("MixedElements", [-5], 65523)
};
foreach (var sample in cases)
    HostAgrees(runtime.GetMethod(sample.Method)!, sample);
Console.WriteLine("PASS host List<T> results and ArgumentOutOfRangeException agree with the modelled cases");
var queue = new GeneratedQueue(verification, assembly);
foreach (var group in cases.GroupBy(sample => sample.Method))
{
    var output = Path.Combine(root, group.Key);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Proof.lean");
    var claims = group.Select(sample =>
        "((CIL.Safety.invoke Extracted.program 1000 0 [" +
        string.Join(", ", sample.Arguments.Select(argument => $".scalar (.i32 ({argument}))")) +
        "] CIL.Safety.Memory.empty).map Prod.snd).mapError (·.fault) = " +
        (sample.Result is { } result ? $".ok [.scalar (.i32 ({result}))]" : ".error (.thrown .argumentOutOfRange)"));
    File.WriteAllText(proof, $$"""
        import Extracted
        import CIL.Safety.Execution
        namespace ExampleProof
        /-- Each run returns the host's value or throws ArgumentOutOfRangeException as the host does. -/
        theorem correctness :
        {{string.Join(" ∧\n", claims)}} := by and_intros <;> rfl
        #print axioms correctness
        end ExampleProof
        """);
    queue.Add(new(methods[group.Key].FullName, proof, output),
        () => Console.WriteLine("PASS checked list model: " + group.Key));
}
queue.Flush();
foreach (var (name, diagnostic) in new[]
{
    ("ReferenceElements", "Rejected external call: System.Void System.Collections.Generic.List`1<System.String>::.ctor()"),
    ("InsertFront", "Unsupported virtual call: System.Void System.Collections.Generic.List`1<System.Int32>::Insert")
})
{
    var output = Path.Combine(root, "Rejected", name);
    Directory.CreateDirectory(output);
    var extracted = Path.Combine(output, "Extracted.lean");
    File.Delete(extracted);
    var rejected = Execute(Extract("extract", assembly, "Examples", methods[name].FullName, output));
    if (rejected.Code == 0 || File.Exists(extracted) ||
        !rejected.Stderr.Contains(diagnostic, StringComparison.Ordinal))
        throw new InvalidOperationException($"Expected rejection {diagnostic} in {name}. {rejected.Output}");
}
Console.WriteLine("PASS reference elements and unmodelled List<T> members rejected");

partial class Program
{
    /// <summary>A modelled run; a null result is an ArgumentOutOfRangeException.</summary>
    sealed record ListCase(string Method, int[] Arguments, int? Result);

    static void HostAgrees(MethodInfo method, ListCase sample)
    {
        object? returned;
        try
        {
            returned = method.Invoke(null, sample.Arguments.Cast<object?>().ToArray());
        }
        catch (TargetInvocationException exception) when (exception.InnerException is ArgumentOutOfRangeException)
        {
            if (sample.Result is null) return;
            throw;
        }
        if (sample.Result is null || Convert.ToInt32(returned) != sample.Result)
            throw new InvalidOperationException($"Host {sample.Method}({string.Join(", ", sample.Arguments)}) " +
                $"returned {returned}, expected {sample.Result?.ToString() ?? "ArgumentOutOfRangeException"}");
    }
}
