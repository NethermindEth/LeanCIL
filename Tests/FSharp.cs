#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ../scripts/Checking/BatchVerification.cs
#:include ContractVariants.cs

using System.Reflection;
using System.Runtime.Loader;

using var verification = new Program();
var assembly = At("Examples/FSharp/bin/Examples.FSharp.dll");
var root = At("artifacts/FSharp");
Directory.CreateDirectory(root);
var queue = new GeneratedQueue(verification, assembly, "Examples.FSharp");

// Resolve the example's pinned F# runtime when invoking compiled functions.
AssemblyLoadContext.Default.Resolving += (_, name) => name.Name == "FSharp.Core"
    ? AssemblyLoadContext.Default.LoadFromAssemblyPath(At("Examples/FSharp/bin/FSharp.Core.dll")) : null;
var runtime = Assembly.Load(File.ReadAllBytes(assembly));
var arithmetic = runtime.GetType("Examples.FSharp.Arithmetic")!;
ulong[] boundaries = [0, 1, 2, 127, 128, 255, 65535, uint.MaxValue, 1UL << 32, long.MaxValue, 1UL << 63, ulong.MaxValue];
var cases = 0;

// Compare the same compiled assembly against the checked CIL interpreter.
foreach (var name in new[] { "Add", "Minimum", "Calls", "Mutate", "Store" })
{
    var method = arithmetic.GetMethod(name)!;
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var claims = new List<string>();
    foreach (var x in boundaries)
    foreach (var y in name is "Add" or "Minimum" ? boundaries : new ulong[] { 0 })
    {
        object[] inputs = name switch
        {
            "Add" or "Minimum" => [x, y],
            "Store" => [0UL, x],
            _ => [x]
        };
        var expected = (ulong)method.Invoke(null, inputs)!;
        if (name == "Store" && (ulong)inputs[0] != expected)
            throw new InvalidOperationException("F# store did not update its caller");
        var values = name switch
        {
            "Add" or "Minimum" => $".scalar (.i64 {x}), .scalar (.i64 {y})",
            "Store" => $"Tests.reference, .scalar (.i64 {x})",
            _ => $".scalar (.i64 {x})"
        };
        claims.Add($"(CIL.Safety.invoke Extracted.program 64 0 [{values}] {(name == "Store" ? "Tests.caller" : "CIL.Safety.Memory.empty")}).map Prod.snd = .ok [.scalar (.i64 {expected})]");
    }
    var proof = Path.Combine(output, "BoundaryProof.lean");
    File.WriteAllText(proof, "import Extracted\nimport Tests.Support\nset_option maxRecDepth 8192\n" +
        "namespace ExampleProof\ntheorem correctness :\n" + string.Join(" ∧\n", claims) + " := by\n  exact ⟨" +
        string.Join(", ", claims.Select(_ => "rfl")) + "⟩\nend ExampleProof\n");
    var parameters = name switch
    {
        "Add" or "Minimum" => "ulong,ulong", "Store" => "ulong&,ulong", _ => "ulong"
    };
    queue.Add(new($"Arithmetic::{name}({parameters})", proof, output), () =>
    {
        var extracted = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
        // A compiled call's target is the direct link at its pc.
        if (name is "Calls" or "Mutate" && !extracted.Contains(" : Link := .direct ", StringComparison.Ordinal))
            throw new InvalidOperationException($"{name} no longer exercises compiled method calls");
        if (name == "Mutate" && !extracted.Contains(": Link := .aggregate "))
            throw new InvalidOperationException("Mutate no longer exercises struct construction");
        cases += claims.Count;
        Console.WriteLine($"PASS F# {name}: {claims.Count} runtime comparisons");
    });
}

// The same language-independent contracts apply to C# and F# assemblies.
foreach (var (selector, contract, name) in new[]
{
    ("Arithmetic::Add(ulong,ulong)", "Add", "UniversalAddition"),
    ("Arithmetic::Store(ulong&,ulong)", "InstanceWriteRead", "UniversalStore"),
    ("Arithmetic::Construct(ulong)", "ConstructorValue", "UniversalConstructor")
})
    queue.Add(new(selector, At($"Examples/Proofs/{contract}.lean"), Path.Combine(root, name)),
        () => Console.WriteLine($"PASS F# {name}: unchanged contract"));

queue.Flush();

verification.VerifyContractVariant(assembly, "Examples.FSharp", "Arithmetic::Add(ulong,ulong)",
    Path.Combine(root, "AdditionContract"), assembly, "Arithmetic::WrongAdd(ulong,ulong)",
    Path.Combine(root, "WrongAddition"), """
    /-- Addition returns the wrapping sum and preserves caller memory. -/
    def addition : MethodContract (W64 × W64) W64 where
      args input := [.scalar (.i64 input.1), .scalar (.i64 input.2)]
      results value := [.scalar (.i64 value)]
      pre _ _ := True
      footprint _ := []
      post input initial final value := final = initial.enterActivation ∧ value = input.1 + input.2
    """, """
    /-- The compiled F# addition meets the contract for every pair of words. -/
    theorem correctness : addition.Holds Extracted.program 0 := by
      rintro ⟨left, right⟩ memory -
      exact MethodContract.Holds.intro memory.enterActivation (left + right) ⟨4, rfl⟩
        (Confined.enterActivation _ _) ⟨rfl, rfl⟩
    """, """
    /-- Subtraction at (0, 1) returns the largest word. The addition contract requires one. -/
    theorem correctness : addition.Refuted Extracted.program 0 :=
      .of_return (input := (0, 1)) (initial := Memory.empty) trivial
        (rfl : invoke Extracted.program 4 0 (addition.args (0, 1)) Memory.empty = .ok _)
        (by rintro ⟨-, value, encoded, -, rfl⟩; revert encoded; decide)
    """);

var rejectedOutput = Path.Combine(root, "UnsupportedList");
var rejected = Execute(Extract("extract", assembly, "Examples.FSharp", "Arithmetic::UnsupportedList(ulong)", rejectedOutput));
if (rejected.Code == 0 || !rejected.Output.Contains("Unsupported type") ||
    File.Exists(Path.Combine(rejectedOutput, "Extracted.lean")))
    throw new InvalidOperationException("Incorrect F# list rejection: " + rejected.Output);

Console.WriteLine($"PASS {cases} F# runtime comparisons, three universal contracts, incorrect addition and unsupported list rejection");
