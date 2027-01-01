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

using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;

// .NET decides which handler takes an overflow, a zero divisor or a null access, and the model must return the same
// number or leave the method with the fault of the same instruction.
using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/FaultHandlers");
Directory.CreateDirectory(root);
var queue = new GeneratedQueue(verification, assembly);
using var metadata = ModuleDefinition.ReadModule(assembly);
var methods = metadata.GetType("Examples.FaultHandlers").Methods;
var copyAssembly = CopyThroughNull();
var comparisons = 0;

(int, int)[] pairs = [(6, 2), (5, 0), (int.MinValue, -1), (int.MaxValue, 1), (0, 0)];
object[][] signedPairs = [.. pairs.Select(pair => new object[] { pair.Item1, pair.Item2 })];
foreach (var name in new[] { "Classify", "BaseClass", "Unrelated", "Cleaned" }) Compare(name, signedPairs);
Compare("Forwarded", [[7u, 4u], [7u, 0u]]);
Compare("Read", [[0UL, true], [0UL, false]]);
Compare("Magnitude", [[-7], [int.MinValue]]);
foreach (var name in new[] { "ReadField", "FieldAddress", "Clear", "ReadUnrelated" }) Compare(name, [[]]);
foreach (var name in new[] { "Write", "WriteField" }) Compare(name, [[7UL]]);
Compare("Clear", [[]], copyAssembly);
queue.Flush();
Console.WriteLine($"PASS fault handlers: {comparisons} runtime comparisons of catches, finally handlers and uncaught " +
    "faults");

void Compare(string name, object[][] inputs, string? copy = null)
{
    var image = copy ?? assembly;
    var method = Assembly.Load(File.ReadAllBytes(image)).GetType("Examples.FaultHandlers")!.GetMethod(name)!;
    var claims = inputs.Select(input => Claim(name, method, input)).ToList();
    if (name == "Classify") claims.AddRange(FaultClasses());
    var output = Path.Combine(root, copy is null ? name : "Copy");
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "BoundaryProof.lean");
    File.WriteAllText(proof, $"""
        import Extracted
        import Tests.Support
        namespace ExampleProof
        /-- Every outcome is the one .NET gave. -/
        theorem correctness :
          {string.Join(" \u2227\n  ", claims)} := by
          repeat' apply And.intro
          all_goals cil_kernel_rfl
        #print axioms correctness
        end ExampleProof

        """);
    comparisons += inputs.Length;
    var selector = methods.Single(candidate => candidate.Name == name).FullName;
    queue.Add(new(selector, proof, Path.Combine(output, "Verified"), Assembly: image),
        () => Console.WriteLine($"PASS {Path.GetFileName(output)}: {inputs.Length} runtime comparisons"));
}

string Claim(string name, MethodInfo method, object[] input)
{
    var arguments = string.Join(", ", method.GetParameters().Zip(input, (parameter, value) =>
        parameter.ParameterType.IsByRef ? "Tests.reference" : Scalar(value)));
    string outcome;
    try
    {
        outcome = $".ok [{Scalar(method.Invoke(null, input)!)}]";
    }
    catch (TargetInvocationException error)
    {
        // The first instruction that can raise the fault did so: a checked sum precedes each division it guards.
        var (fault, sites) = error.InnerException switch
        {
            OverflowException => (".arithmetic .overflow", new[] { Code.Add_Ovf, Code.Div }),
            DivideByZeroException => (".arithmetic .divideByZero", [Code.Div]),
            NullReferenceException => (".memory .nullDereference .null 8", [Code.Ldind_I8]),
            _ => throw new InvalidOperationException($"Unexpected exception from {name}", error)
        };
        var body = methods.Single(candidate => candidate.Name == name).Body.Instructions;
        var site = body.IndexOf(body.First(instruction => sites.Contains(instruction.OpCode.Code)));
        outcome = $".error \u27e80, {site}, {fault}\u27e9";
    }
    return $"(CIL.Safety.invoke Extracted.program 64 0 [{arguments}] Tests.caller).map Prod.snd = {outcome}";
}

static string Scalar(object value) => value switch
{
    bool flag => $".scalar (.i32 {(flag ? 1 : 0)})",
    int number => $".scalar (.i32 {(uint)number})",
    uint number => $".scalar (.i32 {number})",
    ulong number => $".scalar (.i64 {number})",
    _ => throw new InvalidOperationException($"Unsupported value {value}")
};

// The model's base lists and object size must be those of the classes .NET runs.
static IEnumerable<string> FaultClasses()
{
    const BindingFlags Declared = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic |
        BindingFlags.DeclaredOnly;
    foreach (var (model, exception) in new[]
    {
        ("overflow", typeof(OverflowException)),
        ("divideByZero", typeof(DivideByZeroException)),
        ("nullReference", typeof(NullReferenceException))
    })
    {
        var lineage = new List<string>();
        var fields = 0;
        for (var type = exception; type != typeof(object); type = type.BaseType!)
        {
            lineage.Add($".object \"{type.Assembly.FullName}\" \"{type.FullName}\"");
            fields += type.GetFields(Declared).Length;
        }
        yield return $"CIL.Safety.FaultException.{model}.type.lineage = [{string.Join(", ", lineage)}]";
        yield return $"CIL.Safety.faultExceptionSize = {fields} * CIL.objectFieldSlot";
    }
}

// C# has no typed copy between two null references, so the clearing example becomes one.
string CopyThroughNull()
{
    var folder = Path.Combine(root, "Copy");
    Directory.CreateDirectory(folder);
    var path = Path.Combine(folder, "Examples.dll");
    using var module = ModuleDefinition.ReadModule(assembly);
    var body = module.GetType("Examples.FaultHandlers").Methods.Single(method => method.Name == "Clear").Body;
    var clear = body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Initobj);
    var nullReference = (MethodReference)clear.Previous.Operand;
    body.GetILProcessor().InsertBefore(clear, Instruction.Create(OpCodes.Call, nullReference));
    clear.OpCode = OpCodes.Cpobj;
    module.Write(path);
    return path;
}
