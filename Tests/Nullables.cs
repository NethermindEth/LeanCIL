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
#:include KernelComparisons.cs

using System.Reflection;
using Mono.Cecil;

// Integer and Boolean Nullable<T> members return what .NET returns, including the exception from an empty Value.
using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/Nullables");
Directory.CreateDirectory(root);
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.Nullables")!;

static string LeanValue(object value) => value switch
{
    bool x => $".scalar (.i32 {(x ? 1 : 0)})",
    sbyte x => $".scalar (.i32 {unchecked((uint)x)})",
    short x => $".scalar (.i32 {unchecked((uint)x)})",
    int x => $".scalar (.i32 {unchecked((uint)x)})",
    uint x => $".scalar (.i32 {x})",
    ulong x => $".scalar (.i64 {x})",
    _ => throw new InvalidOperationException("Unexpected value: " + value)
};

// A returned value, or the exception an empty Value throws.
static string Expected(MethodInfo method, object[] arguments)
{
    try { return $".ok [{LeanValue(method.Invoke(null, arguments)!)}]"; }
    catch (TargetInvocationException error) when (error.InnerException is InvalidOperationException)
    {
        return ".error (.thrown .invalidOperation)";
    }
}

static string Tuple(IEnumerable<string> sides) =>
    Balanced([.. sides.Select(side => $"({side})")], (left, right) => $"({left}, {right})");

var flags = new[] { false, true };
var fixtures = new (string Name, string Parameters, object[][] Inputs)[]
{
    ("Conditional", "System.Int32",
        [.. new[] { int.MinValue, 0, 3, 4, int.MaxValue }.Select(value => new object[] { value })]),
    ("Field", "System.UInt32,System.Boolean", [.. new[] { 0u, 1u, uint.MaxValue }.SelectMany(nonce =>
        flags.Select(set => new object[] { nonce, set }))]),
    ("InPlace", "System.UInt64", [.. new[] { 0UL, 1UL, ulong.MaxValue }.Select(value => new object[] { value })]),
    ("Uninitialized", "System.Int32,System.Boolean", [.. new[] { int.MinValue, -1, 0, int.MaxValue }.SelectMany(
        value => flags.Select(flag => new object[] { value, flag }))]),
    ("Empty", "System.Boolean,System.Int16", [.. flags.SelectMany(fill =>
        new short[] { short.MinValue, -1, 0, short.MaxValue }.Select(value => new object[] { fill, value }))]),
    ("Narrow", "System.Boolean,System.SByte,System.Boolean", [.. flags.SelectMany(flag =>
        new sbyte[] { sbyte.MinValue, -1, 0, sbyte.MaxValue }.SelectMany(value =>
            flags.Select(present => new object[] { flag, value, present })))])
};
var queue = new GeneratedQueue(verification, assembly);
var cases = 0;
foreach (var (name, parameters, inputs) in fixtures)
{
    var method = runtime.GetMethod(name)!;
    var claims = inputs.Select(arguments => (
        Left: $"((CIL.Safety.invoke Extracted.program 32 0 [{string.Join(", ", arguments.Select(LeanValue))}] " +
            "CIL.Safety.Memory.empty).map Prod.snd).mapError CIL.Safety.LocatedFault.fault",
        Right: Expected(method, arguments))).ToList();
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Comparisons.lean");
    File.WriteAllText(proof, $"""
        import Extracted
        import CIL.Safety.Execution
        namespace ExampleProof
        {ComparisonResults(claims)}

        /-- Each compiled method returns the result .NET returns, or faults with its exception. -/
        theorem correctness :
        {Tuple(claims.Select(claim => claim.Left))} =
        {Tuple(claims.Select(claim => claim.Right))} := results
        #print axioms correctness
        end ExampleProof

        """);
    var count = claims.Count;
    queue.Add(new($"Nullables::{name}({parameters})", proof, output), () =>
    {
        cases += count;
        Console.WriteLine($"PASS {name}: {count} runtime comparisons");
    });
}
queue.Flush();

// A native-integer element and a member without a model are rejected by name.
foreach (var name in new[] { "native", "renamed" })
{
    var output = Path.Combine(root, "Reject-" + name);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var body = module.GetType("Examples.Nullables").Methods.Single(candidate => candidate.Name == "InPlace").Body;
        var call = body.Instructions.Last(instruction => instruction.Operand is MethodReference
            { Name: "GetValueOrDefault" });
        var reference = (MethodReference)call.Operand;
        var owner = (GenericInstanceType)reference.DeclaringType;
        var element = name == "native" ? module.TypeSystem.IntPtr : owner.GenericArguments[0];
        var copy = new MethodReference(name == "renamed" ? "GetValueOrThrow" : reference.Name, reference.ReturnType,
            new GenericInstanceType(owner.ElementType) { GenericArguments = { element } }) { HasThis = true };
        call.Operand = copy;
        module.Write(dll);
    }
    var result = Execute(["dotnet", ExtractorPath, "extract", dll, "Examples.Nullables::InPlace(System.UInt64)",
        Path.Combine(output, "out")]);
    var expected = "Rejected external call: !0 System.Nullable`1<" +
        (name == "native" ? "System.IntPtr>::GetValueOrDefault()" : "System.UInt64>::GetValueOrThrow()");
    if (result.Code != 1 || !result.Output.Replace("\r\n", "\n").Contains(expected, StringComparison.Ordinal))
        throw new InvalidOperationException($"Incorrect nullable rejection: {name}\n{result.Output}");
    Console.WriteLine($"PASS nullable rejection: {name}");
}
Console.WriteLine($"PASS nullables: {cases} runtime comparisons");
