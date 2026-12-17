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

// Inline array structs read and write their elements as .NET does, and a malformed attribute is rejected.
using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/InlineArrays");
Directory.CreateDirectory(root);
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.InlineArrays")!;

static string LeanValue(object value) => value switch
{
    byte x => $".scalar (.i32 {x})",
    int x => $".scalar (.i32 {unchecked((uint)x)})",
    ulong x => $".scalar (.i64 {x})",
    _ => throw new InvalidOperationException("Unexpected value: " + value)
};

// A returned value, or the exception an index outside the array throws.
static string Expected(MethodInfo method, object[] arguments)
{
    try { return $".ok [{LeanValue(method.Invoke(null, arguments)!)}]"; }
    catch (TargetInvocationException error) when (error.InnerException is IndexOutOfRangeException)
    {
        return ".error (.thrown .indexOutOfRange)";
    }
}

static string Tuple(IEnumerable<string> sides) =>
    Balanced([.. sides.Select(side => $"({side})")], (left, right) => $"({left}, {right})");

var bytes = new object[] { (byte)0, (byte)1, (byte)127, (byte)255 };
var fixtures = new (string Name, string Parameters, object[][] Inputs)[]
{
    ("Ends", "System.Byte", [.. bytes.Select(value => new[] { value })]),
    ("Copied", "System.UInt64", [.. new ulong[] { 0, 1, 0x0123456789abcdef, ulong.MaxValue }
        .Select(value => new object[] { value })]),
    ("WordsSize", "", [[]]),
    ("At", "System.Byte,System.Int32", [.. bytes.SelectMany(value =>
        new[] { -1, 0, 5, 19, 20 }.Select(index => new[] { value, (object)index }))])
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
    queue.Add(new($"InlineArrays::{name}({parameters})", proof, output), () =>
    {
        cases += count;
        Console.WriteLine($"PASS {name}: {count} runtime comparisons");
    });
}
queue.Flush();

// The repeat count must be a positive int, and the struct must have exactly one instance field.
foreach (var (name, mutate, expected) in new (string, Action<ModuleDefinition, TypeDefinition>, string)[]
{
    ("length", (module, type) => type.CustomAttributes.Single().ConstructorArguments[0] =
        new CustomAttributeArgument(module.TypeSystem.Int32, 0),
        "Unsupported inline array attribute: Examples.Bytes20"),
    ("field", (module, type) => type.Fields.Add(new FieldDefinition("_extra", Mono.Cecil.FieldAttributes.Private,
        module.TypeSystem.Byte)), "Unsupported aggregate layout: Examples.Bytes20")
})
{
    var output = Path.Combine(root, "Reject-" + name);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        mutate(module, module.GetType("Examples.Bytes20"));
        module.Write(dll);
    }
    var result = Execute(["dotnet", ExtractorPath, "extract", dll, "Examples.InlineArrays::Ends(System.Byte)",
        Path.Combine(output, "out")]);
    if (result.Code != 1 || !result.Output.Replace("\r\n", "\n").Contains(expected, StringComparison.Ordinal))
        throw new InvalidOperationException($"Incorrect inline array rejection: {name}\n{result.Output}");
    Console.WriteLine($"PASS inline array rejection: {name}");
}
Console.WriteLine($"PASS inline arrays: {cases} runtime comparisons");
