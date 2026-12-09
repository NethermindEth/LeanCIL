#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Reflection;
using Mono.Cecil;

// Int128 operators extracted from compiled C# and compared with the runtime that runs them, a universal
// exact-product contract, and rejection of calls that change the modelled signature.
using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/WideIntegers");
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.WideIntegers")!;

verification.Verify(assembly, "Examples", "WideIntegers::Product(long,long)", At("Examples/Proofs/Int128Product.lean"),
    Path.Combine(root, "Universal"));
Console.WriteLine("PASS universal exact Math.BigMul(long, long) contract");

long[] longs = [0, 1, -1, 2, -3, 1L << 62, long.MaxValue, long.MinValue];
Int128[] wides =
[
    0, 1, -1, long.MinValue, (Int128)1 << 64, ((Int128)1 << 64) - 1, Int128.MaxValue, Int128.MinValue,
    new Int128(0x0123456789abcdef, 0xfedcba9876543210)
];
int[] counts = [0, 1, 62, 63, 64, 65, 127, 128, 129, -1, int.MinValue];

string Lean(object value) => value switch
{
    int x => $".scalar (.i32 {unchecked((uint)x)})",
    long x => $".scalar (.i64 {unchecked((ulong)x)})",
    Int128 x => $".scalar (.v128 {(UInt128)x})",
    _ => throw new InvalidOperationException("Unexpected value: " + value)
};

IEnumerable<object[]> Grid(params object[][] axes) => axes.Aggregate((IEnumerable<object[]>)[[]],
    (rows, axis) => rows.SelectMany(row => axis.Select(value => row.Append(value).ToArray())));
string Parameters(MethodDefinition method) =>
    string.Join(",", method.Parameters.Select(parameter => parameter.ParameterType.FullName));
object[] Box<T>(T[] values) => values.Cast<object>().ToArray();

var cases = new (string Method, IEnumerable<object[]> Inputs)[]
{
    ("Product", Grid(Box(longs), Box(longs))),
    ("Add", Grid(Box(wides), Box(wides))),
    ("Subtract", Grid(Box(wides), Box(wides))),
    ("ShiftRight", Grid(Box(wides), Box(counts))),
    ("Truncate", Grid(Box(wides))),
    ("Explicit", Grid(Box(wides))),
    ("Widen", Grid(Box(longs))),
    ("Combine", Grid(Box(new[] { -3L, long.MaxValue }), Box(new[] { long.MinValue, 1L << 62 }), Box(new[] { -1L, 2L }),
        Box(new[] { long.MaxValue, long.MinValue }), Box(new[] { 0, 62, 64, 127 })))
};
var total = 0;
foreach (var (name, inputs) in cases)
{
    var method = runtime.GetMethod(name)!;
    var claims = inputs.Select(arguments =>
        $"(CIL.Safety.invoke Extracted.program 32 0 [{string.Join(", ", arguments.Select(Lean))}] " +
        $"CIL.Safety.Memory.empty).map Prod.snd = .ok [{Lean(method.Invoke(null, arguments)!)}]").ToList();
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Proof.lean");
    File.WriteAllText(proof, "import Extracted\nnamespace ExampleProof\n" +
        "/-- Each compiled call returns the value the runtime returns. -/\n" +
        "theorem correctness :\n" + string.Join(" ∧\n", claims) + " := by\n  exact ⟨" +
        string.Join(", ", claims.Select(_ => "by rfl")) + "⟩\n#print axioms correctness\nend ExampleProof\n");
    var parameters = string.Join(",", method.GetParameters().Select(parameter => parameter.ParameterType.FullName));
    verification.Verify(assembly, "Examples", $"WideIntegers::{name}({parameters})", proof, output);
    total += claims.Count;
    Console.WriteLine($"PASS {name}: {claims.Count} runtime comparisons");
}

// Each mutation leaves a call the runtime does not declare, or one outside the exact runtime assembly.
foreach (var (mutation, fixture) in new[]
{
    ("return", "Add"), ("parameter", "ShiftRight"), ("instance", "Subtract"), ("scope", "Add"), ("version", "Explicit"),
    ("unsigned", "Product"), ("argument", "Truncate")
})
{
    var rejected = Path.Combine(root, "Reject-" + mutation);
    Directory.CreateDirectory(rejected);
    var dll = Path.Combine(rejected, "Examples.dll");
    string selector;
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var method = module.GetType("Examples.WideIntegers").Methods.Single(m => m.Name == fixture);
        selector = $"WideIntegers::{fixture}({Parameters(method)})";
        var call = (MethodReference)method.Body.Instructions.Single(i => i.Operand is MethodReference).Operand;
        switch (mutation)
        {
            case "return": call.ReturnType = module.TypeSystem.Int64; break;
            case "parameter": call.Parameters[1].ParameterType = module.TypeSystem.Int64; break;
            case "instance": call.HasThis = true; break;
            case "scope": call.DeclaringType.Scope = module; break;
            case "version": ((AssemblyNameReference)call.DeclaringType.Scope).Version = new Version(9, 0, 0, 0); break;
            case "unsigned": call.Parameters[0].ParameterType = module.TypeSystem.UInt64; break;
            case "argument": ((GenericInstanceMethod)call).GenericArguments[0] = module.TypeSystem.Int64; break;
        }
        module.Write(dll);
    }
    var result = Execute(Extract("extract", dll, "Examples", selector, rejected));
    if (result.Code == 0 || File.Exists(Path.Combine(rejected, "Extracted.lean")))
        throw new Exception("Int128 mutation accepted: " + mutation);
    Console.WriteLine("PASS Int128 rejection: " + mutation);
}

// Int128 has no layout, and only the listed members have models.
using (var module = ModuleDefinition.ReadModule(assembly))
foreach (var method in module.GetType("Examples.WideIntegerRejections").Methods.Where(m => !m.IsConstructor))
{
    var rejected = Path.Combine(root, "Unsupported-" + method.Name);
    Directory.CreateDirectory(rejected);
    var selector = $"WideIntegerRejections::{method.Name}({Parameters(method)})";
    var result = Execute(Extract("extract", assembly, "Examples", selector, rejected));
    if (result.Code == 0 || File.Exists(Path.Combine(rejected, "Extracted.lean")))
        throw new Exception("Unsupported Int128 use accepted: " + method.Name);
    Console.WriteLine("PASS unsupported Int128 use rejected: " + method.Name);
}

Console.WriteLine($"Int128 operators passed: {total} runtime comparisons, the universal product contract and seven " +
    "invalid calls rejected.");
