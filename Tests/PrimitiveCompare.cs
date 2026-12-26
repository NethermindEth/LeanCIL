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
using Mono.Cecil.Cil;

// Each compiled CompareTo returns what .NET returns, and a forged overload is rejected by name.
using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/PrimitiveCompare");
Directory.CreateDirectory(root);
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.PrimitiveComparisons")!;
ulong[] patterns = [0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, uint.MaxValue,
    long.MaxValue, 1UL << 63, ulong.MaxValue];

static object Value(Type type, ulong bits) => type switch
{
    _ when type == typeof(byte) => unchecked((byte)bits),
    _ when type == typeof(sbyte) => unchecked((sbyte)bits),
    _ when type == typeof(short) => unchecked((short)bits),
    _ when type == typeof(ushort) => unchecked((ushort)bits),
    _ when type == typeof(int) => unchecked((int)bits),
    _ when type == typeof(uint) => unchecked((uint)bits),
    _ when type == typeof(long) => unchecked((long)bits),
    _ when type == typeof(ulong) => bits,
    _ => throw new InvalidOperationException("Unexpected fixture type: " + type)
};

static string Tuple(IEnumerable<string> sides) =>
    Balanced([.. sides.Select(side => $"({side})")], (left, right) => $"({left}, {right})");

static string LeanValue(object value) => value switch
{
    byte x => $".scalar (.i32 {x})",
    sbyte x => $".scalar (.i32 {unchecked((uint)x)})",
    short x => $".scalar (.i32 {unchecked((uint)x)})",
    ushort x => $".scalar (.i32 {x})",
    int x => $".scalar (.i32 {unchecked((uint)x)})",
    uint x => $".scalar (.i32 {x})",
    long x => $".scalar (.i64 {unchecked((ulong)x)})",
    ulong x => $".scalar (.i64 {x})",
    _ => throw new InvalidOperationException("Unexpected value: " + value)
};

var queue = new GeneratedQueue(verification, assembly);
var cases = 0;
// Bytes takes references; BytesOf passes it the addresses of its own arguments.
foreach (var method in runtime.GetMethods(BindingFlags.Public | BindingFlags.Static).Where(m => m.Name != "Bytes"))
{
    var type = method.GetParameters()[0].ParameterType;
    var values = patterns.Select(bits => Value(type, bits)).Distinct().ToArray();
    var claims = new List<(string Left, string Right)>();
    foreach (var left in values)
    foreach (var right in values)
        claims.Add(($"(CIL.Safety.invoke Extracted.program 16 0 [{LeanValue(left)}, {LeanValue(right)}] " +
            "CIL.Safety.Memory.empty).map Prod.snd", $".ok [{LeanValue(method.Invoke(null, [left, right])!)}]"));
    var output = Path.Combine(root, method.Name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Comparisons.lean");
    File.WriteAllText(proof, $"""
        import Extracted
        import CIL.Safety.Execution
        namespace ExampleProof
        {ComparisonResults(claims)}

        /-- Each compiled comparison returns the result .NET returns. -/
        theorem correctness :
        {Tuple(claims.Select(claim => claim.Left))} =
        {Tuple(claims.Select(claim => claim.Right))} := results
        #print axioms correctness
        end ExampleProof

        """);
    var count = claims.Count;
    queue.Add(new($"PrimitiveComparisons::{method.Name}({type.FullName},{type.FullName})", proof, output), () =>
    {
        cases += count;
        Console.WriteLine($"PASS {method.Name}: {count} runtime comparisons");
    });
}
queue.Flush();

// CompareTo(object) is a different member, and a native integer's CompareTo is not modelled.
foreach (var (name, rewrite, expected) in
    new (string, Func<ModuleDefinition, MethodReference, MethodReference>, string)[]
{
    ("object", (module, call) => Overload(call, call.DeclaringType, module.TypeSystem.Object),
        "System.Int32 System.Int32::CompareTo(System.Object)"),
    ("native", (module, call) => Overload(call, module.TypeSystem.IntPtr, module.TypeSystem.IntPtr),
        "System.Int32 System.IntPtr::CompareTo(System.IntPtr)")
})
{
    var output = Path.Combine(root, "Reject-" + name);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var body = module.GetType("Examples.PrimitiveComparisons").Methods.Single(m => m.Name == "Ints").Body;
        var call = body.Instructions.Single(instruction => instruction.OpCode == OpCodes.Call);
        call.Operand = rewrite(module, (MethodReference)call.Operand);
        module.Write(dll);
    }
    var result = Execute(["dotnet", ExtractorPath, "extract", dll,
        "Examples.PrimitiveComparisons::Ints(System.Int32,System.Int32)", Path.Combine(output, "out")]);
    if (result.Code != 1 || !result.Output.Replace("\r\n", "\n").Contains(expected, StringComparison.Ordinal))
        throw new InvalidOperationException($"Incorrect CompareTo rejection: {name}\n{result.Output}");
    Console.WriteLine($"PASS CompareTo rejection: {name}");
}
Console.WriteLine($"PASS primitive CompareTo: {cases} runtime comparisons");

// The same member name on another owner or parameter type.
static MethodReference Overload(MethodReference call, TypeReference owner, TypeReference parameter)
{
    var overload = new MethodReference("CompareTo", call.ReturnType, owner) { HasThis = true };
    overload.Parameters.Add(new ParameterDefinition(parameter));
    return overload;
}
