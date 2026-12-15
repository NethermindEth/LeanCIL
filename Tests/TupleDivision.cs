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
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics.X86;
using Mono.Cecil;
using Mono.Cecil.Cil;

using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/TupleDivision");
Directory.CreateDirectory(root);
const string profile = "x64-v3";
string Selector(string name) => $"TupleDivision::{name}(ulong,ulong,ulong)";

// ValueTuple`2 is auto layout: equal widths keep declaration order, mixed widths are reordered.
static long Offset<A, B>(bool second)
{
    var tuple = default(ValueTuple<A, B>);
    ref var start = ref Unsafe.As<ValueTuple<A, B>, byte>(ref tuple);
    return second ? Unsafe.ByteOffset(ref start, ref Unsafe.As<B, byte>(ref tuple.Item2))
        : Unsafe.ByteOffset(ref start, ref Unsafe.As<A, byte>(ref tuple.Item1));
}
if (typeof(ValueTuple<,>).IsAutoLayout != true || Unsafe.SizeOf<(ulong, ulong)>() != 16 ||
    Offset<ulong, ulong>(false) != 0 || Offset<ulong, ulong>(true) != 8 || Offset<uint, ulong>(false) != 8 || Offset<uint, ulong>(true) != 0)
    throw new InvalidOperationException("Runtime ValueTuple layout differs from the admitted auto-layout rule");
Console.WriteLine("PASS runtime ValueTuple<ulong, ulong> offsets 0 and 8; (uint, ulong) is reordered");

var hardware = X86Base.X64.IsSupported;
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType("Examples.TupleDivision")!;
if (!hardware) Console.WriteLine("SKIP hardware comparison: X86Base.X64 is unsupported on this machine; using the UInt128 oracle only");

// The oracle is exact 128-by-64 division; the hardware result must agree with it.
static (ulong Quotient, ulong Remainder)? Oracle(ulong lower, ulong upper, ulong divisor)
{
    if (divisor == 0 || upper >= divisor) return null;
    var dividend = ((UInt128)upper << 64) | lower;
    return ((ulong)(dividend / divisor), (ulong)(dividend % divisor));
}
static string Bytes(ulong quotient, ulong remainder) =>
    "[" + string.Join(", ", BitConverter.GetBytes(quotient).Concat(BitConverter.GetBytes(remainder))) + "]";

ulong[] lowers = [0, 1, 1UL << 63, ulong.MaxValue];
ulong[] uppers = [0, 1, 1UL << 63, ulong.MaxValue - 1, ulong.MaxValue];
ulong[] divisors = [0, 1, 3, 1UL << 63, ulong.MaxValue];
var methods = new (string Name, Func<ulong, ulong, string> Result)[]
{
    ("Quotient", (q, r) => $".scalar (.i64 {q})"),
    ("Remainder", (q, r) => $".scalar (.i64 {r})"),
    ("Deconstruct", (q, r) => $".scalar (.i64 {q ^ r})"),
    ("Local", (q, r) => $".scalar (.i64 {unchecked(q - r)})"),
    ("Pair", (q, r) => $".scalar (.aggregate {Bytes(q, r)})")
};
// A failed attempt to prove the quotient contract also needs a checked counterexample for the compiled method.
GeneratedVerification WrongQuotientRefutation(string method, string selector, int bits, int[] inputs, string expected)
{
    var output = Path.Combine(root, method + "Refutation");
    Directory.CreateDirectory(output);
    var path = Path.Combine(output, "Refutation.lean");
    var stack = string.Join(", ", inputs.Select(value => $".scalar (.i{bits} {value})"));
    File.WriteAllText(path, $$"""
        import Extracted
        import Tests.Support
        namespace ExampleProof
        open CIL CIL.Safety
        private def arguments : List CIL.Safety.Value := [{{stack}}]
        /-- Seven divided by three returns the remainder one, contradicting the quotient postcondition. -/
        theorem correctness : ¬ ∃ q : W{{bits}},
            (invoke Extracted.program 8 0 arguments Memory.empty).map Prod.snd = .ok [.scalar (.i{{bits}} q)] ∧
            {{expected}} := by
          have ran : (invoke Extracted.program 8 0 arguments Memory.empty).map Prod.snd =
              .ok [.scalar (.i{{bits}} 1)] := by cil_kernel_rfl
          rintro ⟨q, returned, quotient⟩
          rw [ran] at returned
          simp at returned
          subst q
          revert quotient
          decide
        #print axioms correctness
        end ExampleProof
        """);
    return new GeneratedVerification(selector, path, output);
}

var requests = new List<GeneratedVerification>
{
    WrongQuotientRefutation("WrongQuotient", Selector("WrongQuotient"), 64, [7, 0, 3], "q.toNat = 7 / 3")
};
var cases = 0;
foreach (var (name, result) in methods)
{
    var method = runtime.GetMethod(name)!;
    var claims = new List<(string Left, string Right)>();
    foreach (var lower in lowers)
    foreach (var upper in uppers)
    foreach (var divisor in divisors)
    {
        var expected = Oracle(lower, upper, divisor);
        if (hardware)
        {
            object? actual;
            try { actual = method.Invoke(null, [lower, upper, divisor]); }
            catch (TargetInvocationException error) when (error.InnerException is DivideByZeroException or OverflowException)
            {
                if (expected is not null || (divisor == 0) != error.InnerException is DivideByZeroException)
                    throw new InvalidOperationException($"Unexpected hardware fault for {name}({lower}, {upper}, {divisor})");
                actual = null;
            }
            var oracle = expected is not { } pair ? null : name switch
            {
                "Quotient" => pair.Quotient, "Remainder" => pair.Remainder, "Deconstruct" => pair.Quotient ^ pair.Remainder,
                "Local" => unchecked(pair.Quotient - pair.Remainder), _ => (object)pair
            };
            if (!Equals(actual, oracle)) throw new InvalidOperationException($"Hardware result differs for {name}({lower}, {upper}, {divisor})");
            if (actual is ValueTuple<ulong, ulong> tuple && Bytes(tuple.Item1, tuple.Item2) !=
                "[" + string.Join(", ", MemoryMarshal.AsBytes(MemoryMarshal.CreateReadOnlySpan(ref tuple, 1)).ToArray()) + "]")
                throw new InvalidOperationException("Runtime tuple bytes differ from Item1 at 0 and Item2 at 8");
        }
        var outcome = expected is { } value ? $".ok [{result(value.Quotient, value.Remainder)}]"
            : $".error ⟨0, 3, .arithmetic .{(divisor == 0 ? "divideByZero" : "overflow")}⟩";
        claims.Add(($"(CIL.Safety.invoke Extracted.program 16 0 [.scalar (.i64 {lower}), .scalar (.i64 {upper}), " +
            $".scalar (.i64 {divisor})] CIL.Safety.Memory.empty).map Prod.snd", outcome));
    }
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "BoundaryProof.lean");
    File.WriteAllText(proof, BoundaryProof(claims));
    requests.Add(new GeneratedVerification(Selector(name), proof, output));
    cases += claims.Count;
}
verification.VerifyGeneratedBatch(assembly, "Examples", requests, profile);
Console.WriteLine($"PASS {cases} DivRem tuple comparisons over five Item1/Item2 read shapes" + (hardware ? " against hardware" : ""));

var contract = At("Examples/Proofs/DivRemQuotient.lean");
verification.Verify(assembly, "Examples", Selector("Quotient"), contract, Path.Combine(root, "Universal"), profile);
verification.Verify(assembly, "Examples", Selector("Quotient"), contract, Path.Combine(root, "Universal"), profile, check: true);
Console.WriteLine("PASS universal DivRem quotient and divide-error fault contract");
var wrongOutput = Path.Combine(root, "WrongQuotient");
var rejected = false;
try
{
    verification.Verify(assembly, "Examples", Selector("WrongQuotient"), contract, wrongOutput, profile);
}
catch (InvalidOperationException error) when (error.Message.Contains("Proof.lean") && error.Message.Contains("error:"))
{
    rejected = true;
}
if (!rejected || File.Exists(Path.Combine(wrongOutput, "verified.json")))
    throw new InvalidOperationException("Remainder implementation accepted as the quotient");
Console.WriteLine("PASS remainder implementation rejected by the quotient contract");

// A forged call, scope or tuple layout must never reach the model.
foreach (var (mutation, method, marker) in new[]
{
    ("scalar", "Quotient", "Reachable intrinsic lacks X86Base64"),
    ("scope", "Quotient", "Unresolved call"),
    ("version", "Quotient", "Unsupported runtime assembly scope"),
    ("signed", "Quotient", "External managed dependency"),
    ("return", "Quotient", "Rejected external call"),
    ("mixed", "Local", "auto layout reorders fields of different widths"),
    ("tuple-version", "Local", "Unsupported type"),
    ("field", "Quotient", "Unresolved aggregate field")
})
{
    var output = Path.Combine(root, "Reject-" + mutation);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var body = module.GetType("Examples.TupleDivision").Methods.Single(m => m.Name == method).Body;
        var call = (MethodReference)body.Instructions.Single(i => i.Operand is MethodReference { Name: "DivRem" }).Operand;
        GenericInstanceType Tuple(TypeReference first, TypeReference second)
        {
            var tuple = new GenericInstanceType(((GenericInstanceType)call.ReturnType).ElementType);
            tuple.GenericArguments.Add(first);
            tuple.GenericArguments.Add(second);
            return tuple;
        }
        switch (mutation)
        {
            case "scope": call.DeclaringType.DeclaringType.Scope = module; break;
            case "version": ((AssemblyNameReference)call.DeclaringType.DeclaringType.Scope).Version = new Version(12, 0, 0, 0); break;
            case "signed":
                call.Parameters[1].ParameterType = module.TypeSystem.Int64;
                call.Parameters[2].ParameterType = module.TypeSystem.Int64;
                call.ReturnType = Tuple(module.TypeSystem.Int64, module.TypeSystem.Int64);
                break;
            case "return": call.ReturnType = Tuple(module.TypeSystem.UInt64, module.TypeSystem.Int64); break;
            case "mixed": body.Variables[0].VariableType = Tuple(module.TypeSystem.UInt32, module.TypeSystem.UInt64); break;
            case "tuple-version":
                var forged = new AssemblyNameReference("System.Runtime", new Version(12, 0, 0, 0)) { PublicKeyToken = [0xb0, 0x3f, 0x5f, 0x7f, 0x11, 0xd5, 0x0a, 0x3a] };
                module.AssemblyReferences.Add(forged);
                ((GenericInstanceType)body.Variables[0].VariableType).ElementType.Scope = forged;
                break;
            case "field":
                var load = body.Instructions.Single(i => i.OpCode.Code == Code.Ldfld);
                var original = (FieldReference)load.Operand;
                load.Operand = new FieldReference("Item3", original.FieldType, original.DeclaringType);
                break;
        }
        module.Write(dll);
    }
    var result = Execute(Extract("extract", mutation == "scalar" ? assembly : dll, "Examples", Selector(method), output,
        mutation == "scalar" ? "scalar" : profile));
    if (result.Code == 0 || File.Exists(Path.Combine(output, "Extracted.lean")) || !result.Output.Contains(marker))
        throw new InvalidOperationException("Incorrect DivRem rejection: " + mutation + "\n" + result.Output);
    Console.WriteLine("PASS rejection: " + mutation);
}

// Portable Math.DivRem: every tuple overload, its narrow field read, the out overloads and a
// universal int quotient contract, each compared with the runtime including its exceptions.
static long Width<T>() => Unsafe.SizeOf<T>();
foreach (var (pair, width) in new (Func<bool, long>, long)[]
{
    (second => Offset<sbyte, sbyte>(second), Width<sbyte>()), (second => Offset<short, short>(second), Width<short>()),
    (second => Offset<int, int>(second), Width<int>()), (second => Offset<nint, nint>(second), Width<nint>())
})
    if (pair(false) != 0 || pair(true) != width)
        throw new InvalidOperationException("Runtime equal-width ValueTuple places Item2 away from the element width");
Console.WriteLine("PASS runtime equal-width ValueTuple offsets 0 and the element width for 1, 2, 4 and 8 bytes");

static byte[] RuntimeBytes<T>(T value) where T : struct =>
    MemoryMarshal.AsBytes(MemoryMarshal.CreateReadOnlySpan(ref value, 1)).ToArray();
var runtimeBytes = ((Func<(int, int), byte[]>)RuntimeBytes).Method.GetGenericMethodDefinition();
string StackArgument(object value) => value switch
{
    sbyte x => $".scalar (.i32 {unchecked((uint)x)})", byte x => $".scalar (.i32 {x})",
    short x => $".scalar (.i32 {unchecked((uint)x)})", ushort x => $".scalar (.i32 {x})",
    int x => $".scalar (.i32 {unchecked((uint)x)})", uint x => $".scalar (.i32 {x})",
    long x => $".scalar (.i64 {unchecked((ulong)x)})", ulong x => $".scalar (.i64 {x})",
    nint x => $".scalar (.i64 {unchecked((ulong)x)})", nuint x => $".scalar (.i64 {(ulong)x})",
    _ => throw new InvalidOperationException("Unexpected DivRem operand: " + value)
};
string? Fault(Exception error) => error switch
{
    DivideByZeroException => "divideByZero", OverflowException => "overflow", _ => null
};
// Runtime result or exception; any other exception is a fixture failure.
(object? Value, string? Fault) Observe(MethodInfo method, object?[] inputs)
{
    try { return (method.Invoke(null, inputs), null); }
    catch (TargetInvocationException error) when (Fault(error.InnerException!) is { } fault) { return (null, fault); }
}
var operands = new Dictionary<Type, object[]>
{
    [typeof(sbyte)] = new object[]
        { sbyte.MinValue, (sbyte)-127, (sbyte)-7, (sbyte)-1, (sbyte)0, (sbyte)1, (sbyte)2, sbyte.MaxValue },
    [typeof(byte)] = new object[] { (byte)0, (byte)1, (byte)2, (byte)7, (byte)128, byte.MaxValue },
    [typeof(short)] = new object[]
        { short.MinValue, (short)-300, (short)-1, (short)0, (short)1, (short)3, short.MaxValue },
    [typeof(ushort)] = new object[] { (ushort)0, (ushort)1, (ushort)3, (ushort)40000, ushort.MaxValue },
    [typeof(int)] = new object[] { int.MinValue, -7, -1, 0, 1, 3, int.MaxValue },
    [typeof(uint)] = new object[] { 0u, 1u, 3u, 0x80000000u, uint.MaxValue },
    [typeof(long)] = new object[] { long.MinValue, -7L, -1L, 0L, 1L, 3L, long.MaxValue },
    [typeof(ulong)] = new object[] { 0UL, 1UL, 3UL, 1UL << 63, ulong.MaxValue },
    [typeof(nint)] = new object[] { nint.MinValue, (nint)(-7), (nint)(-1), (nint)0, (nint)1, (nint)3, nint.MaxValue },
    [typeof(nuint)] = new object[] { (nuint)0, (nuint)1, (nuint)3, (nuint)(1UL << 63), nuint.MaxValue }
};
// Each case projects its equation from one kernel evaluation and `correctness` keeps its statement.
string BoundaryProof(IReadOnlyList<(string Left, string Right)> claims)
{
    var statement = Balanced([.. claims.Select(claim => $"{claim.Left} = {claim.Right}")],
        (left, right) => $"({left} ∧ {right})");
    string[] cases = [.. claims.Select((_, index) => $"case{index}")];
    var projections = claims.Select((claim, index) =>
        $"theorem case{index} : {claim.Left} = {claim.Right} := {Projection("results", claims.Count, index)}");
    return $$"""
        import Extracted
        import Tests.Support
        namespace ExampleProof
        def memory : CIL.Safety.Memory := { Tests.caller with cells := fun _ _ => .mk 93 false }
        {{ComparisonResults(claims)}}
        {{string.Join("\n", projections)}}
        #print axioms [{{string.Join(", ", cases)}}]
        theorem correctness :
        {{statement}} :=
        {{Balanced(cases, (left, right) => $"⟨{left}, {right}⟩")}}
        #print axioms correctness
        end ExampleProof
        """;
}
var mathRequests = new List<GeneratedVerification>
{
    WrongQuotientRefutation("MathWrongQuotient", "TupleDivision::MathWrongQuotient(int,int)", 32,
        [7, 3], "q.toInt = (7 : Int).tdiv 3")
};
var mathCases = 0;
var faultKinds = new SortedSet<string>(StringComparer.Ordinal);
void AddBoundary(string name, string selector, List<(string Left, string Right)> claims)
{
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "BoundaryProof.lean");
    File.WriteAllText(proof, BoundaryProof(claims));
    mathRequests.Add(new GeneratedVerification(selector, proof, output));
    mathCases += claims.Count;
}
string LeanType(Type type) => type == typeof(sbyte) ? "sbyte" : type == typeof(byte) ? "byte" :
    type == typeof(short) ? "short" : type == typeof(ushort) ? "ushort" : type == typeof(int) ? "int" :
    type == typeof(uint) ? "uint" : type == typeof(long) ? "long" : type == typeof(ulong) ? "ulong" :
    type == typeof(nint) ? "nint" : "nuint";
foreach (var method in runtime.GetMethods(BindingFlags.Public | BindingFlags.Static)
    .Where(m => m.Name.StartsWith("Math", StringComparison.Ordinal) && m.ReturnType.IsGenericType))
{
    var type = method.GetParameters()[0].ParameterType;
    var direct = typeof(Math).GetMethod("DivRem", [type, type])!;
    var claims = new List<(string Left, string Right)>();
    foreach (var left in operands[type])
    foreach (var right in operands[type])
    {
        var (value, fault) = Observe(method, [left, right]);
        var (directValue, directFault) = Observe(direct, [left, right]);
        if (!Equals(value, directValue) || fault != directFault)
            throw new InvalidOperationException($"Wrapper differs from Math.DivRem for {method.Name}({left}, {right})");
        var arguments = $"[{StackArgument(left)}, {StackArgument(right)}]";
        string outcome;
        if (fault is not null)
        {
            faultKinds.Add($"{LeanType(type)} {fault}");
            outcome = $".error ⟨0, 2, .arithmetic .{fault}⟩";
        }
        else
        {
            var bytes = (byte[])runtimeBytes.MakeGenericMethod(method.ReturnType).Invoke(null, [value])!;
            outcome = $".ok [.scalar (.aggregate [{string.Join(", ", bytes)}])]";
        }
        claims.Add(($"(CIL.Safety.invoke Extracted.program 8 0 {arguments} CIL.Safety.Memory.empty).map Prod.snd",
            outcome));
    }
    AddBoundary(method.Name, $"TupleDivision::{method.Name}({LeanType(type)},{LeanType(type)})", claims);
}
// The narrow Remainder field is read back sign-extended, with the wrapped sbyte.MinValue / -1 quotient.
{
    var method = runtime.GetMethod("MathSByteRemainder")!;
    var claims = new List<(string Left, string Right)>();
    foreach (var left in operands[typeof(sbyte)])
    foreach (var right in operands[typeof(sbyte)])
    {
        var (value, fault) = Observe(method, [left, right]);
        var outcome = fault is null ? $".ok [{StackArgument(value!)}]" : $".error ⟨0, 2, .arithmetic .{fault}⟩";
        claims.Add(($"(CIL.Safety.invoke Extracted.program 8 0 [{StackArgument(left)}, {StackArgument(right)}] " +
            "CIL.Safety.Memory.empty).map Prod.snd", outcome));
    }
    AddBoundary("MathSByteRemainder", "TupleDivision::MathSByteRemainder(sbyte,sbyte)", claims);
}
// The out overloads store the remainder through a checked reference to uninitialized storage.
foreach (var (name, type, width) in new[] { ("MathOutInt32", typeof(int), 4), ("MathOutInt64", typeof(long), 8) })
{
    var method = runtime.GetMethod(name)!;
    var claims = new List<(string Left, string Right)>();
    foreach (var left in operands[type])
    foreach (var right in operands[type])
    {
        object?[] inputs = [left, right, null];
        var (value, fault) = Observe(method, inputs);
        // Reflection writes the out remainder back only when the call returns.
        var outcome = fault is null
            ? $".ok ([{StackArgument(value!)}], .ok {StackArgument(inputs[2]!)[".scalar ".Length..]})"
            : $".error ⟨0, 3, .arithmetic .{fault}⟩";
        claims.Add(("(CIL.Safety.invoke Extracted.program 8 0 " +
            $"[{StackArgument(left)}, {StackArgument(right)}, Tests.reference] memory).map " +
            $"(fun (final, result) => (result, CIL.Safety.loadValue final (.address ⟨0, 0⟩) {width}))", outcome));
    }
    // The division faults before the store, so a null destination still reports DivideByZeroException.
    string NullDestination(int left, int right) => "CIL.Safety.invoke Extracted.program 8 0 " +
        $"[{StackArgument(Convert.ChangeType(left, type))}, {StackArgument(Convert.ChangeType(right, type))}, " +
        ".reference .null] Tests.caller";
    claims.Add((NullDestination(1, 0), ".error ⟨0, 3, .arithmetic .divideByZero⟩"));
    claims.Add((NullDestination(7, 2), ".error ⟨0, 3, .memory .nullDereference .null 0⟩"));
    AddBoundary(name, $"TupleDivision::{name}({LeanType(type)},{LeanType(type)},{LeanType(type)}&)", claims);
}
foreach (var required in new[] { "sbyte divideByZero", "int overflow", "long overflow", "nint overflow",
    "ulong divideByZero" })
    if (!faultKinds.Contains(required))
        throw new InvalidOperationException("Runtime grid lacks the fault: " + required);
if (faultKinds.Any(kind => kind.EndsWith("overflow", StringComparison.Ordinal) &&
    kind.Split(' ')[0] is "sbyte" or "byte" or "short" or "ushort"))
    throw new InvalidOperationException("A narrow DivRem overload faulted on overflow");
verification.VerifyGeneratedBatch(assembly, "Examples", mathRequests);
Console.WriteLine($"PASS {mathCases} Math.DivRem comparisons over ten tuple overloads, " +
    "a narrow field read and two out overloads");

var mathContract = At("Examples/Proofs/MathDivRemQuotient.lean");
verification.Verify(assembly, "Examples", "TupleDivision::MathQuotient(int,int)", mathContract,
    Path.Combine(root, "MathUniversal"));
Console.WriteLine("PASS universal Math.DivRem quotient, divide-by-zero and MinValue / -1 overflow contract");
var mathWrong = Path.Combine(root, "MathWrongQuotient");
var mathRejected = false;
try
{
    verification.Verify(assembly, "Examples", "TupleDivision::MathWrongQuotient(int,int)", mathContract, mathWrong);
}
catch (InvalidOperationException error) when (error.Message.Contains("Proof.lean") && error.Message.Contains("error:"))
{
    mathRejected = true;
}
if (!mathRejected || File.Exists(Path.Combine(mathWrong, "verified.json")))
    throw new InvalidOperationException("Math.DivRem remainder accepted as the quotient");
Console.WriteLine("PASS Math.DivRem remainder rejected by the quotient contract");

// A Math.DivRem tuple whose recomputed layout differs from the model never reaches it.
{
    var output = Path.Combine(root, "Reject-math-tuple");
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var body = module.GetType("Examples.TupleDivision").Methods.Single(m => m.Name == "MathInt32").Body;
        var call = (MethodReference)body.Instructions
            .Single(i => i.Operand is MethodReference { Name: "DivRem" }).Operand;
        var tuple = new GenericInstanceType(((GenericInstanceType)call.ReturnType).ElementType);
        tuple.GenericArguments.Add(module.TypeSystem.Int32);
        tuple.GenericArguments.Add(module.TypeSystem.Int64);
        call.ReturnType = tuple;
        module.Write(dll);
    }
    var result = Execute(Extract("extract", dll, "Examples", "TupleDivision::MathInt32(int,int)", output));
    if (result.Code == 0 || File.Exists(Path.Combine(output, "Extracted.lean")))
        throw new InvalidOperationException("Forged Math.DivRem tuple accepted\n" + result.Output);
    Console.WriteLine("PASS rejection: math-tuple");
}

// Value tuples built by their item-wise constructor: CoreCLR keeps the items of a pair or triple of one
// width in declaration order at multiples of that width, and reorders a triple of mixed widths. An auto-layout
// instance below the pointer size is a power of two, and a larger one a multiple of the pointer size.
static long TripleOffset<A, B, C>(int item)
{
    var tuple = default(ValueTuple<A, B, C>);
    ref var start = ref Unsafe.As<ValueTuple<A, B, C>, byte>(ref tuple);
    return item switch
    {
        0 => Unsafe.ByteOffset(ref start, ref Unsafe.As<A, byte>(ref tuple.Item1)),
        1 => Unsafe.ByteOffset(ref start, ref Unsafe.As<B, byte>(ref tuple.Item2)),
        _ => Unsafe.ByteOffset(ref start, ref Unsafe.As<C, byte>(ref tuple.Item3))
    };
}
foreach (var (triple, width, size, expected) in new (Func<int, long>, long, int, int)[]
{
    (TripleOffset<sbyte, sbyte, sbyte>, 1, Unsafe.SizeOf<(sbyte, sbyte, sbyte)>(), 4),
    (TripleOffset<ushort, ushort, ushort>, 2, Unsafe.SizeOf<(ushort, ushort, ushort)>(), 8),
    (TripleOffset<uint, uint, uint>, 4, Unsafe.SizeOf<(uint, uint, uint)>(), 16),
    (TripleOffset<long, long, long>, 8, Unsafe.SizeOf<(long, long, long)>(), 24),
    (TripleOffset<nuint, nuint, nuint>, 8, Unsafe.SizeOf<(nuint, nuint, nuint)>(), 24)
})
    if (triple(0) != 0 || triple(1) != width || triple(2) != 2 * width || size != expected)
        throw new InvalidOperationException("Runtime equal-width ValueTuple triple is not placed at 0, w and 2w " +
            "in its auto-layout instance size");
if (typeof(ValueTuple<,,>).IsAutoLayout != true || TripleOffset<uint, ulong, uint>(1) != 0)
    throw new InvalidOperationException("Runtime (uint, ulong, uint) is not reordered by auto layout");
Console.WriteLine("PASS runtime equal-width ValueTuple triples at 0, w and 2w in 4, 8, 16 and 24 bytes for " +
    "1, 2, 4 and 8 byte items; (uint, ulong, uint) is reordered");

// As a field, an auto-layout tuple aligns to its instance size capped at the pointer size, not to its item width.
static long FieldOffset<T>() where T : struct
{
    var holder = new TupleAfterByte<T> { Lead = 1 };
    return Unsafe.ByteOffset(ref Unsafe.As<TupleAfterByte<T>, byte>(ref holder), ref Unsafe.As<T, byte>(ref holder.Tuple));
}
foreach (var (offset, expected) in new (long, long)[]
{
    (FieldOffset<(byte, byte)>(), 2), (FieldOffset<(short, short)>(), 4), (FieldOffset<(int, int)>(), 8),
    (FieldOffset<(long, long)>(), 8), (FieldOffset<(byte, byte, byte)>(), 4), (FieldOffset<(short, short, short)>(), 8),
    (FieldOffset<(int, int, int)>(), 8), (FieldOffset<(long, long, long)>(), 8)
})
    if (offset != expected)
        throw new InvalidOperationException($"Runtime ValueTuple field after a byte is at {offset}, not {expected}");
Console.WriteLine("PASS runtime ValueTuple fields align to their instance size capped at 8");

byte[] TupleBytes(Type tuple, object value) =>
    (byte[])runtimeBytes.MakeGenericMethod(tuple).Invoke(null, [value])!;
var constructors = runtime.Assembly.GetType("Examples.ValueTuples")!;
var tupleRequests = new List<GeneratedVerification>();
var tupleCases = 0;
foreach (var method in constructors.GetMethods(BindingFlags.Public | BindingFlags.Static))
{
    var parameters = method.GetParameters();
    var type = parameters[0].ParameterType;
    var values = operands[type];
    var picks = new[] { values[0], values[values.Length / 2], values[^1] };
    var claims = new List<(string Left, string Right)>();
    foreach (var inputs in parameters.Length == 2
        ? picks.SelectMany(first => picks.Select(second => new[] { first, second }))
        : picks.SelectMany(first => picks.SelectMany(second => picks.Select(third => new[] { first, second, third }))))
    {
        var value = method.Invoke(null, inputs)!;
        var result = method.ReturnType.IsGenericType
            ? $".scalar (.aggregate [{string.Join(", ", TupleBytes(method.ReturnType, value))}])"
            : StackArgument(value);
        claims.Add(($"(CIL.Safety.invoke Extracted.program 64 0 [{string.Join(", ", inputs.Select(StackArgument))}] " +
            "CIL.Safety.Memory.empty).map Prod.snd", $".ok [{result}]"));
    }
    var name = "Tuple" + method.Name;
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "BoundaryProof.lean");
    File.WriteAllText(proof, BoundaryProof(claims));
    var signature = string.Join(",", Enumerable.Repeat(LeanType(type), parameters.Length));
    tupleRequests.Add(new GeneratedVerification($"ValueTuples::{method.Name}({signature})", proof, output));
    tupleCases += claims.Count;
}
verification.VerifyGeneratedBatch(assembly, "Examples", tupleRequests);
Console.WriteLine($"PASS {tupleCases} value tuple constructions, item reads and an item store against .NET");

// A constructed tuple of mixed widths, mixed integer types or non-integer items, or a fourth item, never reaches
// the model; the Lean models cover tuples of one integer type only.
foreach (var (mutation, method, marker) in new[]
{
    ("mixed-triple", "Words", "auto layout reorders fields of different widths"),
    ("mixed-sign-triple", "Words", "System.ValueTuple`3<System.Int32,System.UInt32,System.Int32>::.ctor"),
    ("boolean-triple", "Words", "System.ValueTuple`3<System.Boolean,System.Boolean,System.Boolean>::.ctor"),
    ("fourth-item", "Deconstruct", "Unresolved aggregate field")
})
{
    var output = Path.Combine(root, "Reject-" + mutation);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var definition = module.GetType("Examples.ValueTuples").Methods.Single(m => m.Name == method);
        var body = definition.Body;
        if (mutation == "fourth-item")
        {
            var load = body.Instructions.Last(i => i.OpCode.Code == Code.Ldfld);
            var original = (FieldReference)load.Operand;
            load.Operand = new FieldReference("Item4", original.FieldType, original.DeclaringType);
        }
        else
        {
            var constructor = (MethodReference)body.Instructions.Single(i => i.OpCode.Code == Code.Newobj).Operand;
            var tuple = new GenericInstanceType(((GenericInstanceType)constructor.DeclaringType).ElementType);
            var system = module.TypeSystem;
            foreach (var argument in mutation switch
            {
                "mixed-triple" => new[] { system.UInt32, system.UInt64, system.UInt32 },
                "mixed-sign-triple" => [system.Int32, system.UInt32, system.Int32],
                _ => [system.Boolean, system.Boolean, system.Boolean]
            })
                tuple.GenericArguments.Add(argument);
            constructor.DeclaringType = tuple;
            definition.ReturnType = tuple;
        }
        module.Write(dll);
    }
    var selector = $"ValueTuples::{method}(uint,uint,uint)";
    var result = Execute(Extract("extract", dll, "Examples", selector, output, "scalar"));
    if (result.Code == 0 || File.Exists(Path.Combine(output, "Extracted.lean")) || !result.Output.Contains(marker))
        throw new InvalidOperationException("Incorrect value tuple rejection: " + mutation + "\n" + result.Output);
    Console.WriteLine("PASS rejection: " + mutation);
}

struct TupleAfterByte<T>
{
    public byte Lead;
    public T Tuple;
}
