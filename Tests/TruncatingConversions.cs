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

// T.CreateTruncating<S> for each pair of primitive integer types and from char is compared with the runtime.
// So is the INumberBase<char> slot under constrained. char. Each call is extracted from its compiled form.
// A universal reinterpretation contract and the rejection of unmodelled calls follow.
using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/TruncatingConversions");
Directory.CreateDirectory(root);
if (IntPtr.Size != 8) throw new InvalidOperationException("Runtime comparisons require the admitted 64-bit target");

verification.Verify(assembly, "Examples", "TruncatingConversions::Reinterpret(ulong)",
    At("Examples/Proofs/TruncatingReinterpret.lean"), Path.Combine(root, "Universal"));
Console.WriteLine("PASS universal long.CreateTruncating(ulong) contract");

Type[] integers =
[
    typeof(sbyte), typeof(byte), typeof(short), typeof(ushort), typeof(int), typeof(uint), typeof(long),
    typeof(ulong), typeof(nint), typeof(nuint)
];
// System.Char declares no public CreateTruncating. It is a source of each call and the target of the interface slot.
Type[] sources = [.. integers, typeof(char)];

object Value(Type type, ulong bits) => type switch
{
    _ when type == typeof(sbyte) => unchecked((sbyte)bits),
    _ when type == typeof(byte) => unchecked((byte)bits),
    _ when type == typeof(short) => unchecked((short)bits),
    _ when type == typeof(ushort) => unchecked((ushort)bits),
    _ when type == typeof(int) => unchecked((int)bits),
    _ when type == typeof(uint) => unchecked((uint)bits),
    _ when type == typeof(long) => unchecked((long)bits),
    _ when type == typeof(nint) => unchecked((nint)bits),
    _ when type == typeof(nuint) => unchecked((nuint)bits),
    _ when type == typeof(char) => unchecked((char)bits),
    _ => bits
};

// Narrow values sit sign- or zero-extended in an i32 slot, as the evaluation stack holds them.
string Lean(object value) => value switch
{
    sbyte x => $".scalar (.i32 {unchecked((uint)x)})",
    byte x => $".scalar (.i32 {x})",
    short x => $".scalar (.i32 {unchecked((uint)x)})",
    ushort x => $".scalar (.i32 {x})",
    int x => $".scalar (.i32 {unchecked((uint)x)})",
    uint x => $".scalar (.i32 {x})",
    long x => $".scalar (.i64 {unchecked((ulong)x)})",
    ulong x => $".scalar (.i64 {x})",
    nint x => $".scalar (.i64 {unchecked((ulong)x)})",
    nuint x => $".scalar (.i64 {(ulong)x})",
    char x => $".scalar (.i32 {(uint)x})",
    _ => throw new InvalidOperationException("Unexpected value: " + value)
};

// Each pair gets a method whose body is the compiled template with the call re-instantiated.
var grid = Path.Combine(root, "Examples.dll");
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var references = new Dictionary<Type, TypeReference>
    {
        [typeof(sbyte)] = module.TypeSystem.SByte, [typeof(byte)] = module.TypeSystem.Byte,
        [typeof(short)] = module.TypeSystem.Int16, [typeof(ushort)] = module.TypeSystem.UInt16,
        [typeof(int)] = module.TypeSystem.Int32, [typeof(uint)] = module.TypeSystem.UInt32,
        [typeof(long)] = module.TypeSystem.Int64, [typeof(ulong)] = module.TypeSystem.UInt64,
        [typeof(nint)] = module.TypeSystem.IntPtr, [typeof(nuint)] = module.TypeSystem.UIntPtr,
        [typeof(char)] = module.TypeSystem.Char
    };
    var owner = module.GetType("Examples.TruncatingConversions");
    var template = owner.Methods.Single(method => method.Name == "Reinterpret");
    foreach (var source in sources)
    foreach (var target in integers)
    {
        var declaration = new MethodReference("CreateTruncating", references[target], references[target])
        {
            CallingConvention = MethodCallingConvention.Generic
        };
        var parameter = new GenericParameter("TOther", declaration);
        declaration.GenericParameters.Add(parameter);
        declaration.Parameters.Add(new ParameterDefinition(parameter));
        var call = new GenericInstanceMethod(declaration);
        call.GenericArguments.Add(references[source]);
        var method = new MethodDefinition($"{source.Name}To{target.Name}", template.Attributes, references[target]);
        method.Parameters.Add(
            new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, references[source]));
        var code = method.Body.GetILProcessor();
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Call, call);
        code.Emit(OpCodes.Ret);
        owner.Methods.Add(method);
    }
    // The slot as a generic method closed over char calls it: constrained. char on INumberBase<char>.
    var numberBase = new TypeReference("System.Numerics", "INumberBase`1", module, module.TypeSystem.CoreLibrary);
    numberBase.GenericParameters.Add(new GenericParameter("TSelf", numberBase));
    var charBase = new GenericInstanceType(numberBase);
    charBase.GenericArguments.Add(module.TypeSystem.Char);
    foreach (var source in sources)
    {
        var declaration = new MethodReference("CreateTruncating", numberBase.GenericParameters[0], charBase)
        {
            CallingConvention = MethodCallingConvention.Generic
        };
        var parameter = new GenericParameter("TOther", declaration);
        declaration.GenericParameters.Add(parameter);
        declaration.Parameters.Add(new ParameterDefinition(parameter));
        var call = new GenericInstanceMethod(declaration);
        call.GenericArguments.Add(references[source]);
        var method = new MethodDefinition($"{source.Name}ToChar", template.Attributes, module.TypeSystem.Char);
        method.Parameters.Add(
            new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, references[source]));
        var code = method.Body.GetILProcessor();
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Constrained, module.TypeSystem.Char);
        code.Emit(OpCodes.Call, call);
        code.Emit(OpCodes.Ret);
        owner.Methods.Add(method);
    }
    module.Write(grid);
}

var runtime = Assembly.Load(File.ReadAllBytes(grid)).GetType("Examples.TruncatingConversions")!;
ulong[] boundaries =
[
    0, 1, 0x7F, 0x80, 0xFF, 0x100, 0x7FFF, 0x8000, 0xFFFF, 0x1_0000, int.MaxValue, 1UL << 31, uint.MaxValue,
    1UL << 32, long.MaxValue, 1UL << 63, ulong.MaxValue, 0x0123_4567_89AB_CDEF
];
var queue = new GeneratedQueue(verification, grid);
var cases = 0;
foreach (var source in sources)
foreach (var target in sources)
{
    var name = $"{source.Name}To{target.Name}";
    var method = runtime.GetMethod(name)!;
    var claims = boundaries.Select(bits => Value(source, bits)).Distinct().Select(value =>
        $"(CIL.Safety.invoke Extracted.program 8 0 [{Lean(value)}] CIL.Safety.Memory.empty).map Prod.snd = " +
        $".ok [{Lean(method.Invoke(null, [value])!)}]").ToList();
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Proof.lean");
    File.WriteAllText(proof, "import Extracted\nnamespace ExampleProof\n" +
        "/-- Each compiled call returns the value the runtime returns. -/\n" +
        "theorem correctness :\n" + string.Join(" ∧\n", claims) + " := by\n  exact ⟨" +
        string.Join(", ", claims.Select(_ => "by rfl")) + "⟩\n#print axioms correctness\nend ExampleProof\n");
    queue.Add(new($"TruncatingConversions::{name}({source.FullName})", proof, output), () =>
    {
        cases += claims.Count;
        Console.WriteLine($"PASS {name}: {claims.Count} runtime comparisons");
    });
}
queue.Flush();

// Each mutation leaves a call the runtime does not declare, or one outside the exact runtime assembly.
foreach (var mutation in new[] { "return", "owner", "argument", "parameter", "instance", "scope", "version" })
{
    var rejected = Path.Combine(root, "Reject-" + mutation);
    Directory.CreateDirectory(rejected);
    var dll = Path.Combine(rejected, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var method = module.GetType("Examples.TruncatingConversions").Methods.Single(m => m.Name == "Reinterpret");
        var call = (GenericInstanceMethod)method.Body.Instructions.Single(i => i.Operand is MethodReference).Operand;
        switch (mutation)
        {
            case "return": call.ElementMethod.ReturnType = module.TypeSystem.UInt64; break;
            case "owner": call.ElementMethod.DeclaringType = module.TypeSystem.UInt64; break;
            case "argument": call.GenericArguments[0] = module.TypeSystem.Boolean; break;
            case "parameter": call.ElementMethod.Parameters[0].ParameterType = module.TypeSystem.UInt64; break;
            case "instance": call.ElementMethod.HasThis = true; break;
            case "scope": call.ElementMethod.DeclaringType.Scope = module; break;
            case "version":
                ((AssemblyNameReference)call.ElementMethod.DeclaringType.Scope).Version = new Version(12, 0, 0, 0);
                break;
        }
        module.Write(dll);
    }
    var result = Execute(Extract("extract", dll, "Examples", "TruncatingConversions::Reinterpret(ulong)", rejected));
    if (result.Code == 0 || File.Exists(Path.Combine(rejected, "Extracted.lean")))
        throw new Exception("Truncating conversion mutation accepted: " + mutation);
    Console.WriteLine("PASS truncating conversion rejection: " + mutation);
}

// The interface slot binds char's conversion only under constrained. char.
foreach (var mutation in new[] { "receiver", "unprefixed" })
{
    var rejected = Path.Combine(root, "Reject-slot-" + mutation);
    Directory.CreateDirectory(rejected);
    var dll = Path.Combine(rejected, "Examples.dll");
    using (var module = ModuleDefinition.ReadModule(grid))
    {
        var method = module.GetType("Examples.TruncatingConversions").Methods.Single(m => m.Name == "Int32ToChar");
        var prefix = method.Body.Instructions.Single(i => i.OpCode.Code == Code.Constrained);
        if (mutation == "receiver") prefix.Operand = module.TypeSystem.UInt16;
        else method.Body.GetILProcessor().Remove(prefix);
        module.Write(dll);
    }
    var result = Execute(Extract("extract", dll, "Examples", "TruncatingConversions::Int32ToChar(System.Int32)",
        rejected));
    if (result.Code == 0 || File.Exists(Path.Combine(rejected, "Extracted.lean")))
        throw new Exception("Constrained truncating slot mutation accepted: " + mutation);
    Console.WriteLine("PASS constrained truncating slot rejection: " + mutation);
}

// A source or target outside the primitive integer types and char has no model.
using (var module = ModuleDefinition.ReadModule(assembly))
foreach (var method in module.GetType("Examples.TruncatingConversionRejections").Methods.Where(m => !m.IsConstructor))
{
    var rejected = Path.Combine(root, "Unsupported-" + method.Name);
    Directory.CreateDirectory(rejected);
    var parameters = string.Join(",", method.Parameters.Select(parameter => parameter.ParameterType.FullName));
    var result = Execute(Extract("extract", assembly, "Examples",
        $"TruncatingConversionRejections::{method.Name}({parameters})", rejected));
    if (result.Code == 0 || File.Exists(Path.Combine(rejected, "Extracted.lean")))
        throw new Exception("Unmodelled truncating conversion accepted: " + method.Name);
    Console.WriteLine("PASS unmodelled truncating conversion rejected: " + method.Name);
}

Console.WriteLine($"Truncating conversions passed: {cases} runtime comparisons over " +
    $"{sources.Length * sources.Length} pairs, the universal reinterpretation contract and eleven invalid " +
    "calls rejected.");
