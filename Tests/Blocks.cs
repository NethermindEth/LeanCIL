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
using System.Runtime.CompilerServices;
using Mono.Cecil;
using Mono.Cecil.Cil;

if (args is not ([] or ["--pointers-only"])) throw new ArgumentException("Expected --pointers-only or no arguments");
using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/Blocks");
Directory.CreateDirectory(root);
var cases = 0;
var queue = new GeneratedQueue(verification, assembly);
const string memory = """
def memory : CIL.Safety.Memory := {
  allocations := fun id => if id < 2 then some ⟨.callerStack, ⟨16, 8, []⟩, true, [16]⟩ else none
  cells := fun id offset => ⟨BitVec.ofNat 8 (if id = 0 then 165 else 32 + offset), true⟩
  views := [⟨0, 0, 16, true, true⟩, ⟨1, 0, 16, true, true⟩]
  nextIdentity := 2
}
""";

void Prove(string dll, string selector, string name, List<string> claims)
{
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "BoundaryProof.lean");
    var proofs = string.Join(", ", claims.Select(_ => "rfl"));
    File.WriteAllText(proof, $$"""
        import Extracted
        import Tests.Support
        namespace ExampleProof
        {{memory}}
        theorem correctness :
        {{string.Join(" \u2227\n", claims)}} := by
          exact {{(claims.Count == 1 ? "rfl" : $"\u27e8{proofs}\u27e9")}}
        #print axioms correctness
        end ExampleProof
        """);
    queue.Add(new(selector, proof, output, Assembly: dll), () =>
    {
        cases += claims.Count;
        Console.WriteLine($"PASS {name}: {claims.Count} checks");
    });
}

// Pointer overloads share the block interpreter; its boundary matrix is exercised below.
foreach (var copy in new[] { false, true })
foreach (var aligned in new[] { false, true })
{
    var name = (copy ? "Copy" : "Fill") + "Pointer" + (aligned ? "Aligned" : "");
    var second = copy ? ".reference (.address ⟨1, 0⟩)" : ".scalar (.i32 7)";
    var expected = copy ? "[32, 33, 34, 165]" : "[7, 7, 7, 165]";
    var parameters = copy ? "byte*,byte*,uint" : "byte*,byte,uint";
    var operation = copy ? "copyBlock" : "initBlock";
    var alignment = aligned ? 8 : 1;
    var claims = new List<string>
    {
        $$"""
        (match (Extracted.method0.code[3]? : Option CIL.Instruction) with
         | some (.call method _) =>
           CIL.Extraction.runtimeModel Extracted.environment .call method ==
             some (.memory (.{{operation}} {{alignment}}))
         | _ => false) = true
        """,
        $"(CIL.Safety.invoke Extracted.program 16 0 [Tests.reference, {second}, .scalar (.i32 3)] " +
         "memory).map (fun result => (List.range 4).map (fun offset => " +
         $"(result.1.cells 0 offset).bits.toNat)) = .ok {expected}"
    };
    if (!copy && !aligned)
        claims.Add($"(CIL.Safety.invoke Extracted.program 16 0 [.scalar (.i64 0), {second}, " +
            ".scalar (.i32 3)] memory).isOk = false");
    Prove(assembly, $"Blocks::{name}({parameters})", name, claims);
}

if (args.Length != 0)
{
    queue.Flush();
    return;
}

var runtimeBlocks = Assembly.LoadFile(assembly).GetType("Examples.Blocks")!;

// C# initializes the stack buffer from a static table before writing the variable element.
var copyStatic = runtimeBlocks.GetMethod("CopyStatic")!.CreateDelegate<Func<int, int>>();
var staticBytes = runtimeBlocks.GetMethod("StaticBytes")!.CreateDelegate<Func<int>>();
Prove(assembly, "Blocks::CopyStatic(int)", "CopyStatic",
    ["(Extracted.method0.code.any (fun op => match op with | .cpblk _ => true | _ => false)) = true",
    $$"""
    (CIL.Safety.invoke Extracted.program 64 0 [.scalar (.i32 1)]
      { CIL.Safety.Memory.empty with stackLimit := 65536 }).map Prod.snd =
        .ok [.scalar (.i32 {{copyStatic(1)}})]
    """,
    """
    (CIL.Safety.memoryInstruction (.copyBlock 1)
      [.scalar (.i32 1), .reference (.address ⟨1, 0⟩),
        .readOnlyReference (.address ⟨0, 0⟩)] memory).map Prod.snd = .error .invalidState
    """]);
Prove(assembly, "Blocks::StaticBytes()", "StaticBytes",
    [$$"""
    (CIL.Safety.invoke Extracted.program 64 0 [] CIL.Safety.Memory.empty).map Prod.snd =
      .ok [.scalar (.i32 {{staticBytes()}})]
    """,
    """
    (CIL.Safety.memoryInstruction (.spanReinterpret 4 1 false)
      [.span (.address ⟨1, 0⟩) 4] memory).map Prod.snd =
        .ok [.bufferSpan ⟨.address ⟨1, 0⟩, 16, 1, false⟩]
    """,
    """
    (CIL.Safety.memoryInstruction (.spanReinterpret 4 1 true)
      [.span (.address ⟨1, 0⟩) 4] memory).map Prod.snd = .error .invalidState
    """]);

// Model-owned scalar homes retain natural alignment, including addressed parameters.
foreach (var name in new[] { "FillLocal", "FillParameter", "CopyLocal", "CopyParameter" })
{
    var method = runtimeBlocks.GetMethod(name)!;
    var claims = new List<string>();
    foreach (var count in new uint[] { 0, 1, 8 })
    foreach (var bits in new ulong[] { 0, 0x8070605040302010, ulong.MaxValue })
    {
        object[] arguments = name switch
        {
            "FillLocal" => [(byte)bits, count],
            "FillParameter" => [bits, (byte)165, count],
            "CopyLocal" => [bits, count],
            _ => [ulong.MaxValue, bits, count]
        };
        var expected = (ulong)method.Invoke(null, arguments)!;
        var values = arguments.Select(value => value is ulong word
            ? $".scalar (.i64 {word})" : $".scalar (.i32 {value})");
        claims.Add($"(CIL.Safety.invoke Extracted.program 64 0 [{string.Join(", ", values)}] memory).map Prod.snd = .ok [.scalar (.i64 {expected})]");
    }
    var prefix = name switch
    {
        "FillLocal" => ".scalar (.i32 165)",
        "FillParameter" => ".scalar (.i64 0), .scalar (.i32 165)",
        "CopyLocal" => ".scalar (.i64 0)",
        _ => ".scalar (.i64 0), .scalar (.i64 0)"
    };
    // Never execute out-of-bounds writes in the CLR; require the model to reject them.
    claims.Add($"((CIL.Safety.invoke Extracted.program 64 0 [{prefix}, .scalar (.i32 9)] memory).map (fun _ => false)).mapError (fun f => match f.fault with | .memory .outsideAllocation _ _ => true | _ => false) = .error true");
    var parameters = name switch
    {
        "FillLocal" => "byte,uint",
        "FillParameter" => "ulong,byte,uint",
        "CopyLocal" => "ulong,uint",
        _ => "ulong,ulong,uint"
    };
    Prove(assembly, $"Blocks::{name}({parameters})", name, claims);
}

// Exercise compiler-generated runtime calls and actual block opcodes with each prefix.
foreach (var copy in new[] { false, true })
foreach (var alignment in new[] { 0, 1, 2, 4, 8 })
{
    var name = (copy ? "Copy" : "Fill") + alignment;
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    string selector;
    int? blockPc = null;
    var methodName = (copy ? "Copy" : "Fill") + (alignment == 8 ? "Aligned" : "");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var method = module.GetType("Examples.Blocks").Methods.Single(m => m.Name == methodName);
        if (alignment != 0)
        {
            var call = method.Body.Instructions.Single(i => i.OpCode.Code == Code.Call);
            call.OpCode = copy ? OpCodes.Cpblk : OpCodes.Initblk;
            call.Operand = null;
            if (alignment != 8)
                method.Body.GetILProcessor().InsertBefore(call, Instruction.Create(OpCodes.Unaligned, (byte)alignment));
            blockPc = method.Body.Instructions.IndexOf(call);
        }
        selector = method.FullName;
        module.Write(dll);
    }
    var runtime = Assembly.Load(File.ReadAllBytes(dll)).GetType("Examples.Blocks")!.GetMethod(methodName)!;
    var fill = copy ? null : runtime.CreateDelegate<FillBlock>();
    var move = copy ? runtime.CreateDelegate<CopyBlock>() : null;
    var claims = new List<string>();
    if (blockPc is { } pc)
    {
        var opcode = copy ? "cpblk" : "initblk";
        claims.Add($"Extracted.method0.code[{pc}]? = some (.{opcode} {alignment})");
    }
    var offset = alignment is 0 or 1 ? 1 : alignment == 8 ? 0 : alignment;
    foreach (var count in new[] { 0, 1, 3, 8 })
    foreach (var value in new byte[] { 0, 127, 255 })
    {
        var destination = Enumerable.Repeat((byte)165, 16).ToArray();
        var source = Enumerable.Range(32, 16).Select(x => (byte)x).ToArray();
        if (copy) move!(ref destination[offset], ref source[offset], (uint)count);
        else fill!(ref destination[offset], value, (uint)count);
        var second = copy ? $".reference (.address ⟨1, {offset}⟩)" : $".scalar (.i32 {value})";
        claims.Add($"(CIL.Safety.invoke Extracted.program 16 0 [.reference (.address ⟨0, {offset}⟩), {second}, .scalar (.i32 {count})] memory).map (fun (m, values) => ((List.range 16).map (fun i => (m.cells 0 i).bits.toNat), values)) = .ok ([{string.Join(", ", destination)}], [])");
    }

    var sourceArgument = copy ? ".reference (.address ⟨1, 0⟩)" : ".scalar (.i32 255)";
    string Invoke(string args, string state = "memory") => $"CIL.Safety.invoke Extracted.program 16 0 [{args}] ({state})";
    string Fault(string args, string rule, string state = "memory") =>
        $"(({Invoke(args, state)}).map (fun _ => false)).mapError (fun f => match f.fault with | .memory .{rule} _ _ => true | _ => false) = .error true";
    claims.Add(Fault($"Tests.reference, {sourceArgument}, .scalar (.i32 17)", "outsideAllocation"));
    claims.Add(Fault($"Tests.reference, {sourceArgument}, .scalar (.i32 4294967295)", "outsideAllocation"));
    claims.Add(Fault($"Tests.reference, {sourceArgument}, .scalar (.i32 1)", "unwritable", "{ memory with views := [⟨1, 0, 16, true, true⟩] }"));
    claims.Add(Fault($".reference .null, {sourceArgument}, .scalar (.i32 1)", "nullDereference"));
    claims.Add(Fault($"Tests.reference, {sourceArgument}, .scalar (.i32 1)", "expiredLifetime", "{ memory with allocations := fun _ => some ⟨.callerStack, ⟨16, 8, []⟩, false, []⟩ }"));
    claims.Add(Fault($"Tests.reference, {sourceArgument}, .scalar (.i32 1)", "unsupportedLayout", "{ memory with allocations := fun _ => some ⟨.callerStack, ⟨16, 8, [(0, 8)]⟩, true, []⟩ }"));
    claims.Add(Fault($"Tests.reference, {sourceArgument}, .scalar (.i32 1)", "unwritable", "{ memory with allocations := fun _ => some ⟨.immutableStatic, ⟨16, 8, []⟩, true, []⟩ }"));
    if (alignment > 1)
        claims.Add(Fault($".reference (.address ⟨0, 1⟩), {sourceArgument}, .scalar (.i32 1)", "alignment"));
    if (copy)
    {
        claims.Add(Fault($"Tests.reference, {sourceArgument}, .scalar (.i32 1)", "uninitialized", "{ memory with cells := fun _ _ => ⟨0, false⟩ }"));
        claims.Add(Fault($"Tests.reference, {sourceArgument}, .scalar (.i32 1)", "unreadable", "{ memory with views := [⟨0, 0, 16, true, true⟩] }"));
        foreach (var start in new[] { 0, 1 })
            claims.Add($"({Invoke($"Tests.reference, .reference (.address ⟨0, {start}⟩), .scalar (.i32 2)")}).map Prod.snd = .error ⟨0, {(alignment is 1 or 2 or 4 ? 4 : 3)}, .unsupported \"Overlapping block copy\"⟩");
    }
    var emptySource = copy ? ".reference .null" : ".scalar (.i32 0)";
    if (copy) move!(ref Unsafe.NullRef<byte>(), ref Unsafe.NullRef<byte>(), 0);
    else fill!(ref Unsafe.NullRef<byte>(), 0, 0);
    claims.Add($"({Invoke($".reference .null, {emptySource}, .scalar (.i32 0)")}).map Prod.snd = .ok []");
    if (!copy && alignment == 0)
        claims.Add("(CIL.Safety.memoryInstruction (.initBlock 1) [.scalar (.i32 1), .scalar (.i32 4660), Tests.reference] memory).map (fun (m, _) => (m.cells 0 0).bits.toNat) = .ok 52");
    Prove(dll, selector, name, claims);
}

verification.Verify(assembly, "Examples", "Blocks::Fill(byte&,byte,uint)",
    At("Examples/Proofs/BlockOverrun.lean"), Path.Combine(root, "Overrun"));

// Ordinary typed/indirect accesses retain their checked memory semantics with prefixes.
foreach (var alignment in new byte[] { 1, 2, 4 })
foreach (var typed in new[] { false, true })
foreach (var store in new[] { false, true })
{
    var name = $"Access{alignment}-{typed}-{store}";
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    string selector;
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var method = module.GetType("Examples.Blocks").Methods.Single(m => m.Name == "Fill");
        method.ReturnType = module.TypeSystem.UInt32;
        method.Parameters.RemoveAt(2);
        method.Parameters.RemoveAt(1);
        var code = method.Body.Instructions;
        code.Clear();
        if (store)
        {
            code.Add(Instruction.Create(OpCodes.Ldarg_0));
            code.Add(Instruction.Create(OpCodes.Ldc_I4, 0x11223344));
            code.Add(Instruction.Create(OpCodes.Unaligned, alignment));
            code.Add(typed ? Instruction.Create(OpCodes.Stobj, module.TypeSystem.UInt32) : Instruction.Create(OpCodes.Stind_I4));
        }
        code.Add(Instruction.Create(OpCodes.Ldarg_0));
        code.Add(Instruction.Create(OpCodes.Unaligned, alignment));
        code.Add(typed ? Instruction.Create(OpCodes.Ldobj, module.TypeSystem.UInt32) : Instruction.Create(OpCodes.Ldind_U4));
        code.Add(Instruction.Create(OpCodes.Ret));
        selector = method.FullName;
        module.Write(dll);
    }
    var read = Assembly.Load(File.ReadAllBytes(dll)).GetType("Examples.Blocks")!.GetMethod("Fill")!.CreateDelegate<ReadBlock>();
    var bytes = Enumerable.Repeat((byte)165, 16).ToArray();
    var value = read(ref bytes[alignment]);
    Prove(dll, selector, name,
        [$"(CIL.Safety.invoke Extracted.program 16 0 [.reference (.address ⟨0, {alignment}⟩)] memory).map Prod.snd = .ok [.scalar (.i32 {value})]",
         $"(CIL.Safety.invoke Extracted.program 16 0 [.reference (.address ⟨0, {alignment}⟩)] memory).map (fun (m, _) => (List.range 16).map (fun i => (m.cells 0 i).bits.toNat)) = .ok [{string.Join(", ", bytes)}]"]);
}

// A dead prefix and its target must both survive as holes with the original opcode.
void CheckPrefixes(string name, bool dead, string? rejection, params Instruction[] body) =>
    CheckPrefixBody(name, dead, rejection, _ => body);

void CheckPrefixBody(string name, bool dead, string? rejection, Func<MethodDefinition, Instruction[]> build)
{
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    string selector;
    Instruction[] body;
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var method = module.GetType("Examples.Blocks").Methods.Single(m => m.Name == "Fill");
        selector = method.FullName;
        var code = method.Body.Instructions;
        code.Clear();
        body = build(method);
        if (dead) code.Add(Instruction.Create(OpCodes.Ret));
        foreach (var instruction in body) code.Add(instruction);
        code.Add(Instruction.Create(OpCodes.Ret));
        module.Write(dll);
    }
    if (rejection is null)
    {
        var holes = body.Select(instruction => $".unadmitted {(ushort)instruction.OpCode.Value}");
        Prove(dll, selector, name, [$"Extracted.method0.code = [.ret, {string.Join(", ", holes)}, .unadmitted 42]"]);
        return;
    }
    var result = Execute(Extract("extract", dll, "Examples", selector, output));
    if (result.Code == 0 || !result.Output.Contains(rejection, StringComparison.Ordinal) ||
        File.Exists(Path.Combine(output, "Extracted.lean")))
        throw new InvalidOperationException($"Expected {name} to fail at {rejection}: {result.Output}");
}

static Instruction[] Access(params Instruction[] prefixes) =>
    [Instruction.Create(OpCodes.Ldarg_0), .. prefixes, Instruction.Create(OpCodes.Ldind_U1),
        Instruction.Create(OpCodes.Pop)];
static Instruction[] ArrayAccess(byte flags) =>
    [Instruction.Create(OpCodes.Ldnull), Instruction.Create(OpCodes.Ldc_I4_0), Instruction.Create(OpCodes.No, flags),
        Instruction.Create(OpCodes.Ldelem_I4), Instruction.Create(OpCodes.Pop)];
static Instruction VolatilePrefix() => Instruction.Create(OpCodes.Volatile);
static Instruction Unaligned(byte alignment = 1) => Instruction.Create(OpCodes.Unaligned, alignment);
static Instruction[] FloatLoad() =>
    [Instruction.Create(OpCodes.Ldarg_0), Unaligned(), Instruction.Create(OpCodes.Ldind_R4),
        Instruction.Create(OpCodes.Pop)];
CheckPrefixes("DeadPrefixes", true, null,
    [.. Access(VolatilePrefix()), .. Access(VolatilePrefix(), Unaligned()),
        .. Access(Unaligned(), VolatilePrefix()), .. ArrayAccess(6), .. FloatLoad()]);
CheckPrefixes("LiveUnalignedFloat", false, "Unsupported or malformed unaligned prefix", FloatLoad());
CheckPrefixes("LiveVolatile", false, "volatile.", Access(VolatilePrefix()));
CheckPrefixes("LiveVolatileFirst", false, "volatile.", Access(VolatilePrefix(), Unaligned()));
CheckPrefixes("LiveUnalignedFirst", false, "volatile.", Access(Unaligned(), VolatilePrefix()));
CheckPrefixes("LiveNo", false, "no.", ArrayAccess(6));
foreach (var dead in new[] { true, false })
{
    CheckPrefixes("BadAlignment" + dead, dead, "malformed unaligned", Access(VolatilePrefix(), Unaligned(3)));
    CheckPrefixes("TwiceVolatile" + dead, dead, "volatile.", Access(VolatilePrefix(), VolatilePrefix()));
    CheckPrefixes("WrongVolatileTarget" + dead, dead, "volatile.", VolatilePrefix(), Instruction.Create(OpCodes.Nop));
    foreach (byte flags in new byte[] { 0, 1, 8, 255 })
        CheckPrefixes($"BadFlags{flags}{dead}", dead, "no.", ArrayAccess(flags));
}
var interior = Unaligned();
CheckPrefixes("DeadPairEntry", true, "Branch enters the instruction after a prefix",
    [Instruction.Create(OpCodes.Br, interior), .. Access(VolatilePrefix(), interior)]);
static Instruction[] VolatileField(MethodDefinition method, bool isStatic)
{
    var types = method.Module.TypeSystem;
    var field = new FieldDefinition("Counter", isStatic ? Mono.Cecil.FieldAttributes.Static : 0, types.Int32);
    method.DeclaringType.Fields.Add(field);
    return [VolatilePrefix(), Instruction.Create(OpCodes.Ldsfld, field), Instruction.Create(OpCodes.Pop)];
}
static Instruction[] VirtualMethod(MethodDefinition method)
{
    var types = method.Module.TypeSystem;
    var slot = new MethodReference("ToString", types.String, types.Object) { HasThis = true };
    return [Instruction.Create(OpCodes.Ldnull), Instruction.Create(OpCodes.No, (byte)4),
        Instruction.Create(OpCodes.Ldvirtftn, slot), Instruction.Create(OpCodes.Pop)];
}
CheckPrefixBody("DeadPrefixMembers", true, null, method => [.. VolatileField(method, true), .. VirtualMethod(method)]);
CheckPrefixBody("LiveVolatileField", false, "volatile.", method => VolatileField(method, true));
CheckPrefixBody("LiveVirtualMethod", false, "no.", VirtualMethod);
CheckPrefixBody("WrongVolatileField", true, "Field does not match ldsfld", method => VolatileField(method, false));

// Rectangular arrays encode a zero lower bound for each dimension and one Int32 index per dimension.
static MethodReference ArrayAddress(TypeReference element, int rank)
{
    var array = new ArrayType(element, rank);
    var address = new MethodReference("Address", new ByReferenceType(element), array) { HasThis = true };
    for (var axis = 0; axis < rank; axis++)
    {
        array.Dimensions[axis] = new ArrayDimension(0, null);
        address.Parameters.Add(new ParameterDefinition(element.Module.TypeSystem.Int32));
    }
    return address;
}

static Instruction[] AddressCall(MethodReference address, bool readOnly = true, bool bypass = false)
{
    var call = Instruction.Create(OpCodes.Call, address);
    var code = new List<Instruction>();
    if (address.HasThis) code.Add(Instruction.Create(OpCodes.Ldnull));
    foreach (var index in address.Parameters)
        code.Add(index.ParameterType.MetadataType == MetadataType.Int64
            ? Instruction.Create(OpCodes.Ldc_I8, 0L) : Instruction.Create(OpCodes.Ldc_I4_0));
    if (bypass) code.Add(Instruction.Create(OpCodes.Br, call));
    if (readOnly) code.Add(Instruction.Create(OpCodes.Readonly));
    return [.. code, call, Instruction.Create(OpCodes.Pop)];
}

const string readonlyError = "Readonly prefix requires";
CheckPrefixBody("DeadReadonlyAddresses", true, null, method =>
{
    var address = ArrayAddress(method.Module.TypeSystem.Int32, 2);
    var wide = method.Module.ImportReference(typeof(long[,,]).GetMethod("Address")!);
    return [.. AddressCall(address), .. AddressCall(wide), .. AddressCall(address)];
});
CheckPrefixBody("DeadReadonlyMaxRank", true, null, method =>
    AddressCall(ArrayAddress(method.Module.TypeSystem.Object, 32)));
CheckPrefixBody("LiveReadonlyAddress", false, "Unsupported reachable readonly.", method =>
    AddressCall(ArrayAddress(method.Module.TypeSystem.Int32, 2)));
CheckPrefixBody("LiveReadonlyWide", false, "Unsupported reachable readonly.", method =>
    AddressCall(ArrayAddress(method.Module.TypeSystem.Int64, 3)));
CheckPrefixBody("ReadonlyAddressEntry", true, "Branch enters the instruction after a prefix", method =>
    AddressCall(ArrayAddress(method.Module.TypeSystem.Int32, 2), bypass: true));
CheckPrefixBody("BareAddressReuse", true, "Unsupported metadata signature: general array", method =>
{
    var address = ArrayAddress(method.Module.TypeSystem.Int32, 2);
    return [.. AddressCall(address), .. AddressCall(address, readOnly: false)];
});

void RejectAddress(string name, Action<MethodReference, TypeSystem> edit, bool dead = true) =>
    CheckPrefixBody("ReadonlyAddress" + name, dead, readonlyError, method =>
    {
        var types = method.Module.TypeSystem;
        var address = ArrayAddress(types.Int32, 2);
        edit(address, types);
        return AddressCall(address);
    });
CheckPrefixBody("ReadonlyRankOne", true, readonlyError, method =>
    AddressCall(ArrayAddress(method.Module.TypeSystem.Int32, 1)));
CheckPrefixBody("ReadonlyRankTooHigh", true, readonlyError, method =>
    AddressCall(ArrayAddress(method.Module.TypeSystem.Int32, 33)));
CheckPrefixBody("ReadonlyNestedArray", true, readonlyError, method =>
    AddressCall(ArrayAddress(new ArrayType(method.Module.TypeSystem.Int32), 2)));
RejectAddress("Name", (address, _) => address.Name = "Get");
RejectAddress("Static", (address, _) => address.HasThis = false);
RejectAddress("VarArg", (address, _) => address.CallingConvention = MethodCallingConvention.VarArg);
RejectAddress("ByValue", (address, types) => address.ReturnType = types.Int32);
RejectAddress("Element", (address, types) => address.ReturnType = new ByReferenceType(types.UInt32));
RejectAddress("Index", (address, types) => address.Parameters[0].ParameterType = types.Int64);
RejectAddress("LiveIndex", (address, types) => address.Parameters[0].ParameterType = types.Int64, dead: false);
RejectAddress("Rank", (address, _) => address.Parameters.RemoveAt(1));
RejectAddress("LowerBound", (address, _) =>
    ((ArrayType)address.DeclaringType).Dimensions[0] = new ArrayDimension(1, null));
RejectAddress("Size", (address, _) =>
    ((ArrayType)address.DeclaringType).Dimensions[0] = new ArrayDimension(0, 3));

// Roslyn supplies the FieldDef and modreq(IsVolatile). Only the method body needs unreachable CIL.
static FieldDefinition Signal(MethodDefinition method) => method.DeclaringType.Fields.Single(f => f.Name == "Signal");
static Instruction[] ReadSignal(FieldReference field) =>
    [VolatilePrefix(), Instruction.Create(OpCodes.Ldsfld, field), Instruction.Create(OpCodes.Pop)];
static Instruction[] WriteSignal(FieldReference field) =>
    [Instruction.Create(OpCodes.Ldc_I4_1), VolatilePrefix(), Instruction.Create(OpCodes.Stsfld, field)];
CheckPrefixBody("DeadVolatileInteger", true, null, method =>
    [.. ReadSignal(Signal(method)), .. WriteSignal(Signal(method))]);
CheckPrefixBody("LiveVolatileRead", false, "volatile.", method => ReadSignal(Signal(method)));
CheckPrefixBody("LiveVolatileWrite", false, "volatile.", method => WriteSignal(Signal(method)));
CheckPrefixBody("DeadCallbackField", true, null, method =>
    [Instruction.Create(OpCodes.Ldsfld, method.DeclaringType.Fields.Single(f => f.Name == "Callback")),
        Instruction.Create(OpCodes.Pop)]);

const string modifiedAccess = "Unsupported modified field access";
foreach (var opcode in new[] { OpCodes.Ldsfld, OpCodes.Stsfld, OpCodes.Ldsflda, OpCodes.Ldtoken })
    CheckPrefixBody("BareVolatile" + opcode.Code, true, modifiedAccess, method =>
        [.. ReadSignal(Signal(method)), Instruction.Create(opcode, Signal(method))]);
CheckPrefixBody("VolatileMemberRef", true, modifiedAccess, method =>
{
    var field = Signal(method);
    return ReadSignal(new FieldReference(field.Name, field.FieldType, field.DeclaringType));
});
CheckPrefixBody("VolatileGenericOwner", true, modifiedAccess, method =>
{
    var owner = new TypeDefinition("Examples", "Flags`1", Mono.Cecil.TypeAttributes.Public,
        method.Module.TypeSystem.Object);
    owner.GenericParameters.Add(new GenericParameter("T", owner));
    method.Module.Types.Add(owner);
    var signal = Signal(method);
    var field = new FieldDefinition(signal.Name, signal.Attributes, signal.FieldType);
    owner.Fields.Add(field);
    return ReadSignal(field);
});
void RejectSignal(string name, Action<FieldDefinition, RequiredModifierType> mutate) =>
    CheckPrefixBody(name, true, modifiedAccess, method =>
    {
        var field = Signal(method);
        mutate(field, (RequiredModifierType)field.FieldType);
        return ReadSignal(field);
    });
RejectSignal("VolatileInstance", (field, _) => field.IsStatic = false);
RejectSignal("VolatileReadonly", (field, _) => field.IsInitOnly = true);
RejectSignal("VolatileLiteral", (field, _) => field.IsLiteral = true);
RejectSignal("VolatileLong", (field, modifier) =>
    field.FieldType = new RequiredModifierType(modifier.ModifierType, field.Module.TypeSystem.Int64));
RejectSignal("VolatileOptional", (field, modifier) =>
    field.FieldType = new OptionalModifierType(modifier.ModifierType, modifier.ElementType));
RejectSignal("VolatileRepeated", (field, modifier) =>
    field.FieldType = new RequiredModifierType(modifier.ModifierType, modifier));
RejectSignal("VolatileWrongName", (_, modifier) => modifier.ModifierType.Name = "Other");
RejectSignal("VolatileFlattened", (_, modifier) =>
{
    var marker = modifier.ModifierType;
    marker.Name = marker.FullName;
    marker.Namespace = "";
});
RejectSignal("VolatileWrongScope", (field, modifier) =>
{
    var scope = new AssemblyNameReference("System.Runtime", new Version(11, 0, 0, 0));
    field.Module.AssemblyReferences.Add(scope);
    modifier.ModifierType.Scope = scope;
});
RejectSignal("VolatileOlderMarker", (field, modifier) =>
{
    var runtime = (AssemblyNameReference)modifier.ModifierType.Scope;
    var older = new AssemblyNameReference(runtime.Name, new Version(10, 0, 0, 0))
    {
        PublicKeyToken = runtime.PublicKeyToken
    };
    field.Module.AssemblyReferences.Add(older);
    modifier.ModifierType.Scope = older;
});
RejectSignal("VolatileLocalMarker", (field, modifier) =>
{
    var marker = new TypeDefinition(modifier.ModifierType.Namespace, modifier.ModifierType.Name,
        Mono.Cecil.TypeAttributes.Public, field.Module.TypeSystem.Object);
    field.Module.Types.Add(marker);
    modifier.ModifierType = marker;
});
CheckPrefixBody("LiveStrayEndfinally", false, "IL_0000 endfinally outside a finally handler",
    _ => [Instruction.Create(OpCodes.Endfinally)]);
CheckPrefixBody("DeadStrayEndfinally", true, "IL_0007 endfinally outside a finally handler",
    _ => [Instruction.Create(OpCodes.Ldc_I4, 0xDC), Instruction.Create(OpCodes.Pop),
        Instruction.Create(OpCodes.Endfinally)]);
CheckPrefixBody("PrefixHandlerEntry", true, "a boundary after a prefix", method =>
{
    var access = Access(VolatilePrefix());
    var resume = Instruction.Create(OpCodes.Endfinally);
    method.Body.ExceptionHandlers.Add(new ExceptionHandler(ExceptionHandlerType.Finally)
    {
        TryStart = access[0], TryEnd = access[2], HandlerStart = access[2], HandlerEnd = null
    });
    return [.. access, resume];
});

// Prefixes are attached to instructions; control flow cannot bypass them.
foreach (var mutation in new[] { "zero", "three", "eight", "target", "duplicate", "branch", "switch", "count64", "native-count", "value64" })
{
    var output = Path.Combine(root, "Reject-" + mutation);
    Directory.CreateDirectory(output);
    var dll = Path.Combine(output, "Examples.dll");
    string selector;
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var method = module.GetType("Examples.Blocks").Methods.Single(m => m.Name == "Fill");
        var call = method.Body.Instructions.Single(i => i.OpCode.Code == Code.Call);
        call.OpCode = OpCodes.Initblk;
        call.Operand = null;
        var prefix = Instruction.Create(OpCodes.Unaligned, (byte)(mutation switch { "zero" => 0, "three" => 3, "eight" => 8, _ => 1 }));
        var il = method.Body.GetILProcessor();
        il.InsertBefore(call, prefix);
        switch (mutation)
        {
            case "target": il.InsertAfter(prefix, Instruction.Create(OpCodes.Nop)); break;
            case "duplicate": il.InsertBefore(prefix, Instruction.Create(OpCodes.Unaligned, (byte)1)); break;
            case "branch": il.InsertBefore(prefix, Instruction.Create(OpCodes.Br, call)); break;
            case "switch": il.InsertBefore(prefix, Instruction.Create(OpCodes.Switch, new[] { call })); break;
            case "count64": method.Parameters[2].ParameterType = module.TypeSystem.UInt64; break;
            case "native-count": method.Parameters[2].ParameterType = module.TypeSystem.UIntPtr; break;
            case "value64": method.Parameters[1].ParameterType = module.TypeSystem.UInt64; break;
        }
        selector = method.FullName;
        module.Write(dll);
    }
    var result = Execute(Extract("extract", dll, "Examples", selector, output));
    var expected = mutation is "branch" or "switch" ? "Branch enters the instruction after a prefix" :
        mutation is "count64" or "native-count" or "value64" ? "Unsupported block memory operand types" : "malformed unaligned prefix";
    if (result.Code == 0 || !result.Output.Contains(expected) || File.Exists(Path.Combine(output, "Extracted.lean")))
        throw new InvalidOperationException("Incorrect block metadata rejection: " + mutation + "\n" + result.Output);
    Console.WriteLine("PASS rejection: " + mutation);
}

queue.Flush();

Console.WriteLine($"PASS {cases} block memory checks and universal overrun rejection");

delegate void FillBlock(ref byte destination, byte value, uint count);
delegate void CopyBlock(ref byte destination, ref byte source, uint count);
delegate uint ReadBlock(ref byte source);
