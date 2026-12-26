#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include PreparedLeanFixtures.cs
#:include RejectedEvidence.cs
#:include GeneratedEvidence.cs

using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;

const string arrayType = "Examples.StaticArrays";
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/StaticArrays");
Directory.CreateDirectory(root);
var rejected = new RejectedEvidence(root);
var evidence = new GeneratedEvidence(root, args.Contains("--measure", StringComparer.Ordinal));
var runtime = Assembly.Load(File.ReadAllBytes(assembly)).GetType(arrayType)!;
RequireLeanFixtures("CIL.Extraction.Translation", "CIL.SymbolicExecution");

string[] Extract(string dll, string method, string output, bool assume = true) =>
    ["dotnet", ExtractorPath, "extract", dll, "StaticArrays::" + method, output,
        .. assume ? new[] { "--assume-initialized", arrayType } : []];

static string Expected(object value) => value switch
{
    ulong word => ".i64 " + word,
    _ => ".i32 " + unchecked((uint)Convert.ToInt32(value, System.Globalization.CultureInfo.InvariantCulture))
};

// Each load is compared with the runtime at the last element, so every array's full extent is read.
foreach (var (name, index) in new (string, int?)[]
{
    ("ReadTable", 9), ("ReadZeros", 31), ("ReadWords", 1), ("ReadSigned", 0), ("ReadSparse", 3),
    ("TableLength", null), ("ZerosLength", null), ("FirstOf", null)
})
{
    var output = Path.Combine(root, name);
    Run(Extract(assembly, name + (index is null ? "()" : "(int)"), output));
    var source = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
    object[]? arguments = index is { } i ? [i] : null;
    var argument = index is { } at ? $"[.scalar (.i32 {at})]" : "[]";
    var proof = Path.Combine(root, name + ".lean");
    File.WriteAllText(proof, source + $$"""

        theorem array_value :
            (CIL.Safety.invoke Extracted.program 32 0 {{argument}} CIL.Extraction.initializerMemory).map
              Prod.snd = .ok [.scalar ({{Expected(runtime.GetMethod(name)!.Invoke(null, arguments)!)}})] := rfl
        #print axioms array_value
        """);
    evidence.Add(proof, "PASS runtime and certified array element: " + name);
}

evidence.Check();

void Reject(string name, string dll, string method, string marker, bool assume = true)
{
    var result = Execute(Extract(dll, method, Path.Combine(root, "Reject-" + name), assume));
    if (result.Code == 0 || !result.Output.Contains(marker, StringComparison.Ordinal))
        throw new Exception("Incorrect static array rejection: " + name + "\n" + result.Output);
    Console.WriteLine("PASS static array rejection: " + name);
}

Reject("unassumed", assembly, "ReadTable(int)", "Unsupported static initialisation", assume: false);
Reject("thread-static read", assembly, "ReadPerThread()", "A [ThreadStatic] field holds a per-thread value");
Reject("thread-static array", assembly, "Buffer()", "A [ThreadStatic] field holds a per-thread value");
Reject("thread-static write", assembly, "WritePerThread(int)", "Static fields are written only by their static");
Reject("string array", assembly, "NamesLength()", "Unsupported field type: System.String[]");
Reject("struct array", assembly, "StructsLength()", "Unsupported field type: Examples.Word256[]");
Reject("multidimensional array", assembly, "GridLength()", "Unsupported field type: System.Int32[0...,0...]");
Reject("generic type array", assembly, "GenericLength()", "Unsupported static field load: T[]");

const string used = "Its array has an unsupported use";
// Each mutation must be rejected unless it only changes the elements through a direct store.
foreach (var (name, fieldName, method, marker) in new[]
{
    ("loaded", "Table", "ReadTable(int)", "It is loaded during initialization"),
    ("length", "Table", "ReadTable(int)", "Its value is not a new array of constant length"),
    ("size", "Table", "ReadTable(int)", "is not filled by InitializeArray from data of its size"),
    ("initializer scope", "Table", "ReadTable(int)", "is not filled by InitializeArray from data of its size"),
    ("operands", "Table", "ReadTable(int)", "Its array element store has non-constant operands"),
    ("mixed", "Table", "ReadTable(int)", "Its array is filled by InitializeArray together with other fills"),
    ("mutable", "Table", "ReadTable(int)", "Unsupported static field load"),
    ("thread-static", "Table", "ReadTable(int)", "A [ThreadStatic] field holds a per-thread value"),
    ("public", "Table", "ReadTable(int)", "It is not private"),
    ("internals-visible", "Table", "ReadTable(int)", "It is not private"),
    ("element store", "Table", "ReadTable(int)", ""),
    ("store and escape", "Table", "ReadTable(int)", used),
    ("escape", "Table", "ReadTable(int)", used),
    ("index operand", "Table", "ReadTable(int)", used),
    ("span length operand", "Table", "ReadTable(int)", used),
    ("unsafe accessor", "Table", "ReadTable(int)", "Its module declares an [UnsafeAccessor] method"),
    ("address", "Table", "ReadTable(int)", used),
    ("other initializer", "Table", "ReadTable(int)", used),
    ("twice", "Table", "ReadTable(int)", "The static constructor stores it 2 times"),
    ("conditional", "Table", "ReadTable(int)", "Control flow precedes its store"),
    ("element type", "Table", "ReadTable(int)", "Its value is not a new array of constant length"),
    ("oversized", "Table", "ReadTable(int)", "Its array length 1048577 is negative or exceeds 1048576 bytes"),
    ("out of bounds", "Signed", "ReadSigned(int)", "Its array element store is out of bounds"),
    ("narrow store", "Words", "ReadWords(int)", "Its array element store does not match its element type")
})
{
    var dll = Path.Combine(root, name.Replace(' ', '-') + ".dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var type = module.GetType(arrayType);
        var field = type.Fields.Single(field => field.Name == fieldName);
        var code = type.Methods.Single(method => method.IsConstructor && method.IsStatic).Body;
        var il = code.GetILProcessor();
        var store = code.Instructions.Single(instruction => instruction.OpCode.Code == Code.Stsfld &&
            ((FieldReference)instruction.Operand).Name == field.Name);
        var allocation = code.Instructions.Last(instruction => instruction.Offset < store.Offset &&
            instruction.OpCode.Code == Code.Newarr);
        var length = allocation.Previous;
        MethodDefinition Added(string added, TypeReference returned, TypeDefinition? owner = null)
        {
            var method = new MethodDefinition(added, Mono.Cecil.MethodAttributes.Public |
                Mono.Cecil.MethodAttributes.Static, returned);
            (owner ?? type).Methods.Add(method);
            return method;
        }
        switch (name)
        {
            case "loaded":
                il.InsertAfter(store, Instruction.Create(OpCodes.Pop));
                il.InsertAfter(store, Instruction.Create(OpCodes.Ldsfld, field));
                break;
            case "length":
                il.InsertAfter(length, Instruction.Create(OpCodes.Add));
                il.InsertAfter(length, Instruction.Create(OpCodes.Ldc_I4_0));
                break;
            case "size":
                il.Replace(length, Instruction.Create(OpCodes.Ldc_I4_S, (sbyte)11));
                break;
            case "initializer scope":
                // Only the declaring type's assembly differs: another one the module references.
                var initialize = code.Instructions.Single(instruction => instruction.Offset > allocation.Offset &&
                    instruction.Offset < store.Offset && instruction.OpCode.Code == Code.Call);
                var runtimeCall = (MethodReference)initialize.Operand;
                var helpers = runtimeCall.DeclaringType;
                var lookalike = new TypeReference(helpers.Namespace, helpers.Name, module,
                    module.AssemblyReferences.First(reference => reference.Name != "System.Runtime"));
                var copied = new MethodReference(runtimeCall.Name, runtimeCall.ReturnType, lookalike)
                    { HasThis = runtimeCall.HasThis };
                foreach (var parameter in runtimeCall.Parameters)
                    copied.Parameters.Add(new ParameterDefinition(parameter.ParameterType));
                initialize.Operand = copied;
                break;
            case "operands" or "mixed":
                foreach (var pushed in new[] { OpCodes.Dup, OpCodes.Ldc_I4_0, OpCodes.Ldc_I4_5 })
                    il.InsertBefore(store, Instruction.Create(pushed));
                if (name == "operands") il.InsertBefore(store, Instruction.Create(OpCodes.Ldc_I4_0));
                il.InsertBefore(store, Instruction.Create(OpCodes.Stelem_I1));
                break;
            case "mutable":
                field.IsInitOnly = false;
                break;
            case "thread-static":
                // A readonly field's constructor value is not its value on another thread.
                field.CustomAttributes.Add(new CustomAttribute(
                    module.ImportReference(typeof(ThreadStaticAttribute).GetConstructor(Type.EmptyTypes))));
                break;
            case "public":
                field.IsPublic = true;
                break;
            case "internals-visible":
                field.IsAssembly = true;
                module.Assembly.CustomAttributes.Add(new CustomAttribute(module.ImportReference(
                    typeof(System.Runtime.CompilerServices.InternalsVisibleToAttribute)
                        .GetConstructor([typeof(string)])))
                {
                    ConstructorArguments = { new CustomAttributeArgument(module.TypeSystem.String, "Other") }
                });
                break;
            case "element store" or "store and escape":
                var writer = Added("WriteTable", module.TypeSystem.Void).Body.GetILProcessor();
                writer.Emit(OpCodes.Ldsfld, field);
                writer.Emit(OpCodes.Ldc_I4_0);
                writer.Emit(OpCodes.Ldc_I4_0);
                writer.Emit(OpCodes.Stelem_I1);
                writer.Emit(OpCodes.Ret);
                if (name == "store and escape") goto case "escape";
                break;
            case "escape":
                var getter = Added("Get", field.FieldType).Body.GetILProcessor();
                getter.Emit(OpCodes.Ldsfld, field);
                getter.Emit(OpCodes.Ret);
                break;
            case "index operand" or "span length operand":
                // The array consumed by a permitted instruction, but not in its array operand.
                var misuse = Added("Misuse", module.TypeSystem.Void).Body.GetILProcessor();
                if (name == "index operand")
                {
                    misuse.Emit(OpCodes.Ldnull);
                    misuse.Emit(OpCodes.Ldsfld, field);
                    misuse.Emit(OpCodes.Ldelem_U1);
                }
                else
                {
                    var span = (GenericInstanceType)type.Methods.Single(method => method.Name == "FirstOf").Body
                        .Instructions.Select(instruction => instruction.Operand).OfType<MethodReference>()
                        .Single(method => method.Name == "op_Implicit").DeclaringType;
                    var constructor = new MethodReference(".ctor", module.TypeSystem.Void, span) { HasThis = true };
                    constructor.Parameters.Add(new ParameterDefinition(new ArrayType(module.TypeSystem.Byte)));
                    constructor.Parameters.Add(new ParameterDefinition(module.TypeSystem.Int32));
                    constructor.Parameters.Add(new ParameterDefinition(module.TypeSystem.Int32));
                    misuse.Emit(OpCodes.Ldnull);
                    misuse.Emit(OpCodes.Ldc_I4_0);
                    misuse.Emit(OpCodes.Ldsfld, field);
                    misuse.Emit(OpCodes.Newobj, constructor);
                }
                misuse.Emit(OpCodes.Pop);
                misuse.Emit(OpCodes.Ret);
                break;
            case "unsafe accessor":
                // `[UnsafeAccessor(UnsafeAccessorKind.StaticField, Name = "Table")] static extern ref byte[] F(...)`
                // reaches the private field from code the scan does not see.
                var accessor = Added("TableAccessor", new ByReferenceType(field.FieldType));
                accessor.ImplAttributes |= Mono.Cecil.MethodImplAttributes.InternalCall;
                accessor.Body = null;
                accessor.Parameters.Add(new ParameterDefinition(module.TypeSystem.Object));
                var kind = typeof(System.Runtime.CompilerServices.UnsafeAccessorKind);
                accessor.CustomAttributes.Add(new CustomAttribute(module.ImportReference(
                    typeof(System.Runtime.CompilerServices.UnsafeAccessorAttribute).GetConstructor([kind])))
                {
                    ConstructorArguments =
                    {
                        new CustomAttributeArgument(module.ImportReference(kind),
                            (int)System.Runtime.CompilerServices.UnsafeAccessorKind.StaticField)
                    },
                    Properties =
                    {
                        new Mono.Cecil.CustomAttributeNamedArgument("Name",
                            new CustomAttributeArgument(module.TypeSystem.String, field.Name))
                    }
                });
                break;
            case "address":
                var reader = type.Methods.Single(method => method.Name == "ReadTable").Body;
                var load = reader.Instructions.Single(instruction => instruction.OpCode.Code == Code.Ldsfld);
                reader.GetILProcessor().InsertAfter(load, Instruction.Create(OpCodes.Ldind_Ref));
                load.OpCode = OpCodes.Ldsflda;
                break;
            case "other initializer":
                // Another type's static constructor, which the closure of this one's calls does not reach, writes
                // an element while this one runs: `static readonly int T = Other.V`.
                var other = new TypeDefinition("", "Other", Mono.Cecil.TypeAttributes.NestedPrivate |
                    Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
                type.NestedTypes.Add(other);
                var value = new FieldDefinition("V", Mono.Cecil.FieldAttributes.Assembly |
                    Mono.Cecil.FieldAttributes.Static | Mono.Cecil.FieldAttributes.InitOnly, module.TypeSystem.Int32);
                other.Fields.Add(value);
                var initializer = new MethodDefinition(".cctor", Mono.Cecil.MethodAttributes.Private |
                    Mono.Cecil.MethodAttributes.Static | Mono.Cecil.MethodAttributes.SpecialName |
                    Mono.Cecil.MethodAttributes.RTSpecialName | Mono.Cecil.MethodAttributes.HideBySig,
                    module.TypeSystem.Void);
                other.Methods.Add(initializer);
                var writes = initializer.Body.GetILProcessor();
                writes.Emit(OpCodes.Ldsfld, field);
                writes.Emit(OpCodes.Ldc_I4_0);
                writes.Emit(OpCodes.Ldc_I4_S, (sbyte)9);
                writes.Emit(OpCodes.Stelem_I1);
                writes.Emit(OpCodes.Ldc_I4_1);
                writes.Emit(OpCodes.Stsfld, value);
                writes.Emit(OpCodes.Ret);
                var copy = new FieldDefinition("T", Mono.Cecil.FieldAttributes.Private |
                    Mono.Cecil.FieldAttributes.Static | Mono.Cecil.FieldAttributes.InitOnly, module.TypeSystem.Int32);
                type.Fields.Add(copy);
                var end = code.Instructions.Last();
                il.InsertBefore(end, Instruction.Create(OpCodes.Ldsfld, value));
                il.InsertBefore(end, Instruction.Create(OpCodes.Stsfld, copy));
                break;
            case "twice":
                il.InsertBefore(store, Instruction.Create(OpCodes.Dup));
                il.InsertAfter(store, Instruction.Create(OpCodes.Stsfld, field));
                break;
            case "conditional":
                var first = code.Instructions[0];
                il.InsertBefore(first, Instruction.Create(OpCodes.Ldc_I4_0));
                il.InsertBefore(first, Instruction.Create(OpCodes.Brtrue, first));
                break;
            case "element type":
                allocation.Operand = module.TypeSystem.SByte;
                break;
            case "oversized":
                il.Replace(length, Instruction.Create(OpCodes.Ldc_I4, (1 << 20) + 1));
                break;
            case "out of bounds":
                var index = code.Instructions.Last(instruction => instruction.Offset < store.Offset &&
                    instruction.OpCode.Code == Code.Ldc_I4_1);
                il.Replace(index, Instruction.Create(OpCodes.Ldc_I4_2));
                break;
            default:
                // stelem.i1 of one byte into a ulong[] in place of InitializeArray.
                var token = allocation.Next.Next;
                il.Replace(token.Next, Instruction.Create(OpCodes.Stelem_I1));
                il.Replace(token, Instruction.Create(OpCodes.Ldc_I4_1));
                il.InsertBefore(allocation.Next.Next, Instruction.Create(OpCodes.Ldc_I4_0));
                break;
        }
        module.Write(dll);
    }
    if (name == "element store")
    {
        var output = Path.Combine(root, "WritableTable");
        Run(Extract(dll, method, output));
        var manifest = File.ReadAllText(Path.Combine(output, "identity.json"));
        using var identity = System.Text.Json.JsonDocument.Parse(manifest);
        if (identity.RootElement.GetProperty("opaqueStaticValues").EnumerateArray().Single().GetString()
            != "System.Byte[] Examples.StaticArrays::Table")
            throw new Exception("An element store must invalidate the computed table contents");
    }
    else Reject(name, dll, method, marker);
}

// The emitted element and byte count are rechecked against the field's type, and every element against the
// rerun constructor code, by Lean.
var original = File.ReadAllText(Path.Combine(root, "ReadSigned", "Extracted.lean"));
foreach (var (name, before, after) in new[]
{
    ("element", "array := some .signed16", "array := some .unsigned16"),
    ("length", "(BitVec.ofNat 8 2), (BitVec.ofNat 8 0)], array", "(BitVec.ofNat 8 2)], array"),
    ("element value", "(BitVec.ofNat 8 2), (BitVec.ofNat 8 0)], array",
        "(BitVec.ofNat 8 3), (BitVec.ofNat 8 0)], array")
})
{
    if (!original.Contains(before, StringComparison.Ordinal)) throw new Exception("Missing tamper target: " + name);
    var proof = Path.Combine(root, "Forged-" + name + ".lean");
    File.WriteAllText(proof, original.Replace(before, after, StringComparison.Ordinal));
    rejected.Add(proof, "PASS Lean static array evidence rejects a forged " + name, "MethodDecodeError.liveHole");
}
rejected.Check();
