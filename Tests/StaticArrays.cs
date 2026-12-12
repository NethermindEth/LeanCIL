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

// The model's storage is read-only, so a write into a constant table faults instead of changing it.
var write = Path.Combine(root, "WriteTable");
Run(Extract(assembly, "WriteTable()", write));
var writeProof = Path.Combine(root, "WriteTable.lean");
File.WriteAllText(writeProof, File.ReadAllText(Path.Combine(write, "Extracted.lean")) + """

    theorem array_write_faults :
        (CIL.Safety.invoke Extracted.program 32 0 [] CIL.Extraction.initializerMemory).toOption = none := rfl
    #print axioms array_write_faults
    """);
evidence.Add(writeProof, "PASS an element store into a static array faults");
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
foreach (var name in new[] { "loaded", "length", "size", "operands", "mixed", "mutable", "thread-static" })
{
    var dll = Path.Combine(root, name + ".dll");
    using (var module = ModuleDefinition.ReadModule(assembly))
    {
        var type = module.GetType(arrayType);
        var field = type.Fields.Single(field => field.Name == "Table");
        var code = type.Methods.Single(method => method.IsConstructor && method.IsStatic).Body;
        var il = code.GetILProcessor();
        var store = code.Instructions.Single(instruction => instruction.OpCode.Code == Code.Stsfld &&
            ((FieldReference)instruction.Operand).Name == field.Name);
        var length = code.Instructions[0];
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
            case "operands" or "mixed":
                foreach (var added in new[] { OpCodes.Dup, OpCodes.Ldc_I4_0, OpCodes.Ldc_I4_5 })
                    il.InsertBefore(store, Instruction.Create(added));
                if (name == "operands") il.InsertBefore(store, Instruction.Create(OpCodes.Ldc_I4_0));
                il.InsertBefore(store, Instruction.Create(OpCodes.Stelem_I1));
                break;
            case "mutable":
                field.IsInitOnly = false;
                break;
            default:
                // A readonly field's constructor value is not its value on another thread.
                field.CustomAttributes.Add(new CustomAttribute(
                    module.ImportReference(typeof(ThreadStaticAttribute).GetConstructor(Type.EmptyTypes))));
                break;
        }
        module.Write(dll);
    }
    Reject(name, dll, "ReadTable(int)", name switch
    {
        "loaded" => "It is loaded during initialization",
        "length" => "Its value is not a new array of constant length",
        "size" => "is not filled by InitializeArray from data of its size",
        "operands" => "Its array element store has non-constant operands",
        "mixed" => "Its array is filled by InitializeArray together with other fills",
        "mutable" => "Unsupported static field load",
        _ => "A [ThreadStatic] field holds a per-thread value"
    });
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
