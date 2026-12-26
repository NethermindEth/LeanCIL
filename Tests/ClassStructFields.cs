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
#:include GeneratedEvidence.cs
#:include RejectedEvidence.cs

using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;

// A struct-typed field of a class instance has a zeroed allocation of its own: loads and stores copy its bytes,
// its address is the start of that allocation, so a span over it or a pointer past it is bounded by the field,
// and the address of a primitive class field is still refused.
using var verification = new Program();
var assembly = At("Examples/Assembly/bin/Examples.dll");
var root = At("artifacts/ClassStructFields");
Directory.CreateDirectory(root);
RuntimeChecks(Assembly.Load(File.ReadAllBytes(assembly)));

const ulong low1 = 578437695752307201, high1 = 1157159078456920585;
const ulong low3 = 1735880461161533969, high3 = 2314601843866147353;
const string holder = ".object (.address ⟨0, 0⟩)";
const string other = ".object (.address ⟨2, 0⟩)";
string Run(string arguments, string memory = "memory") =>
    $"(CIL.Safety.invoke Extracted.program 64 0 [{arguments}] {memory}).map Prod.snd";
string Word(ulong value) => $".ok [.scalar (.i64 {value})]";
var cases = new (string Name, string Selector, string[] Claims)[]
{
    ("HighOf", "ClassStructFields::HighOf(Examples.KeyHolder)",
    [
        $"{Run(holder)} = {Word(high1)}",
        $"{Run(other)} = {Word(high3)}",
        $"{Run(".object .null")} = .error ⟨0, 1, .thrown .nullReference⟩"
    ]),
    ("CopyHigh", "ClassStructFields::CopyHigh(Examples.KeyHolder)", [$"{Run(holder)} = {Word(high1)}"]),
    ("Store", "ClassStructFields::Store(Examples.KeyHolder,Examples.KeyHolder)",
    [
        $"{Run($"{holder}, {other}")} = {Word(low3)}",
        $"{Run($"{other}, {holder}")} = {Word(low1)}"
    ]),
    ("ByteAt", "ClassStructFields::ByteAt(Examples.KeyHolder,System.Int32)",
    [
        $"{Run($"{holder}, .scalar (.i32 0)")} = .ok [.scalar (.i32 1)]",
        $"{Run($"{holder}, .scalar (.i32 15)")} = .ok [.scalar (.i32 16)]",
        $"{Run($"{holder}, .scalar (.i32 16)")} = .error ⟨0, 7, .thrown .indexOutOfRange⟩"
    ]),
    // The word past the key is `Count` at run time, but the field's own allocation ends at the key.
    ("PastField", "ClassStructFields::PastField(Examples.KeyHolder)",
        [$"{Run(holder)} = .error ⟨0, 5, .memory .outsideAllocation (.address ⟨1, 16⟩) 8⟩"]),
    ("Fresh", "ClassStructFields::Fresh(System.UInt64)",
        [$"{Run(".scalar (.i64 5)", "CIL.Safety.Memory.empty")} = {Word(5)}"])
};
var queue = new GeneratedQueue(verification, assembly);
foreach (var (name, selector, claims) in cases)
{
    var output = Path.Combine(root, name);
    Directory.CreateDirectory(output);
    var proof = Path.Combine(output, "Proof.lean");
    File.WriteAllText(proof, $$"""
        import Extracted
        import CIL.Safety.StepComposition
        namespace ExampleProof
        /-- Instances of `Examples.KeyHolder`, which derives from System.Object directly. -/
        def holderType : CIL.Safety.RuntimeType :=
          ⟨.object "Examples, Version=1.0.0.0, Culture=neutral, PublicKeyToken=null" "Examples.KeyHolder", []⟩
        /-- Holders 0 and 2 whose keys are allocations 1 and 3, as `newobj` leaves them. Key byte `i` holds
            `i + 1` in the first key and `i + 17` in the second. -/
        def memory : CIL.Safety.Memory := { CIL.Safety.Memory.empty with
          allocations := fun identity =>
            if identity == 0 || identity == 2 then some ⟨.object holderType, ⟨16, 8, []⟩, true, [16]⟩
            else if identity == 1 || identity == 3 then some ⟨.managedHeap, ⟨16, 8, []⟩, true, [16]⟩
            else none
          cells := fun identity offset => ⟨BitVec.ofNat 8
            (if identity == 1 then offset + 1 else if identity == 3 then offset + 17 else 0), true⟩
          views := [⟨0, 0, 16, true, true⟩, ⟨1, 0, 16, true, true⟩, ⟨2, 0, 16, true, true⟩,
            ⟨3, 0, 16, true, true⟩]
          slots := fun identity offset =>
            if offset == 0 && identity == 0 then .address ⟨1, 0⟩
            else if offset == 0 && identity == 2 then .address ⟨3, 0⟩ else .null
          nextIdentity := 4 }
        /-- The struct field's own allocation holds its bytes and bounds its address. -/
        theorem correctness :
        {{string.Join(" ∧\n", claims)}} := by and_intros <;> rfl
        #print axioms correctness
        end ExampleProof
        """);
    queue.Add(new(selector, proof, output), () => Console.WriteLine($"PASS struct class field: {name}"));
}
queue.Flush();

// The address of a primitive class field is still refused: its slot has no storage the model can bound.
var rejected = Path.Combine(root, "Reject-wordAddress");
Directory.CreateDirectory(rejected);
var rejectedAssembly = Path.Combine(rejected, "Examples.dll");
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var count = module.GetType("Examples.KeyHolder").Fields.Single(field => field.Name == "Count");
    var high = module.GetType("Examples.ClassStructFields").Methods.Single(method => method.Name == "HighOf");
    var address = high.Body.Instructions.Single(instruction => instruction.OpCode == OpCodes.Ldflda);
    var load = high.Body.Instructions.Single(instruction => instruction.OpCode == OpCodes.Ldfld);
    var editor = high.Body.GetILProcessor();
    editor.Replace(address, editor.Create(OpCodes.Ldflda, count));
    editor.Replace(load, editor.Create(OpCodes.Ldind_I8));
    module.Write(rejectedAssembly);
}
var result = Execute(["dotnet", ExtractorPath, "extract", rejectedAssembly,
    "ClassStructFields::HighOf(Examples.KeyHolder)", rejected]);
if (result.Code != 1 || File.Exists(Path.Combine(rejected, "Extracted.lean")) ||
    !result.Output.Contains("Unsupported field address on a class instance: System.UInt64 Examples.KeyHolder::Count",
        StringComparison.Ordinal))
    throw new InvalidOperationException("Incorrect primitive class field address rejection\n" + result.Output);
Console.WriteLine("PASS rejection: primitive class field address");

partial class Program
{
    // The runtime agrees with every modelled case that returns.
    static void RuntimeChecks(Assembly examples)
    {
        var keyType = examples.GetType("Examples.HeldKey")!;
        var holderType = examples.GetType("Examples.KeyHolder")!;
        var fields = examples.GetType("Examples.ClassStructFields")!;
        object Holder(ulong low, ulong high)
        {
            var key = Activator.CreateInstance(keyType)!;
            keyType.GetField("Low")!.SetValue(key, low);
            keyType.GetField("High")!.SetValue(key, high);
            var instance = Activator.CreateInstance(holderType)!;
            holderType.GetField("Key")!.SetValue(instance, key);
            return instance;
        }
        object? Call(string name, params object?[] arguments) => fields.GetMethod(name)!.Invoke(null, arguments);
        var first = Holder(578437695752307201, 1157159078456920585);
        var second = Holder(1735880461161533969, 2314601843866147353);
        var outOfRange = false;
        try { Call("ByteAt", first, 16); }
        catch (TargetInvocationException error) when (error.InnerException is IndexOutOfRangeException)
        {
            outOfRange = true;
        }
        if ((ulong)Call("HighOf", first)! != 1157159078456920585 ||
            (ulong)Call("CopyHigh", first)! != 1157159078456920585 ||
            (byte)Call("ByteAt", first, 0)! != 1 || (byte)Call("ByteAt", first, 15)! != 16 || !outOfRange ||
            (ulong)Call("Fresh", 5UL)! != 5 || (ulong)Call("Store", first, second)! != 1735880461161533969)
            throw new Exception("Runtime struct field access differs from the modelled cases");
    }
}
