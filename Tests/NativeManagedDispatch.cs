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
#:include GeneratedEvidence.cs
#:include RejectedEvidence.cs
#:include DispatchThrows.cs

using Mono.Cecil;
using Mono.Cecil.Cil;

var root = At("artifacts/NativeManagedDispatch");
Directory.CreateDirectory(root);
var dll = Path.Combine(root, "NativeManagedDispatch.dll");
string selector;
int loadPc;
int addPc;
using (var module = ModuleDefinition.ReadModule(At("Examples/Assembly/bin/Examples.dll")))
{
    var methods = module.GetType("Examples.NativeManagedDispatch").Methods;
    foreach (var method in methods)
    {
        var call = method.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Calli);
        if (call.Next?.OpCode.Code != Code.Ret) throw new InvalidOperationException("Missing terminal calli");
        method.Body.GetILProcessor().InsertBefore(call, Instruction.Create(OpCodes.Tail));
    }
    var dispatch = methods.Single(method => method.Name == "Dispatch");
    // Preserve the native load/store shape while retaining a numeric native local beside the target.
    dispatch.Body.Variables[0].VariableType = module.TypeSystem.IntPtr;
    var numeric = new VariableDefinition(module.TypeSystem.IntPtr);
    dispatch.Body.Variables.Add(numeric);
    var processor = dispatch.Body.GetILProcessor();
    var first = dispatch.Body.Instructions[0];
    processor.InsertBefore(first, Instruction.Create(OpCodes.Ldc_I4_7));
    processor.InsertBefore(first, Instruction.Create(OpCodes.Conv_I));
    processor.InsertBefore(first, Instruction.Create(OpCodes.Stloc, numeric));
    processor.InsertBefore(first, Instruction.Create(OpCodes.Ldloc, numeric));
    processor.InsertBefore(first, Instruction.Create(OpCodes.Pop));
    // A dead call with a different signature must leave the live table and numeric local intact.
    processor.Emit(OpCodes.Ldloc, numeric);
    processor.Emit(OpCodes.Calli, new CallSite(module.TypeSystem.Int32));
    processor.Emit(OpCodes.Ret);
    var instructions = dispatch.Body.Instructions;
    var load = instructions.Single(instruction => instruction.OpCode.Code == Code.Ldind_I);
    if (load.Previous?.OpCode.Code != Code.Add) throw new InvalidOperationException("Missing native table offset");
    loadPc = instructions.IndexOf(load);
    addPc = loadPc - 1;
    selector = dispatch.FullName;
    module.Write(dll);
}
CheckDispatchThrow(dll, selector, "System.Int32 Examples.NativeManagedDispatch::Repeat(System.Int32,System.Int32," +
    "System.Int64)", "InvalidOperationException");
var output = Path.Combine(root, "extracted");
Run(["dotnet", ExtractorPath, "extract", dll, selector, output]);
var source = File.ReadAllText(Path.Combine(output, "Extracted.lean"));
if (DefinedMethods(source).Length != 2)
    throw new InvalidOperationException("Native dispatch did not retain a bounded cyclic catalog");
var scalar = NarrowEvidence(source, "method0_scalars_validated");
var indirect = SingleLink(source, 0, ".indirect ");
var decode = $$"""

    open CIL CIL.Extraction in
    example :
        let code := Extracted.method0Closed.code
        let pc := {{indirect.Pc}}
        let before := rawBefore (fun index => code[index]?) pc
        ((code[pc]?).bind (Instruction.ofRaw? before) matches
          some (.calli _ true)) = true := by decide +kernel

    """;
var control = CheckedEvidenceControl(source, scalar, ["method0_scalars_validated"], 0);
var proof = $$"""
{{source}}
{{decode}}
{{control}}

open CIL CIL.Safety
private def nativeSignature : ManagedSignature :=
  ⟨Extracted.method1Closed.returnType, Extracted.method1Closed.parameters⟩
private def nativeIdentity : ManagedIdentity :=
  ⟨Extracted.method1Closed.owner, Extracted.method1Closed.token, []⟩
/-- The decoded calli accepts the handler's slot and refuses its identity paired with slot zero. -/
theorem native_catalog_binding :
    let records := Extracted.methodEvidence
    let changed := records.modify 0 fun item => { item with links := item.links.map fun entry =>
      if entry.1 == {{indirect.Pc}} then (entry.1, .indirect [⟨nativeIdentity, 0⟩]) else entry }
    let decode := Extraction.decodedProgram? Extracted.profile Extracted.environment
    decode records = some Extracted.program ∧ decode changed = none := by
  constructor <;> cil_kernel_rfl
#print axioms native_catalog_binding
private def nativeMemory : CIL.Safety.Memory :=
  { allocations := fun index => if index == 0 then
      some { kind := .immutableStatic, layout := ⟨8, 8, []⟩ } else none
    cells := fun _ _ => ⟨0, true⟩
    views := [⟨0, 0, 8, true, false⟩]
    nextIdentity := 1
    staticBindings := [(42, ⟨0, 0⟩)] }
private def nativeTable : MethodTable :=
  ⟨nativeSignature, some #[nativeIdentity], some ⟨42, 0⟩, 1, by decide⟩
private def nativeRun (table : MethodTable) (index : Nat) (marker : BitVec 64)
    (memory : CIL.Safety.Memory := nativeMemory) :=
  CIL.Safety.invoke Extracted.program 128 0
    [.methodTable table, .scalar (.i32 (BitVec.ofNat 32 index)), .scalar (.i32 5),
      .scalar (.i32 3), .scalar (.i64 marker)] memory
/-- A native table-selected handler revisits its indirect tail target before returning. -/
theorem native_cycle : (match nativeRun nativeTable 0 0 with
    | .ok (_, values) => some values | .error _ => none) = some [.scalar (.i32 8)] :=
  by decide +kernel
#print axioms native_cycle
/-- The same supplied native entry may terminate with its named modeled exception. -/
theorem native_throw : (match nativeRun nativeTable 0 (-1) with
    | .error fault => some fault.fault | .ok _ => none) =
      some (.thrown .invalidOperation) := by decide +kernel
#print axioms native_throw
/-- A numeric local beside the authenticated target keeps its ordinary scalar representation. -/
theorem numeric_local : Extracted.method0.localKinds[1]? = some .word64 := by decide +kernel
#print axioms numeric_local
/-- Native pointers cannot use managed-array length or indexing opcodes. -/
theorem native_not_array :
    Extraction.scalarTransfer Extracted.method0Closed ⟨0, 142, .none⟩
      [.nativeMethodTable nativeSignature] = none ∧
    Extraction.scalarTransfer Extracted.method0Closed ⟨0, 151, .none⟩
      [.word32, .nativeMethodTable nativeSignature] = none := by decide +kernel
#print axioms native_not_array
/-- Out-of-range and uninitialized table storage cannot manufacture callable identities. -/
theorem native_invalid_storage :
    (nativeRun nativeTable 1 0).isOk = false ∧
    (nativeRun nativeTable 0 0 { nativeMemory with cells := fun _ _ => ⟨0, false⟩ }).isOk = false :=
  by decide +kernel
#print axioms native_invalid_storage
/-- The catalog reauthenticates opaque identities obtained from supplied storage. -/
theorem native_forged_identity :
    (nativeRun
      { nativeTable with
        targets := some #[{ nativeIdentity with token := 0 }], counted := by decide }
      0 0).isOk = false := by decide +kernel
#print axioms native_forged_identity
""";
RequireLeanFixtures("CIL.Extraction.Translation", "CIL.SymbolicExecution", "Tests.NativeMethodTables");
var evidence = new GeneratedEvidence(root);
var path = Path.Combine(root, "NativeProof.lean");
File.WriteAllText(path, proof);
evidence.Add(path, "PASS native supplied-table cycle, exception, scalar local and storage checks");
var rejected = new RejectedEvidence(root);
// The decoder still reads the genuine body when a mutation changes the closed evidence.
string ChangeRaw(string narrowed, int pc, string field) =>
    ForgeClosedCode(narrowed, 0, $$"""modify {{pc}} (fun raw => { raw with {{field}} })""");
foreach (var (name, mutated) in new[]
{
    ("load-kind", ForgeDecodedInstruction(scalar, 0, loadPc, "fun _ => .ldind .i8")),
    ("raw-load", ChangeRaw(scalar, loadPc, "opcode := 76")),
    ("emitted-sub", ForgeDecodedInstruction(scalar, 0, addPc, "fun _ => .sub")),
    ("emitted-add-ovf", ForgeDecodedInstruction(scalar, 0, addPc, "fun _ => .add_ovf")),
    ("raw-sub", ChangeRaw(scalar, addPc, "opcode := 89")),
    ("raw-operand", ChangeRaw(scalar, addPc, "operand := .local 0")),
    ("input", scalar.Replace(".pointer (.primitive .intPtr)",
        ".pointer (.primitive .int64)", StringComparison.Ordinal))
})
{
    if (mutated == scalar) throw new InvalidOperationException("Ineffective native evidence mutation: " + name);
    var rejectedPath = Path.Combine(root, "Rejected-" + name + ".lean");
    File.WriteAllText(rejectedPath, mutated);
    rejected.Add(rejectedPath, "PASS independently rejected native dispatch evidence: " + name,
        "Extraction.ScalarFlowValid");
}
// No emitted instruction carries the table's signature; the call-site check binds the calli signature to the raw
// operand, so a changed signature is rejected there.
var calls = NarrowEvidence(source, "method0_calls_validated");
const string changeCall = """
    fun op => match op with
      | .calli signature tail => .calli { signature with result := .void } tail
      | _ => op
    """;
var changedCalls = ForgeDecodedInstruction(calls, 0, indirect.Pc, changeCall.ReplaceLineEndings(" "));
var signaturePath = Path.Combine(root, "Rejected-call-signature.lean");
File.WriteAllText(signaturePath, changedCalls);
rejected.Add(signaturePath, "PASS independently rejected native dispatch evidence: call-signature",
    "ManagedCallsValid");
var numericDll = Path.Combine(root, "NumericTarget.dll");
using (var module = ModuleDefinition.ReadModule(dll))
{
    var dispatch = module.GetType("Examples.NativeManagedDispatch").Methods.Single(method => method.Name == "Dispatch");
    var loadNative = dispatch.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Ldind_I);
    var processor = dispatch.Body.GetILProcessor();
    loadNative.OpCode = OpCodes.Pop;
    processor.InsertAfter(loadNative, Instruction.Create(OpCodes.Ldc_I8, 0L));
    module.Write(numericDll);
}
var numericResult = Execute(["dotnet", ExtractorPath, "extract", numericDll, selector, Path.Combine(root, "Numeric")]);
if (numericResult.Code == 0 || !numericResult.Output.Contains("authenticated pointer provenance", StringComparison.Ordinal))
    throw new InvalidOperationException("Numeric target provenance was accepted: " + numericResult.Output);
var commutedDll = Path.Combine(root, "Commuted.dll");
using (var module = ModuleDefinition.ReadModule(dll))
{
    var dispatch = module.GetType("Examples.NativeManagedDispatch").Methods.Single(method => method.Name == "Dispatch");
    var addition = dispatch.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Add);
    var tableArgument = dispatch.Body.Instructions.Single(instruction => instruction.OpCode.Code == Code.Ldarg_0);
    var processor = dispatch.Body.GetILProcessor();
    processor.Remove(tableArgument);
    processor.InsertBefore(addition, tableArgument);
    module.Write(commutedDll);
}
var commutedOutput = Path.Combine(root, "Commuted");
Run(["dotnet", ExtractorPath, "extract", commutedDll, selector, commutedOutput]);
var commuted = File.ReadAllText(Path.Combine(commutedOutput, "Extracted.lean"));
var commutedScalar = NarrowEvidence(commuted, "method0_scalars_validated");
var commutedProof = Path.Combine(root, "Commuted.lean");
File.WriteAllText(commutedProof, commuted + "\n" +
    CheckedEvidenceControl(commuted, commutedScalar, ["method0_scalars_validated"], 0) + "\n" + """

open CIL CIL.Extraction
/-- The commuted raw addition retains its authenticated native table kind. -/
theorem commuted_native_kind :
    scalarTransfer Extracted.method0Closed ⟨0, 88, .none⟩
      [.nativeMethodTable ⟨.void, []⟩, .native] =
        some [.nativeMethodTable ⟨.void, []⟩] ∧
    scalarTransfer Extracted.method0Closed ⟨0, 88, .none⟩
      [.nativeMethodTable ⟨.void, []⟩, .word64] = none := by decide +kernel
#print axioms commuted_native_kind
""");
evidence.Add(commutedProof, "PASS commuted native table extraction, certificate and exact offset kinds");
var wrongAddition = ChangeRaw(commutedScalar, addPc, "opcode := 89");
var wrongAdditionPath = Path.Combine(root, "Rejected-CommutedAddition.lean");
File.WriteAllText(wrongAdditionPath, wrongAddition);
rejected.Add(wrongAdditionPath, "PASS independently rejected commuted subtraction evidence",
    "Extraction.ScalarFlowValid");
evidence.Check();
rejected.Check();
