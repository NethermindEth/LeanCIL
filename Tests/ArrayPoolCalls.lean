import CIL.Extraction.RuntimeModels
import CIL.Extraction.Scalars
import CIL.Safety.ModelledCalls
import CIL.Safety.SymbolicExecution

/-!
# Exact pool member selection

Every supported closed element has the same three checked operations.
Wrong signatures, dispatch opcodes and redundant raw operand fields are rejected.
-/

namespace Tests.ArrayPoolCalls
open CIL CIL.Extraction

/-- The primitive element types represented by the checked array memory model. -/
private def elements : List (PrimitiveType × ArrayElement) :=
  [(.boolean, .boolean), (.char, .character), (.sbyte, .signed8), (.byte, .unsigned8),
   (.int16, .signed16), (.uint16, .unsigned16), (.int32, .signed32), (.uint32, .unsigned32),
   (.int64, .signed64), (.uint64, .unsigned64), (.intPtr, .nativeInt),
   (.uintPtr, .nativeUInt)]

/-- The complete closed reference of a pool operation. -/
private def method (operation : ArrayPoolOperation) (primitive : PrimitiveType) : MethodRef :=
  let signature := operation.signature (.primitive primitive)
  { owner := .apply arrayPoolHead (.primitive primitive)
    name := operation.name
    hasThis := operation != .shared
    genericArity := 0
    returnType := signature.returnType
    parameters := signature.parameters }

/-- Shared is static; Rent and Return preserve virtual dispatch and receiver checks. -/
private def opcode (operation : ArrayPoolOperation) : CallOpcode :=
  if operation == .shared then .call else .callvirt

/-- Every registered element selects all three operations using its closed owner. -/
theorem primitive_pool_models :
    elements.all (fun (primitive, element) =>
      [.shared, .rent, .release].all fun operation =>
        runtimeModel {} (opcode operation) (method operation primitive) ==
          some (.arrayPool operation element)) = true := by decide +kernel

#print axioms primitive_pool_models

/-- A malformed closed reference or an incorrect call opcode never selects a pool model. -/
theorem malformed_pool_models_rejected :
    elements.all (fun (primitive, _) =>
      [.shared, .rent, .release].all fun operation =>
        let reference := method operation primitive
        let wrongOpcode := if operation == .shared then CallOpcode.callvirt else .call
        let foreign := TypeExpr.apply (.objectConstructor "Foreign" "System.Buffers.ArrayPool`1")
          (.primitive primitive)
        let bad : List MethodRef := [
          { reference with hasThis := !reference.hasThis },
          { reference with genericArity := 1 },
          { reference with methodArguments := [.primitive .byte] },
          { reference with parameters := .void :: reference.parameters },
          { reference with returnType := .pointer .void },
          { reference with owner := foreign },
          method operation .double,
          method operation .single]
        (runtimeModel {} wrongOpcode reference).isNone &&
          bad.all (fun altered => (runtimeModel {} (opcode operation) altered).isNone)) = true := by
  decide +kernel

#print axioms malformed_pool_models_rejected

/-- The raw operand keeps the runtime declaration's owner parameter before substitution. -/
private def site (operation : ArrayPoolOperation) (primitive : PrimitiveType) : CallSite :=
  let name := match operation with
    | .shared => "get_Shared" | .rent => "Rent" | .release => "Return"
  let (result, parameters) := match operation with
    | .shared => ("System.Buffers.ArrayPool`1<!0>", "")
    | .rent => ("!0[]", "System.Int32")
    | .release => ("System.Void", "!0[],System.Boolean")
  let reference := method operation primitive
  { method := reference
    declared := operation.signature (.ownerParameter 0)
    name
    target := .external (s!"{runtimeScope}::{result} " ++
      s!"System.Buffers.ArrayPool`1<{primitive.display}>::{name}({parameters})")
    typeArguments := []
    parameterCount := reference.parameters.length
    returnsValue := operation != .release }

/-- Closed resolution does not excuse a mismatched raw declaration or external member identity. -/
theorem raw_pool_operands_checked :
    elements.all (fun (primitive, _) =>
      [.shared, .rent, .release].all fun operation =>
        let original := site operation primitive
        let bad : List CallSite := [
          { original with name := "Other" },
          { original with target := .external "Other" },
          { original with declared.convention := 5 },
          { original with declared.returnType := .pointer .void },
          { original with declared.parameters := .void :: original.declared.parameters },
          { original with ownerArgumentCount := 1 },
          { original with typeArguments := [.primitive primitive] },
          { original with parameterCount := original.parameterCount + 1 },
          { original with returnsValue := !original.returnsValue }]
        match runtimeModels.entry? (opcode operation) original.method with
        | none => false
        | some entry =>
          entry.bindsSite original && bad.all (fun altered => !entry.bindsSite altered))
      = true := by decide +kernel

#print axioms raw_pool_operands_checked

set_option maxRecDepth 4096 in
/-- Pool handles are objects, and external Rent calls retain the array's element type. -/
theorem scalar_pool_transfers (raw : RawMethod) :
    scalarTransfer raw ⟨0, 40, .call (site .shared .byte)⟩ [] = some [.object] ∧
    scalarTransfer raw ⟨0, 111, .call (site .rent .byte)⟩ [.word32, .object] =
      some [.array .unsigned8] ∧
    scalarTransfer raw ⟨0, 111, .call (site .release .byte)⟩
      [.word32, .array .unsigned8, .object] = some [] := by
  repeat' constructor
  all_goals rfl

#print axioms scalar_pool_transfers

/-- A virtual rental call whose model facts are generated from its instruction. -/
private def rentBody : CIL.Method :=
  { locals := [], returnsValue := true, code := [.callvirt (method .rent .byte)] }

cil_instruction_equations rentBody
cil_runtime_models rentBody

open CIL.Safety in
/-- Symbolic stepping consumes a Rent fact without unfolding its memory implementation. -/
theorem symbolic_rent (memory result : Safety.Memory) (frame : Frame)
    (receiver : ManagedReference) (minimumLength : BitVec 32) (view : ArrayView)
    (rented : rentArray memory .unsigned8 receiver minimumLength = .ok (view, result)) :
    step rentBody (.callvirt (method .rent .byte)) 0 [] frame
      [.scalar (.i32 minimumLength), .object receiver] memory =
      .ok (.next 1 [.array view] frame result) := by
  cil_checked_step [rented]

#print axioms symbolic_rent

/-- A shared getter with generated model facts. -/
private def sharedBody : CIL.Method :=
  { locals := [], returnsValue := true, code := [.call (method .shared .byte) {}] }

cil_instruction_equations sharedBody
cil_runtime_models sharedBody

open CIL.Safety in
/-- Symbolic stepping uses the supplied shared-pool binding. -/
theorem symbolic_shared (memory : Safety.Memory) (frame : Frame) (receiver : ManagedReference)
    (bound : sharedPool memory .unsigned8 = .ok receiver) :
    step sharedBody (.call (method .shared .byte) {}) 0 [] frame [] memory =
      .ok (.next 1 [.object receiver] frame memory) := by
  cil_checked_step [bound]

#print axioms symbolic_shared

/-- A return call with generated model facts. -/
private def returnBody : CIL.Method :=
  { locals := [], returnsValue := false, code := [.callvirt (method .release .byte)] }

cil_instruction_equations returnBody
cil_runtime_models returnBody

open CIL.Safety in
/-- Symbolic stepping uses the ownership-release contract with the requested clearing flag. -/
theorem symbolic_return (memory result : Safety.Memory) (frame : Frame)
    (receiver : ManagedReference) (view : ArrayView) (clear : BitVec 32)
    (returned : returnArray memory .unsigned8 receiver view (clear.setWidth 8 != 0) = .ok result) :
    step returnBody (.callvirt (method .release .byte)) 0 [] frame
      [.scalar (.i32 clear), .array view, .object receiver] memory =
      .ok (.next 1 [] frame result) := by
  cil_checked_step [returned]

#print axioms symbolic_return

open CIL.Safety in
/-- A null literal passed to a bound pool raises its argument exception during symbolic stepping. -/
theorem symbolic_return_null (memory : Safety.Memory) (frame : Frame)
    (receiver : ManagedReference) (pool : Nat)
    (bound : poolReceiver memory .unsigned8 receiver = .ok pool) :
    step returnBody (.callvirt (method .release .byte)) 0 [] frame
      [.scalar (.i32 0), .object .null, .object receiver] memory =
      .error (.thrown .argumentNull) := by
  cil_checked_step [bound]

#print axioms symbolic_return_null

/-- A summary lists the pool getter and both virtual pool calls in instruction order. -/
theorem pool_summary_sites (linked : MethodRef) (link : Link) :
    let body : CIL.Method := { rentBody with
      code := [.call (method .shared .byte) {}, .callvirt (method .rent .byte),
        .callvirt linked, .callvirt (method .release .byte)]
      links := [(2, link)] }
    body.modelledSites = [(.call, method .shared .byte), (.callvirt, method .rent .byte),
      (.callvirt, method .release .byte)] := by rfl

#print axioms pool_summary_sites

/-- A decoded summary cannot omit the runtime assumption of an unlinked Rent. -/
theorem rent_summary_requires_model : ¬ Safety.ModelsListed [rentBody] 0 [] := by
  intro listed
  obtain ⟨_, _, member⟩ := listed.callvirt (body := rentBody) (pc := 0)
    (method := method .rent .byte) (.nil _) .refl rfl rfl rfl
  cases member

#print axioms rent_summary_requires_model

end Tests.ArrayPoolCalls
