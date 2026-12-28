import CIL.Safety.ExternalExecutionAgreement
import CIL.Extraction.CallAdmission
import CIL.Extraction.Translation

/-! External requests retain checked continuations and use ordinary managed-call semantics. -/

namespace Tests.ExternalEffects
open CIL.Extraction CIL.Safety CIL.Safety.External

/-- One declared static effect with no ordinary runtime interpretation. -/
private def acquire : MethodRef :=
  { owner := .atom "ExternalExample" "Lock" .classType, name := name!"Acquire",
    hasThis := false, genericArity := 0, returnType := .void, parameters := [] }

/-- A separately identifiable cleanup effect. -/
private def release : MethodRef := { acquire with name := name!"Release" }

/-- The original call and return remain in the instruction stream. -/
private def body : CIL.Method :=
  { code := [.call acquire {}, .ret], returnsValue := false, locals := [],
    externalCalls := [⟨acquire, none⟩] }

/-- The static operand, independently of any interpretation. -/
private def callSite : RawInstruction :=
  ⟨0, 40, .call {
    method := acquire, name := "Acquire",
    target := .external "ExternalExample::System.Void Lock::Acquire()",
    typeArguments := [], ownerArgumentCount := 0, parameterCount := 0,
    returnsValue := false, declared := acquire.signature 0 }⟩

/-- A declaration admits an external call without labelling it a builtin runtime model. -/
theorem declared_not_modelled :
    siteClaim {} none callSite runtimeModels.claims [⟨acquire, none⟩] = .external ∧
      callModelled body (.call, acquire) = false ∧
      callAdmitted body (.call, acquire) = true := by
  exact ⟨rfl, rfl, rfl⟩
#print axioms declared_not_modelled

/-- Without a declaration the identical call remains refused. -/
theorem undeclared_refused : siteClaim {} none callSite = .refused := by rfl
#print axioms undeclared_refused

/-- Observe the exact pending site and memory without inspecting a function continuation. -/
private def pendingSite : Outcome Nat → Option (Nat × Nat × Nat × Nat)
  | .blocked pending =>
    some (pending.call.caller, pending.call.pc, pending.call.memory.nextIdentity, pending.world)
  | _ => none

/-- A pending effect can update memory and world without advancing its original call. -/
theorem pending_changes_state :
    pendingSite (External.invoke [body]
      (fun _ _ memory _ => .blocked { memory with nextIdentity := 1 } 7)
      2 0 [] Memory.empty 0) = some (0, 0, 1, 7) := by rfl
#print axioms pending_changes_state

/-- Block once, then return on the next interpretation of that same call. -/
private def waitOnce : Handler Nat := fun _ _ memory world =>
  if world = 0 then .blocked { memory with nextIdentity := 1 } 1
  else .returned memory (world + 1) []

/-- Retrying a blocked call resumes its original return continuation with the updated state. -/
theorem pending_resumes :
    match External.invoke [body] waitOnce 2 0 [] Memory.empty 0 with
    | .blocked pending =>
      match resume waitOnce pending with
      | .returned memory world values => memory.nextIdentity = 1 ∧ world = 2 ∧ values = []
      | _ => False
    | _ => False := by
  exact ⟨rfl, rfl, rfl⟩
#print axioms pending_resumes

/-- Symbolic fields are not ordinary values or pointer arithmetic operands. -/
theorem symbolic_not_pointer (receiver : Reference) (field : FieldRef) :
    Argument.toValue (.field receiver field) =
      .error (.unsupported "Symbolic class field requires an external interpretation") := by rfl
#print axioms symbolic_not_pointer

/-- Struct-typed class-field addresses retain their ordinary checked storage semantics. -/
theorem aggregate_address_is_ordinary (caller pc : Nat) (body : CIL.Method) (field : FieldRef)
    (args : List Value) (frame : CIL.Safety.Frame) (stack : List Argument) (memory : Memory)
    (offset size : Nat) (shape : body.fieldShape field = .classSlot offset (.aggregate size)) :
    instruction caller body (.ldflda field) pc args frame stack memory =
      .done (ordinary body (.ldflda field) pc args frame stack memory) := by
  simp [External.instruction, shape]
#print axioms aggregate_address_is_ordinary

/-- The ordinary interpreter does not run declared external effects as no-ops. -/
theorem ordinary_refuses :
    CIL.Safety.invoke [body] 4 0 [] Memory.empty =
      .error ⟨0, 0, .unsupported "Call site has no program target"⟩ := by rfl
#print axioms ordinary_refuses

/-- External tail calls remain explicitly unsupported rather than using a normal continuation. -/
theorem external_tail_refuses :
    match External.invoke [{ body with code := [.call acquire { tail := true }, .ret] }]
      (fun _ _ memory world => .returned memory world []) 4 0 [] Memory.empty () with
    | .raised _ fault => fault.location.fault = .unsupported "Call site has no program target"
    | _ => False := by rfl
#print axioms external_tail_refuses

/-- The linked child takes two ordinary instructions. -/
private def child : CIL.Method :=
  { code := [.nop, .ret], locals := [], returnsValue := false }

/-- A linked managed call is not intercepted by the external backend. -/
private def caller : CIL.Method :=
  { code := [.call acquire {}, .ret], locals := [], returnsValue := false,
    links := [(0, .direct 1)] }

/-- Observe only completed normal execution. -/
private def normalWorld : Outcome Nat → Option Nat
  | .returned _ world _ => some world
  | _ => none

/-- Managed execution uses recursive fuel, with no extra global-step or settlement budget. -/
theorem managed_fuel :
    normalWorld (External.invoke [caller, child]
      (fun _ _ memory world => .returned memory (world + 1) [])
      3 0 [] Memory.empty 7) = some 7 := by rfl
#print axioms managed_fuel

/-- Managed tail calls inherit frame retirement from the shared executor. -/
theorem managed_tail :
    normalWorld (External.invoke
      [{ caller with code := [.call acquire { tail := true }, .ret] }, child]
      (fun _ _ memory world => .returned memory (world + 1) [])
      3 0 [] Memory.empty 7) = some 7 := by rfl
#print axioms managed_tail

/-- A finally handler around an external call, also usable around a linked managed call. -/
private def guarded : CIL.Method :=
  { code := [.call acquire {}, .leave 4, .call release {}, .endfinally, .ret]
    locals := []
    returnsValue := false
    externalCalls := [⟨acquire, none⟩, ⟨release, none⟩]
    handlers := [
      { tryStart := 0, tryEnd := 2, handlerStart := 2, handlerEnd := 4, kind := .finally }] }

/-- A live exception object supplied by the consumer interpretation. -/
private def exceptionMemory : Memory :=
  { Memory.empty with
    allocations := fun identity =>
      if identity = 0 then some
        ⟨.object ⟨.object runtimeScope "System.InvalidOperationException",
          [.object runtimeScope "System.Exception", .object runtimeScope "System.Object"]⟩,
          ⟨8, 8, []⟩, true, []⟩
      else none
    nextIdentity := 1 }

/-- Raise on acquisition and record both callee and caller cleanup requests. -/
private def failing : Handler Nat := fun method _ memory world =>
  if method.name == release.name then .returned memory (world + 1) []
  else .raised memory (world + 1) (.thrown .invalidOperation) (some ⟨0, 0⟩)

/-- An external exception runs the child's finally and then the original caller's finally. -/
theorem nested_finally :
    match External.invoke [{ guarded with links := [(0, .direct 1)] }, guarded]
      failing 12 0 [] exceptionMemory 0 with
    | .raised world fault =>
      world = 3 ∧ fault.location.instruction = 0 ∧
        fault.location.fault = .thrown .invalidOperation
    | _ => False := by
  exact ⟨rfl, rfl, rfl⟩
#print axioms nested_finally

/-- Retained arguments are validated before retrying a request, not trusted after blocking. -/
theorem stale_pending_argument :
    (resume (fun _ _ memory (world : Nat) => .returned memory (world + 100) [])
      ⟨⟨0, 0, acquire, [.value (.object (.address ⟨0, 0⟩))], Memory.empty⟩, 1,
        fun _ => .done (.error ⟨⟨0, 0, .invalidState⟩, Memory.empty, Memory.empty, none⟩)⟩).world =
      1 := by rfl
#print axioms stale_pending_argument

/-- An explicit import interpretation cannot target an extracted managed method. -/
theorem managed_effect_target_refused (methods imports target : Nat) (managed : target < methods) :
    ¬ EffectTargetsValid methods imports [⟨acquire, some target⟩] := by
  simp [EffectTargetsValid]
  omega
#print axioms managed_effect_target_refused

end Tests.ExternalEffects
