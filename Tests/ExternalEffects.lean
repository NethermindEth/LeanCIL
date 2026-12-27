import CIL.Safety.ExternalExecution
import CIL.Extraction.CallAdmission

/-! Checks that a pending external effect never becomes a successful CIL return. -/

namespace Tests.ExternalEffects
open CIL.Extraction CIL.Safety CIL.Safety.External

/-- One explicitly declared static effect with no ordinary runtime interpretation. -/
private def acquire : MethodRef :=
  { owner := .atom "ExternalExample" "Lock" .classType, name := name!"Acquire",
    hasThis := false, genericArity := 0, returnType := .void, parameters := [] }

/-- The call and return stay in the compiled instruction stream. -/
private def body : CIL.Method :=
  { code := [.call acquire {}, .ret], returnsValue := false, locals := [],
    externalCalls := [acquire] }

/-- A caller stopped at its unexecuted external call. -/
private def waiting : State Unit :=
  { memory := Memory.empty, world := (),
    thread := .running [⟨0, 0, [], ⟨0, [], [], 0, []⟩, []⟩] }

/-- The original static operand, independently of any external interpretation. -/
private def callSite : RawInstruction :=
  ⟨0, 40, .call {
    method := acquire, name := "Acquire",
    target := .external "ExternalExample::System.Void Lock::Acquire()",
    typeArguments := [], ownerArgumentCount := 0, parameterCount := 0,
    returnsValue := false, declared := acquire.signature 0 }⟩

/-- An explicit declaration is an external admission, never a builtin runtime model. -/
theorem declared_not_modelled :
    siteClaim {} none callSite runtimeModels.claims [acquire] = .external ∧
      callModelled body (.call, acquire) = false ∧
      callAdmitted body (.call, acquire) = true := by
  exact ⟨rfl, rfl, rfl⟩
#print axioms declared_not_modelled

/-- Without a declaration, the same exact operand remains refused. -/
theorem undeclared_refused : siteClaim {} none callSite = .refused := by
  rfl
#print axioms undeclared_refused

/-- A blocked call retains the exact instruction and continuation, at every positive bound. -/
theorem pending (fuel : Nat) :
    run [body] (fun _ _ memory world => .blocked memory world) (fuel + 1) waiting =
      .blocked waiting := by
  rfl

#print axioms pending

/-- A wait-like effect can change external state while retaining the exact pending caller. -/
theorem pending_changes_world (fuel : Nat) :
    run [body] (fun _ _ memory _ => .blocked memory 1) (fuel + 1)
      ⟨Memory.empty, 0, waiting.thread⟩ =
      .blocked ⟨Memory.empty, 1, waiting.thread⟩ := by
  rfl
#print axioms pending_changes_world

/-- Symbolic fields are not ordinary pointer values and cannot enter pointer arithmetic. -/
theorem symbolic_not_pointer (receiver : Reference) (field : FieldRef) :
    Argument.toValue (.field receiver field) =
      .error (.unsupported "Symbolic class field requires an external interpretation") := by
  rfl
#print axioms symbolic_not_pointer

/-- External declarations do not intercept an ordinary struct-typed class-field address. -/
theorem aggregate_address_is_ordinary (program : CIL.Program) (state : State World)
    (activation : Activation) (callers : List Activation) (body : CIL.Method) (field : FieldRef)
    (offset size : Nat) (shape : body.fieldShape field = .classSlot offset (.aggregate size)) :
    step.fieldReference program state activation callers body field =
      step.ordinary program state activation callers body (.ldflda field) := by
  simp [step.fieldReference, shape]
#print axioms aggregate_address_is_ordinary

/-- The ordinary checked interpreter does not execute an assumed external call as a no-op. -/
theorem ordinary_refuses :
    CIL.Safety.invoke [body] 4 0 [] Memory.empty =
      .error ⟨0, 0, .unsupported "Call site has no program target"⟩ := by
  rfl

#print axioms ordinary_refuses

/-- A tail prefix cannot silently use the ordinary external-call continuation. -/
theorem tail_refuses :
    match step [{ body with code := [.call acquire { tail := true }, .ret] }]
      (fun _ _ _ _ => .returned Memory.empty () []) waiting with
    | .advanced state =>
      match state.thread with
      | .raised fault => fault.location.fault = .unsupported "Call site has no program target"
      | _ => False
    | _ => False := by
  rfl
#print axioms tail_refuses
end Tests.ExternalEffects
