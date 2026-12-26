import CIL.Safety.ExternalExecution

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
    environment := { externalCalls := [acquire] } }

/-- A caller stopped at its unexecuted external call. -/
private def waiting : State Unit :=
  { memory := Memory.empty, world := (),
    thread := .running [⟨0, 0, [], ⟨0, [], [], 0, []⟩, []⟩] }

/-- A blocked call retains the exact instruction and continuation, at every positive bound. -/
theorem pending (fuel : Nat) :
    run [body] (fun _ _ _ _ => .blocked) (fuel + 1) waiting = .blocked waiting := by
  rfl

#print axioms pending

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
