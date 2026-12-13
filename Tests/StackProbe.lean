import CIL.Safety.StepComposition
import CIL.Extraction.RuntimeModels

/-!
# Stack probe model

`RuntimeHelpers.TryEnsureSufficientExecutionStack` answers with the next outcome the caller
supplies, since the model has no stack depth. Either answer can arrive, so a property that holds
only when the stack suffices is not a property of the probe. Only the exact static reference
under `call` selects the model.
-/

namespace Tests.StackProbe
open CIL CIL.Extraction CIL.Safety

/-- Memory whose next stack probes answer `outcomes`. -/
private def supplied (outcomes : List Bool) : CIL.Safety.Memory :=
  { CIL.Safety.Memory.empty with pools := { stackProbes := outcomes } }

/-- Only the exact static, parameterless, Boolean reference under `call` is the probe. -/
theorem probe_entry :
    runtimeModel {} .call stackProbeMethod = some .stackProbe ∧
    runtimeModel {} .callvirt stackProbeMethod = none ∧
    runtimeModel {} .call { stackProbeMethod with hasThis := true } = none ∧
    runtimeModel {} .call { stackProbeMethod with genericArity := 1 } = none ∧
    runtimeModel {} .call { stackProbeMethod with parameters := [.primitive .int32] } = none ∧
    runtimeModel {} .call { stackProbeMethod with returnType := .void } = none ∧
    runtimeModel {} .call { stackProbeMethod with name := name!"EnsureSufficientExecutionStack" }
      = none := by
  decide +kernel

#print axioms probe_entry

/-- A probe pushes `1` for a sufficient answer and `0` otherwise, and consumes the answer. -/
theorem probe_answers (body : CIL.Method) (pc : Nat) (frame : CIL.Safety.Frame)
    (stack : List CIL.Safety.Value) (sufficient : Bool) (remaining : List Bool) :
    modelStep (some .stackProbe) body pc frame stack (supplied (sufficient :: remaining)) =
      .ok (.next (pc + 1) (.scalar (.i32 (if sufficient then 1 else 0)) :: stack) frame
        (supplied remaining)) := rfl

#print axioms probe_answers

/-- With no answer supplied, a probe faults rather than inventing one. -/
theorem probe_unsupplied (body : CIL.Method) (pc : Nat) (frame : CIL.Safety.Frame)
    (stack : List CIL.Safety.Value) :
    modelStep (some .stackProbe) body pc frame stack (supplied []) =
      .error (.unsupported "Stack probe answer is not supplied") := rfl

#print axioms probe_unsupplied

/-- A claim that the probe always reports a sufficient stack is false: the supplied answer
    `false` makes it push `0`. -/
theorem assuming_sufficient_fails (body : CIL.Method) (pc : Nat) (frame : CIL.Safety.Frame)
    (stack : List CIL.Safety.Value) :
    ¬ ∀ remaining : List Bool, ∀ sufficient : Bool,
      modelStep (some .stackProbe) body pc frame stack (supplied (sufficient :: remaining)) =
        .ok (.next (pc + 1) (.scalar (.i32 1) :: stack) frame (supplied remaining)) := by
  intro always
  have claimed := always [] false
  rw [probe_answers] at claimed
  simp (config := { decide := true }) at claimed

#print axioms assuming_sufficient_fails

end Tests.StackProbe
