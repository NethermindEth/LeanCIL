import Extracted
import LocalVacuous

/-! A callee gate that states its contract with a constant of its own module. The audit inlines
    that constant, so the gate proves no named contract and discharges no caller. -/

namespace LocalInlineNeverProof
open CIL.Safety

/-- `LocalVacuous.never`, restated in the proof module. -/
def neverHere : MethodContract Unit where
  args _ := []
  pre _ _ := False
  footprint _ := []
  post _ _ _ _ := True

/-- No input meets the precondition of `neverHere`. -/
theorem correctness : MethodContract.Holds neverHere Extracted.program 0 := by
  intro _ _ unmet
  exact False.elim unmet

#print axioms correctness

end LocalInlineNeverProof
