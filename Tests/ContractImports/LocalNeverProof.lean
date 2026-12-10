import Extracted
import LocalVacuous

/-! A callee gate of the local assumed-contract fixture: its entry holds `LocalVacuous.never`. -/

namespace LocalNeverProof
open CIL.Safety

/-- No input meets the precondition of `never`. -/
theorem correctness : MethodContract.Holds LocalVacuous.never Extracted.program 0 := by
  intro _ _ unmet
  exact False.elim unmet

#print axioms correctness

end LocalNeverProof
