import Extracted
import LocalVacuous

/-! A callee gate whose method index is the numeral `0` with an instance whose value is `1`, so it
    states `never` of the second method, not the entry, and discharges no caller. -/

namespace LocalOfNatNeverProof
open CIL.Safety

/-- No input meets the precondition of `never`. -/
theorem correctness :
    MethodContract.Holds LocalVacuous.never Extracted.program
      (@OfNat.ofNat Nat (nat_lit 0) ⟨1⟩) := by
  intro _ _ unmet
  exact False.elim unmet

#print axioms correctness

end LocalOfNatNeverProof
