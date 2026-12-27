import Extracted
import LocalVacuous
import LocalShadowProgram

/-! A callee gate that states `never` of `LocalShadowProgram`'s program rather than the generated
    one, so it discharges no caller. -/

namespace LocalShadowNeverProof
open CIL.Safety

/-- No input meets the precondition of `never`. -/
theorem correctness : MethodContract.Holds LocalVacuous.never «Extracted.program» 0 := by
  intro _ _ unmet
  exact False.elim unmet

#print axioms correctness

end LocalShadowNeverProof
