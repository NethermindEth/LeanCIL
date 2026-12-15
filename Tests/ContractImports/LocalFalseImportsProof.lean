import Extracted
import CIL.Safety.Imports
import LocalVacuous
import LocalFalseImports

/-! A callee gate that states `never` under its own unsatisfiable import premise, so it
    discharges no caller. -/

namespace LocalFalseImportsProof
open CIL.Safety

/-- The premise is never met. -/
theorem correctness : HoldsGiven Extracted.program Extracted.ImportsHold
    (fun linked => MethodContract.Holds LocalVacuous.never linked 0) := by
  intro _ _ impossible
  exact False.elim impossible

#print axioms correctness

end LocalFalseImportsProof
