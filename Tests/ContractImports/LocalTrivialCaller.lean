import ExtractedImports

/-! A conditional caller whose precondition lets the test exercise contract matching alone. -/

namespace LocalTrivialCaller
open CIL.Safety

/-- No input meets the precondition of the contract on the linked entry. -/
theorem correctness : HoldsGiven Extracted.program Extracted.ImportsHold
    (fun linked => MethodContract.Holds LocalVacuous.never linked 0) := by
  intro _ _ _ _ _ unmet
  exact False.elim unmet

#print axioms correctness

end LocalTrivialCaller
