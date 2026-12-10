import ExtractedImports

/-! A caller gate of the local assumed-contract fixture whose claim is trivial: it verifies, so
    its status shows only whether the contracts it assumes are discharged. -/

namespace LocalTrivialCaller
open CIL.Safety

/-- The caller holds the trivial claim given its imports. -/
theorem correctness : HoldsGiven Extracted.program Extracted.ImportsHold (fun _ => True) := by
  intro _ _ _
  trivial

#print axioms correctness

end LocalTrivialCaller
