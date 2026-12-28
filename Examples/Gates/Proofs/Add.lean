import Extracted
import SumContract

/-! The consumer's addition proof, also tried against the regression build. -/

open CIL.Safety

/-- The entry method implements the sum contract for every pair of input words. -/
theorem Addition.correct : sumContract.Holds Extracted.program 0 := by
  rintro ⟨left, right⟩ memory -
  exact MethodContract.Holds.intro memory.enterActivation (left + right) ⟨4, rfl⟩
    (Confined.enterActivation _ memory) ⟨rfl, rfl⟩

#print axioms Addition.correct
