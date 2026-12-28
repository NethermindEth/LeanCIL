import Extracted
import SumContract

/-! A checked counterexample for the subtraction variant. -/

open CIL.Safety

/-- The regression returns zero on inputs whose sum is two. -/
theorem Subtraction.refuted : sumContract.Refuted Extracted.program 0 :=
  .of_return (input := (1, 1)) (initial := Memory.empty) trivial
    (rfl : invoke Extracted.program 4 0 (sumContract.args (1, 1)) Memory.empty = .ok _)
    (by rintro ⟨-, value, encoded, -, rfl⟩; revert encoded; decide)

#print axioms Subtraction.refuted
