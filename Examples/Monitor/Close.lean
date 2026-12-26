/-! Non-vacuity of close without prematurely draining active operations. -/
namespace RundownProof
open CIL CIL.Safety

/-- Closing with active admissions does not signal drain and releases the Monitor. -/
theorem closes :
    observation (gateRun 2 false false false) =
      some ([], numberBytes 2 4, 1, 0, 0, ⟨none, 0⟩) := by
  rfl
#print axioms closes
end RundownProof
