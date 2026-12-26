/-! Non-vacuity of failed settlement and drain in the unchanged compiled method. -/
namespace RundownProof
open CIL CIL.Safety

/-- Failed settlement records failure, drains the last admission and releases the Monitor. -/
theorem fails :
    observation (gateRun 1 true false false) =
      some ([], numberBytes 0 4, 1, 1, 1, ⟨none, 0⟩) := by
  rfl
#print axioms fails
end RundownProof
