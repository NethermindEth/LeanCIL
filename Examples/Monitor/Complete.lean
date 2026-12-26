/-! Non-vacuity of quiescent completion through the unchanged Monitor/finally path. -/
namespace RundownProof
open CIL CIL.Safety

/-- The last completion drains a closed gate and relinquishes its acquired lock level. -/
theorem completes :
    observation (gateRun 1 true false false) =
      some ([], numberBytes 0 4, 1, 1, 0, ⟨none, 0⟩) := by
  rfl
#print axioms completes
end RundownProof
