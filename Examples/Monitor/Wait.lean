/-! Non-vacuity of the gate's synchronous drained-state observation under its Monitor. -/
namespace RundownProof
open CIL CIL.Safety

/-- The observation returns the signaled state and releases its Monitor. -/
theorem observes :
    observation (gateRun 0 true true false) =
      some ([.scalar (.i32 1)], numberBytes 0 4, 1, 1, 0, ⟨none, 0⟩) := by
  rfl
#print axioms observes
end RundownProof
