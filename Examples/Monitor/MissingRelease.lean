/-! A normal-return counterexample for the compiled mutation that omits Monitor.Exit. -/

namespace RundownProof
open CIL CIL.Safety

/-- The mutated method returns normally but retains the level that it acquired. -/
theorem retains_lock :
    observation (gateRun 0 false false false) =
      some ([.scalar (.i32 1)], numberBytes 1 4, 0, 0, 0, ⟨some 0, 1⟩) := by
  rfl
#print axioms retains_lock

/-- A missing release refutes the original postcondition, not an unsupported execution. -/
theorem correctness :
    observation (gateRun 0 false false false) ≠
      some ([.scalar (.i32 1)], numberBytes 1 4, 0, 0, 0, ⟨none, 0⟩) := by
  rw [retains_lock]
  decide
#print axioms correctness
end RundownProof
