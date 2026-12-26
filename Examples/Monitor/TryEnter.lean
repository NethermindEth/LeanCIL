/-! Non-vacuity of admission and the closed-gate path in the unchanged compiled method. -/
namespace RundownProof
open CIL CIL.Safety

/-- Admission increments the original count and releases its Monitor before returning true. -/
theorem admits :
    observation (gateRun 0 false false false) =
      some ([.scalar (.i32 1)], numberBytes 1 4, 0, 0, 0, ⟨none, 0⟩) := by
  rfl
#print axioms admits

/-- A closed gate leaves its count unchanged and releases its Monitor before returning false. -/
theorem refuses :
    observation (gateRun 2 true false false) =
      some ([.scalar (.i32 0)], numberBytes 2 4, 1, 0, 0, ⟨none, 0⟩) := by
  rfl
#print axioms refuses

/-- Reentrant admission releases only its own level, retaining the caller's outer ownership. -/
theorem reentrant :
    observation (gateRun 0 false false false ⟨0, fun _ => ⟨some 0, 2⟩⟩) =
      some ([.scalar (.i32 1)], numberBytes 1 4, 0, 0, 0, ⟨some 0, 2⟩) := by
  rfl
#print axioms reentrant

/-- Contention stops at the original Enter instruction, before any protected count update. -/
theorem contention :
    match gateRun 0 false false false ⟨0, fun _ => ⟨some 1, 2⟩⟩ with
    | .blocked state =>
      match state.thread with
      | .running (activation :: _) =>
        activation.method = 0 ∧ activation.pc = 7 ∧
          (state.memory.cells 0 8).bits = 0 ∧ state.world.locks 1 = ⟨some 1, 2⟩
      | _ => False
    | _ => False := by
  exact ⟨rfl, rfl, rfl, rfl⟩
#print axioms contention
end RundownProof
