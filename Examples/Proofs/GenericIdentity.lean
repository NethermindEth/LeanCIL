import Extracted
import CIL.Safety.SymbolicExecution
import CIL.Safety.MethodContract

namespace ExampleProof
open CIL.Safety

/-- One more frame entry extends a sequence of entries from the same caller memory. -/
private theorem one_more_entry {initial final : Memory}
    (h : ∃ n, final = Nat.repeat Memory.enterActivation n initial) :
    ∃ n, final.enterActivation = Nat.repeat Memory.enterActivation n initial := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n + 1, rfl⟩

#print axioms one_more_entry

/-- Each specialization returns its argument. Only frame entry can change the final memory. -/
def identityContract : MethodContract CIL.W64 where
  args input := [.scalar (.i64 input)]
  pre _ _ := True
  footprint _ := []
  post input initial final values := values = [.scalar (.i64 input)] ∧
    ∃ n, final = Nat.repeat Memory.enterActivation n initial

/-- Every caller memory meets the identity contract across direct and nested calls. -/
theorem holds : identityContract.Holds Extracted.program 0 := by
  intro value memory _
  dsimp only [identityContract, MethodContract.Returns]
  refine ⟨32, (_, [.scalar (.i64 value)]), rfl, ?_, _, rfl, rfl, ?_⟩
  · repeat' first | exact Confined.refl _ _ | apply (Confined.enterActivation [] _).trans
  · repeat' first | exact ⟨0, rfl⟩ | apply one_more_entry

#print axioms holds

/-- The return value and the complete memory after the executed frame entries. -/
theorem correctness (memory : Memory) (x : CIL.W64) :
    ∃ fuel n, invoke Extracted.program fuel 0 [.scalar (.i64 x)] memory =
      .ok (Nat.repeat Memory.enterActivation n memory, [.scalar (.i64 x)]) := by
  obtain ⟨fuel, ⟨final, values⟩, ran, _, _, rfl, rfl, n, rfl⟩ := holds x memory trivial
  exact ⟨fuel, n, ran⟩

#print axioms correctness
end ExampleProof
