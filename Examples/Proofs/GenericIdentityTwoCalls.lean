import Extracted
import CIL.Safety.SymbolicExecution
import CIL.Safety.MethodContract

/-!
# Identity through two generic calls

`GenericMethods::Repeated` returns `Identity(Identity(value))` and `GenericMethods::Nested`
returns `Forward(value)`, which returns `Identity(value)`. Proved for every argument and
caller memory: the result is the argument, and the final memory is the caller's after exactly
three frame entries, the method's and its two callees'.
[GenericIdentity](GenericIdentity.lean) proves the same for one call.
-/

namespace ExampleProof
open CIL.Safety

/-- The method returns its argument, and three frame entries are its only effect on memory. -/
def identityContract : MethodContract CIL.W64 where
  args input := [.scalar (.i64 input)]
  pre _ _ := True
  footprint _ := []
  post input initial final values := values = [.scalar (.i64 input)] ∧
    final = Nat.repeat Memory.enterActivation 3 initial

/-- Every caller memory meets the identity contract. -/
theorem holds : identityContract.Holds Extracted.program 0 := by
  intro value memory _
  dsimp only [identityContract, MethodContract.Returns]
  refine ⟨32, (_, [.scalar (.i64 value)]), rfl, ?_, _, rfl, rfl, rfl⟩
  exact ((Confined.enterActivation [] _).trans (Confined.enterActivation [] _)).trans
    (Confined.enterActivation [] _)

#print axioms holds

/-- The return value and the complete memory after the three frame entries. -/
theorem correctness (memory : Memory) (x : CIL.W64) :
    ∃ fuel, invoke Extracted.program fuel 0 [.scalar (.i64 x)] memory =
      .ok (Nat.repeat Memory.enterActivation 3 memory, [.scalar (.i64 x)]) := by
  obtain ⟨fuel, ⟨final, values⟩, ran, _, _, rfl, rfl, rfl⟩ := holds x memory trivial
  exact ⟨fuel, ran⟩

#print axioms correctness
end ExampleProof
