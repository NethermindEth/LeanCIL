import CIL.Safety.Strings
import CIL.Safety.ObjectAllocationLemmas

/-!
# What string creation leaves behind

`allocateString` is an object allocation whose fresh bytes are then written in place.
`allocateString_effect` states it.
`CIL/Safety/ExecutionInvariants.lean` classifies the steps of string constructors by this effect.
-/

namespace CIL.Safety

/-- A created string is a fresh instance of `stringType` that holds its bytes. -/
theorem allocateString_effect {memory result : Memory} {units : List Nat} {string : Reference}
    (success : allocateString memory units = .ok (string, result)) :
    ObjectAllocationEffect memory stringType string result := by
  unfold allocateString at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  cases allocated : allocateObject memory stringType (stringBytes units).length with
  | error fault => simp only [allocated] at success; cases success
  | ok created =>
    obtain ⟨object, fresh⟩ := created
    obtain ⟨identity, next, affordable, allocation, rfl, rfl⟩ := allocateObject_fresh allocated
    simp only [allocated] at success
    split at success
    · cases success
    · rename_i written
      cases success
      exact .fresh affordable allocation (.inr ⟨_, checkedAt_ok written⟩)

#print axioms allocateString_effect

end CIL.Safety
