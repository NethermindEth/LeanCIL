import CIL.Safety.Strings
import CIL.Safety.ObjectAllocationLemmas

/-!
# What string creation leaves behind

`allocateString` is an object allocation whose fresh bytes are then written in place.
`allocateString_effect` states it.
`CIL/Safety/ExecutionInvariants.lean` classifies the steps of string constructors by this effect.
`allocateString_characters` states that the code units form a writable span.
`String.Create` passes that span to its callback.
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

/-- The code units of a created string are a writable span of the fresh instance.
    Each takes two bytes, after the string's length and padding. -/
theorem allocateString_characters {memory result : Memory} {units : List Nat}
    {string : Reference} (success : allocateString memory units = .ok (string, result))
    (short : units.length < 2 ^ 31) :
    (SpanView.mk (.address ⟨string.allocation, stringCharacterOffset⟩) units.length 2
      true).validate result = .ok () := by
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
      have found := allocation_lookup _ _ _ _ allocation
      have same : result.allocations = (arrayMemory next identity
          (stringBytes units).length).allocations :=
        (write_allocations _ _ _ _ _ (checkedAt_ok written)).trans rfl
      have size := stringBytes_length units
      simp only [SpanView.validate, liveAllocation, same, arrayMemory, found,
        stringCharacterOffset, nativeLimit, size, Bind.bind, Except.bind, Pure.pure, Except.pure]
      simp [show units.length < 2 ^ 31 from short, show 8 < 2 ^ 64 by omega,
        show 8 + units.length * 2 < 2 ^ 64 by omega,
        show 8 + units.length * 2 ≤ 10 + 2 * units.length by omega]

#print axioms allocateString_characters

end CIL.Safety
