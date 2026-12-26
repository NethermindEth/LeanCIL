import CIL.Safety.StringLemmas
import CIL.Safety.HeapObjectFacts

/-!
# Stepping string constructors

What `new string(char, int)` gives for each count, as proofs about extracted methods use it.
A negative count throws `ArgumentOutOfRangeException` (`stringFillInstruction_negative`).
Zero loads the interned empty literal as `ldstr ""` does (`stringFillInstruction_zero`).
A positive count within `maxStringLength` creates a fresh string at the next identity.
That holds in well-formed memory with budget for its bytes (`stringFillInstruction_fresh`).
`allocateString_ok` gives the creation itself.
-/

namespace CIL.Safety

/-- A negative count throws `ArgumentOutOfRangeException` before anything is allocated. -/
theorem stringFillInstruction_negative {count : BitVec 32} (character : BitVec 32)
    (rest : List Value) (memory : Memory) (negative : count.toInt < 0) :
    stringFillInstruction (.scalar (.i32 count) :: .scalar (.i32 character) :: rest) memory =
      .error (.thrown .argumentOutOfRange) := by
  simp only [stringFillInstruction, negative, ite_true]

#print axioms stringFillInstruction_negative

/-- A zero count loads the interned empty literal, exactly as `ldstr ""` does. -/
theorem stringFillInstruction_zero (character : BitVec 32) (rest : List Value) (memory : Memory) :
    stringFillInstruction (.scalar (.i32 0) :: .scalar (.i32 character) :: rest) memory =
      stringLiteralInstruction "" rest memory := by
  simp only [stringFillInstruction]
  rfl

#print axioms stringFillInstruction_zero

/-- In well-formed memory with budget for its bytes, a string is created at the next identity.
    It needs fewer than `nativeLimit` bytes, and it is a fresh instance of `stringType`. -/
theorem allocateString_ok {memory : Memory} (formed : memory.WellFormed) (units : List Nat)
    (affordable : (stringBytes units).length ≤ memory.heapBudget.getD (stringBytes units).length)
    (bounded : (stringBytes units).length < nativeLimit) :
    ∃ result, write (objectMemory memory stringType (stringBytes units).length)
        ⟨memory.nextIdentity, 0⟩ (stringBytes units) 1 = .ok result ∧
      allocateString memory units = .ok (⟨memory.nextIdentity, 0⟩, result) := by
  have nonempty : 0 < (stringBytes units).length := by rw [stringBytes_length]; omega
  obtain ⟨result, written⟩ := write_succeeds (objectMemory_access (offset := 0)
    (width := (stringBytes units).length) memory stringType bounded (by omega) nonempty true)
  refine ⟨result, written, ?_⟩
  simp only [allocateString, allocateObject_ok formed _ affordable bounded, written, checkedAt,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

#print axioms allocateString_ok

/-- A positive count within `maxStringLength` creates a fresh string at the next identity.
    That needs well-formed memory with budget for its `10 + 2 * count` bytes. -/
theorem stringFillInstruction_fresh {count : BitVec 32} (character : BitVec 32)
    (rest : List Value) {memory : Memory} (formed : memory.WellFormed)
    (positive : 0 < count.toInt) (bounded : count.toNat ≤ maxStringLength)
    (affordable : 10 + 2 * count.toNat ≤ memory.heapBudget.getD (10 + 2 * count.toNat)) :
    ∃ result,
      stringFillInstruction (.scalar (.i32 count) :: .scalar (.i32 character) :: rest) memory =
        .ok (result, .object (.address ⟨memory.nextIdentity, 0⟩) :: rest) ∧
      runtimeTypeOf result ⟨memory.nextIdentity, 0⟩ = .ok stringType := by
  have notNegative : ¬ count.toInt < 0 := by omega
  have nonzero : ¬ count = 0 := by
    intro zero
    subst zero
    simp at positive
  have within : ¬ count.toNat > maxStringLength := by omega
  have length : (stringBytes (List.replicate count.toNat (character.setWidth 16).toNat)).length =
      10 + 2 * count.toNat := by
    rw [stringBytes_length, List.length_replicate]
  obtain ⟨result, written, created⟩ := allocateString_ok formed
    (List.replicate count.toNat (character.setWidth 16).toNat) (by rw [length]; exact affordable)
    (by rw [length]; simp only [maxStringLength, nativeLimit] at bounded ⊢; omega)
  refine ⟨result, ?_, ?_⟩
  · simp only [stringFillInstruction, notNegative, nonzero, within, ite_false, created,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  · rw [runtimeTypeOf_of_allocations (write_allocations _ _ _ _ _ written)]
    exact objectMemory_runtimeTypeOf memory stringType _

#print axioms stringFillInstruction_fresh

end CIL.Safety
