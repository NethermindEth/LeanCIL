import CIL.Safety.ArrayPoolLemmas

/-!
# Borrower-facing array-pool contracts

Successful Rent exposes its checked capacity and an outstanding ownership obligation.
Successful Return removes that obligation and revokes every byte alias of the rental.
-/

namespace CIL.Safety

/-- A successful allocation exposes its requested shape and the allocator's fresh identity. -/
private theorem allocatedArray_shape {memory result : Memory} {element : CIL.ArrayElement}
    {length : Nat} {view : ArrayView}
    (success : allocateArray memory element length = .ok (view, result)) :
    view.length = length ∧ view.elementType = element ∧
      view.reference = .address ⟨memory.nextIdentity, 0⟩ := by
  unfold allocateArray at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first
    | solve |
        have fresh := (allocation_identity_fresh _ _ _ _ (checkedAt_ok (by assumption))).1
        exact ⟨rfl, rfl, by rw [fresh]⟩
    | cases success
    | split at success

#print axioms allocatedArray_shape

/-- Rent provides at least the requested capacity with the exact closed element type. -/
theorem rentArray_capacity {memory result : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} {minimumLength : BitVec 32} {view : ArrayView}
    (success : rentArray memory element receiver minimumLength = .ok (view, result)) :
    minimumLength.toNat ≤ view.length ∧ view.elementType = element := by
  unfold rentArray at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first | cases success | split at success
  all_goals
    have shape := allocatedArray_shape (by assumption)
    refine ⟨?_, shape.2.1⟩
    rw [shape.1]
    simp_all only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] <;> omega

#print axioms rentArray_capacity

/-- A zero-minimum Rent returns an empty array, as .NET 11's shared pool returns its singleton. -/
theorem rentArray_zero_empty {memory result : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} {view : ArrayView}
    (success : rentArray memory element receiver 0 = .ok (view, result)) : view.length = 0 := by
  unfold rentArray at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first | cases success | split at success
  all_goals
    rw [(allocatedArray_shape (by assumption)).1]
    simp_all only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_self_eq_true, ne_eq,
      decide_eq_true_eq, not_or, Decidable.not_not, true_and]

#print axioms rentArray_zero_empty

/-- Every successful Rent creates an outstanding obligation for the returned array. -/
theorem rentArray_obligation {memory result : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} {minimumLength : BitVec 32} {view : ArrayView}
    (success : rentArray memory element receiver minimumLength = .ok (view, result)) :
    view.reference = .address ⟨memory.nextIdentity, 0⟩ ∧
      memory.nextIdentity ∈ result.pools.obligations := by
  unfold rentArray at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first
    | solve |
        have shape := allocatedArray_shape (by assumption)
        exact ⟨shape.2.2, by
          simp [rentedMemory, PoolState.obligations, PoolState.outstanding]⟩
    | cases success
    | split at success

#print axioms rentArray_obligation

/-- Every in-bounds byte of a Boolean rental supplied by a fresh .NET 11 allocation is zero. -/
theorem rentArray_allocated_boolean_zero {memory result : Memory} {receiver : ManagedReference}
    {minimumLength : BitVec 32} {view : ArrayView} {choice : PoolRentChoice}
    {remaining : List PoolRentChoice} {unspecified : Nat → BitVec 8}
    (next : memory.pools.choices = choice :: remaining)
    (allocated : choice.contents = .allocated unspecified)
    (success : rentArray memory .boolean receiver minimumLength = .ok (view, result))
    (offset : Nat) (_inBounds : offset < view.length) :
    result.cells memory.nextIdentity offset = ⟨0, true⟩ := by
  have contents : poolContents memory .boolean choice = .ok (fun _ => ⟨0, true⟩) := by
    rw [poolContents, allocated]
    rfl
  unfold rentArray at success
  simp only [next, contents, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first
    | solve | cases success; simp [rentedMemory]
    | cases success
    | split at success

#print axioms rentArray_allocated_boolean_zero

/-- A successful Rent alone cannot satisfy a balanced-cleanup postcondition. -/
theorem rentArray_not_balanced {memory result : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} {minimumLength : BitVec 32} {view : ArrayView}
    (wellFormed : memory.WellFormed)
    (success : rentArray memory element receiver minimumLength = .ok (view, result)) :
    ¬ PoolBalanced memory result := by
  intro balanced
  have member := balanced.mem_iff.mpr (rentArray_obligation success).2
  obtain ⟨lease, outstanding, identity⟩ := List.mem_map.mp member
  have recorded := (List.mem_filter.mp outstanding).1
  have bounded := wellFormed.pools lease.identity (by
    simp only [PoolState.identities, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨lease, recorded, by simp⟩)
  omega

#print axioms rentArray_not_balanced

/-- Successful Return consumes the array's obligation and revokes every read/write alias. -/
theorem returnArray_releases {memory result : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} {view : ArrayView} {clear : Bool}
    (success : returnArray memory element receiver view clear = .ok result) :
    ∃ identity, view.reference = .address ⟨identity, 0⟩ ∧
      identity ∉ result.pools.obligations ∧
      ∀ offset writing, permitted result writing ⟨identity, offset⟩ = false := by
  unfold returnArray at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first | cases success | split at success
  all_goals
    have identity := List.find?_some (by assumption)
    simp only [beq_iff_eq] at identity
    refine ⟨_, ?_, returnedMemory_consumes _ _ _, fun offset writing =>
      returnedMemory_noAuthority _ _ _ writing offset⟩
    simp_all
    cases ‹Reference› <;> simp_all

#print axioms returnArray_releases

end CIL.Safety
