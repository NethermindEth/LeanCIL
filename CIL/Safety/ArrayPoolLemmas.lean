import CIL.Safety.ArrayPool
import CIL.Safety.ArrayAllocationLemmas

/-!
# Array-pool ownership and memory guarantees

Pool effects preserve allocation lifetime and unrelated storage while consuming rental authority.
Clearing guarantees concern retained storage; discarded buffers have no erasure guarantee.
-/

namespace CIL.Safety

/-- A pool step grants a fresh array, consumes an existing managed rental's authority or consumes
    a supplied stack probe answer. -/
inductive PoolEffect (before : Memory) : Memory → Prop where
  | unchanged : PoolEffect before before
  | rent {view allocated} (allocation : ArrayAllocationEffect before view allocated)
      (choice remaining cells) (choices : before.pools.choices = choice :: remaining) :
      PoolEffect before
        (rentedMemory before allocated view before.nextIdentity choice remaining cells)
  | release (lease : PoolLease) (clear : Bool) (allocation : Allocation)
      (present : before.allocations lease.identity = some allocation)
      (managed : allocation.kind = .managedHeap) :
      PoolEffect before (returnedMemory before lease clear)
  | probe (sufficient : Bool) (remaining : List Bool)
      (probes : before.pools.stackProbes = sufficient :: remaining) :
      PoolEffect before (probedMemory before remaining)

/-- Renting and returning never change the lifetime or layout of an existing allocation. -/
theorem PoolEffect.allocations {before after : Memory} (effect : PoolEffect before after) :
    AllocationExtension before after := by
  cases effect with
  | unchanged => exact .refl _
  | rent allocation _ _ _ _ => exact ⟨allocation.allocations.next, allocation.allocations.lookup⟩
  | release | probe => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩

#print axioms PoolEffect.allocations

/-- Granting a fresh rental or removing returned views preserves well-formed storage. -/
theorem PoolEffect.wellFormed {before after : Memory} (effect : PoolEffect before after)
    (formed : before.WellFormed) : after.WellFormed := by
  cases effect with
  | unchanged => exact formed
  | @rent view allocated allocation choice remaining cells choices =>
    have ready := allocation.wellFormed formed
    refine ⟨ready.allocations, ready.slots, ready.views, ?_, ready.collections, ready.frameLabels⟩
    have next : allocated.nextIdentity = before.nextIdentity + 1 := by
      cases allocation with
      | fresh _ _ allocated =>
        unfold allocate at allocated
        split at allocated <;> try cases allocated
        split at allocated <;> cases allocated
        rfl
    change (rentedMemory before allocated _ _ _ _ _).pools.Bounded allocated.nextIdentity
    rw [next]
    intro identity member
    simp only [rentedMemory, PoolState.identities, List.flatMap_cons, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with ((shared | future) | (fresh | pool) | previous)
    · exact Nat.lt_succ_of_lt (formed.pools identity (by simp [PoolState.identities, shared]))
    · have old : identity ∈ before.pools.choices.map (·.pool) := by
        rw [choices]
        exact List.mem_cons_of_mem _ future
      exact Nat.lt_succ_of_lt (formed.pools identity (by simp [PoolState.identities, old]))
    · subst identity
      exact Nat.lt_succ_self _
    · subst identity
      apply Nat.lt_succ_of_lt (formed.pools _ _)
      simp [PoolState.identities, choices]
    · have kept : (consumePoolStorage choice.contents before.pools.leases).flatMap
          (fun lease => [lease.identity, lease.pool]) =
          before.pools.leases.flatMap (fun lease => [lease.identity, lease.pool]) := by
        cases choice.contents <;> simp [consumePoolStorage, List.flatMap_map, apply_ite]
      rw [kept] at previous
      exact Nat.lt_succ_of_lt (formed.pools identity (by simp [PoolState.identities, previous]))
  | release lease clear allocation present managed =>
    refine ⟨formed.allocations, formed.slots, ?_, ?_, formed.collections, formed.frameLabels⟩
    · intro view member
      exact formed.views view (List.mem_filter.mp member).1
    · have same : (returnedMemory before lease clear).pools.identities =
          before.pools.identities := by
        simp [returnedMemory, PoolState.identities, List.flatMap_map, apply_ite]
      intro identity member
      rw [same] at member
      exact formed.pools identity member
  | probe =>
    exact ⟨formed.allocations, formed.slots, formed.views, formed.pools,
    formed.collections, formed.frameLabels⟩

#print axioms PoolEffect.wellFormed

/-- A successful rent provides the allocation evidence and a valid full-capacity array view. -/
theorem rentArray_effect {memory result : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} {minimumLength : BitVec 32} {view : ArrayView}
    (success : rentArray memory element receiver minimumLength = .ok (view, result)) :
    PoolEffect memory result ∧ view.validate result = .ok () := by
  unfold rentArray at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first
    | solve |
        have effect := allocateArray_effect (by assumption)
        exact ⟨.rent effect _ _ _ (by assumption), effect.view_valid⟩
    | cases success
    | split at success

#print axioms rentArray_effect

/-- A successful return has evidence that only a managed rental's authority was consumed. -/
theorem returnArray_effect {memory result : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} {view : ArrayView} {clear : Bool}
    (success : returnArray memory element receiver view clear = .ok result) :
    PoolEffect memory result := by
  unfold returnArray at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first
    | cases success
    | split at success
  all_goals
    have identity := List.find?_some (by assumption)
    simp only [beq_iff_eq] at identity
    have live := checkedAt_ok (α := Allocation) (by assumption)
    apply PoolEffect.release
    · simpa only [identity] using (liveAllocation_ok _ _ _ live).1
    · simp_all

#print axioms returnArray_effect

/-- Obtaining a shared pool produces a checked non-null object reference. -/
theorem sharedPool_valid {memory : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} (success : sharedPool memory element = .ok receiver) :
    (.object receiver : Value).Valid memory := by
  unfold sharedPool at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first
    | solve |
        have checked := formObject_result_valid (by assumption)
        have same := formObject_returns_input (by assumption)
        simpa only [same] using checked
    | cases success
    | split at success

#print axioms sharedPool_valid

/-- The returned allocation remains live whenever it was live before the return. -/
theorem returnedMemory_allocations (memory : Memory) (lease : PoolLease) (clear : Bool) :
    (returnedMemory memory lease clear).allocations = memory.allocations := rfl

#print axioms returnedMemory_allocations

/-- Every alias loses both read and write authority when its rental is returned. -/
theorem returnedMemory_noAuthority (memory : Memory) (lease : PoolLease) (clear writing : Bool)
    (offset : Nat) :
    permitted (returnedMemory memory lease clear) writing ⟨lease.identity, offset⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  obtain ⟨view, member, contains⟩ := List.any_eq_true.mp allowed
  have other := (List.mem_filter.mp member).2
  simp only [Bool.and_eq_true] at contains
  have same := contains.1
  simp only [viewContains, decide_eq_true_eq] at same
  simp [same.1] at other

#print axioms returnedMemory_noAuthority

/-- Requested clearing covers every byte of the retained array, including excess capacity. -/
theorem returnedMemory_cleared (memory : Memory) (lease : PoolLease)
    (retained : lease.retainOnReturn = true) (offset : Nat)
    (inside : offset < lease.length * lease.element.width) :
    (returnedMemory memory lease true).cells lease.identity offset = ⟨0, true⟩ := by
  simp [returnedMemory, retained, inside]

#print axioms returnedMemory_cleared

/-- Returning a discarded buffer leaves its bytes unchanged, even when clearing was requested. -/
theorem returnedMemory_discarded (memory : Memory) (lease : PoolLease) (clear : Bool)
    (discarded : lease.retainOnReturn = false) :
    (returnedMemory memory lease clear).cells = memory.cells := by
  funext identity offset
  simp [returnedMemory, discarded]

#print axioms returnedMemory_discarded

/-- Return never changes the contents of a different allocation. -/
theorem returnedMemory_other (memory : Memory) (lease : PoolLease) (clear : Bool)
    (identity offset : Nat) (other : identity ≠ lease.identity) :
    (returnedMemory memory lease clear).cells identity offset = memory.cells identity offset := by
  simp [returnedMemory, other]

#print axioms returnedMemory_other

/-- Removing a rental's views preserves authority over every other allocation. -/
theorem returnedMemory_otherAuthority (memory : Memory) (lease : PoolLease) (clear writing : Bool)
    (reference : Reference) (other : reference.allocation ≠ lease.identity) :
    permitted (returnedMemory memory lease clear) writing reference =
      permitted memory writing reference := by
  simp only [permitted, returnedMemory, List.any_filter]
  apply congrArg (fun predicate => memory.views.any predicate)
  funext view
  by_cases same : view.allocation = lease.identity
  · simp [same, viewContains, Ne.symm other]
  · simp [same]

#print axioms returnedMemory_otherAuthority

/-- A return removes this rental from the set of outstanding obligations. -/
theorem returnedMemory_consumes (memory : Memory) (lease : PoolLease) (clear : Bool) :
    lease.identity ∉ (returnedMemory memory lease clear).pools.obligations := by
  intro member
  obtain ⟨entry, active, identity⟩ := List.mem_map.mp member
  obtain ⟨listed, owned⟩ := List.mem_filter.mp active
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp listed
  by_cases same : original.identity = lease.identity <;> simp_all

#print axioms returnedMemory_consumes

/-- Balanced cleanup of a method starting without rentals leaves no outstanding rentals. -/
theorem PoolBalanced.noOutstanding {before after : Memory}
    (balanced : PoolBalanced before after) (empty : before.pools.obligations = []) :
    after.pools.obligations = [] := by
  unfold PoolBalanced at balanced
  rw [empty] at balanced
  exact List.perm_nil.mp balanced.symm

#print axioms PoolBalanced.noOutstanding

end CIL.Safety
