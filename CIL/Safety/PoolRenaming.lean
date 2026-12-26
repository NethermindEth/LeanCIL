import CIL.Safety.ArrayPoolEffects
import CIL.Safety.ArrayAllocationRenaming
import CIL.Safety.ReferenceRenaming
import CIL.Safety.CheckedReferenceBounds

/-!
# Pool identities under allocation renaming

Shared receivers and rental storage follow the allocation map.
Runtime outcomes retain their capacities, bytes, rental numbers and retention decisions.
-/

namespace CIL.Safety

/-- Mapping only values in an association list preserves its selected key. -/
private theorem poolLookup_map (bindings : List (CIL.ArrayElement × Nat))
    (mapping : Nat → Nat) (element : CIL.ArrayElement) :
    (bindings.map fun binding => (binding.1, mapping binding.2)).lookup element =
      (bindings.lookup element).map mapping := by
  induction bindings with
  | nil => rfl
  | cons binding rest induction =>
    obtain ⟨key, value⟩ := binding
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp_all [List.lookup_cons]

#print axioms poolLookup_map

/-- A bound shared-pool receiver names an already issued allocation. -/
private theorem poolLookup_bounded {state : PoolState} {limit : Nat}
    (bounded : state.Bounded limit) {element : CIL.ArrayElement} {identity : Nat}
    (found : state.shared.lookup element = some identity) : identity < limit := by
  obtain ⟨earlier, later, shared, _⟩ := List.lookup_eq_some_iff.mp found
  apply bounded identity
  simp [PoolState.identities, shared]

#print axioms poolLookup_bounded

/-- Shared-pool lookup produces corresponding object references. -/
theorem Memory.Renamed.sharedPool {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (element : CIL.ArrayElement) :
    ResultRenamed mapping (fun left right => right = mapping.managedReference left)
      (sharedPool source element) (sharedPool target element) := by
  unfold CIL.Safety.sharedPool
  rw [related.pools]
  simp only [PoolState.mapIds, poolLookup_map]
  cases found : source.pools.shared.lookup element with
  | none => exact .error _
  | some identity =>
    simp only [Option.map_some]
    have issued := poolLookup_bounded related.poolsIssued found
    apply (related.formObject (.address ⟨identity, 0⟩) issued).bind
    intro left right _
    exact .ok rfl

#print axioms Memory.Renamed.sharedPool

/-- Matching a shared receiver preserves its pool identity under an allocation renaming. -/
theorem Memory.Renamed.poolReceiver {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (formed : source.WellFormed) (element : CIL.ArrayElement) (receiver : ManagedReference)
    (bound : receiver.Below mapping.sourceLimit) :
    ResultRenamed mapping (fun left right => right = mapping.image left)
      (poolReceiver source element receiver)
      (poolReceiver target element (mapping.managedReference receiver)) := by
  cases receiver with
  | null => exact .error _
  | address reference =>
    simp only [CIL.Safety.poolReceiver, AllocationRenaming.managedReference,
      beq_iff_eq, reduceCtorEq, Bool.false_eq_true, ite_false,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    apply (related.sharedPool element).bindWithSuccess
    intro expected other success same
    subst other
    have issued : expected.Below mapping.sourceLimit := by
      rw [related.sourceLimit]
      exact Value.Valid.below formed (sharedPool_valid success)
    cases expected with
    | null => exact .error _
    | address expected =>
      have equal : mapping.reference reference = mapping.reference expected ↔
          reference = expected :=
        ⟨mapping.reference_injective reference expected bound issued, congrArg mapping.reference⟩
      simp only [AllocationRenaming.managedReference, bne_iff_ne,
        ne_eq, ManagedReference.address.injEq, equal]
      split <;> first | exact .error _ | exact .ok rfl

#print axioms Memory.Renamed.poolReceiver

/-- Selection predicates need agree only on the rentals actually present in the history. -/
private theorem poolFind_congr (leases : List PoolLease) (left right : PoolLease → Bool)
    (same : ∀ lease ∈ leases, left lease = right lease) :
    leases.find? left = leases.find? right := by
  induction leases with
  | nil => rfl
  | cons lease leases induction =>
    simp only [List.find?_cons, same lease (List.mem_cons_self ..)]
    split
    · rfl
    · exact induction fun entry member => same entry (List.mem_cons_of_mem _ member)

#print axioms poolFind_congr

/-- Rental history retains the allocation identities of its recorded arrays and pool objects. -/
private theorem lease_bounded {state : PoolState} {limit : Nat} (bounded : state.Bounded limit)
    {lease : PoolLease} (member : lease ∈ state.leases) :
    lease.identity < limit ∧ lease.pool < limit := by
  constructor <;> apply bounded _ <;>
    simp only [PoolState.identities, List.mem_append, List.mem_flatMap]
  · exact Or.inr ⟨lease, member, by simp⟩
  · exact Or.inr ⟨lease, member, by simp⟩

#print axioms lease_bounded

/-- Selecting a rental by allocation identity selects its renamed record. -/
theorem Memory.Renamed.poolLease {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (identity : Nat) (issued : identity < mapping.sourceLimit) :
    target.pools.leases.find? (·.identity == mapping.image identity) =
      (source.pools.leases.find? (·.identity == identity)).map (fun lease =>
        { lease with
          identity := mapping.image lease.identity
          pool := mapping.image lease.pool }) := by
  rw [related.pools]
  simp only [PoolState.mapIds, List.find?_map]
  congr 1
  apply poolFind_congr
  intro lease member
  have bound := (lease_bounded related.poolsIssued member).1
  have equal : mapping.image lease.identity = mapping.image identity ↔ lease.identity = identity :=
    ⟨mapping.injective _ _ bound issued, congrArg mapping.image⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, beq_iff_eq, equal]

#print axioms Memory.Renamed.poolLease

/-- Returning corresponding rentals preserves allocation, cell and authority correspondence. -/
theorem Memory.Renamed.returnedMemory {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (lease : PoolLease)
    (issued : lease.identity < mapping.sourceLimit) (clear : Bool) :
    Memory.Renamed mapping scopes (returnedMemory source lease clear)
      (returnedMemory target
        { lease with identity := mapping.image lease.identity, pool := mapping.image lease.pool }
        clear) := by
  refine ⟨related.sourceLimit, related.targetLimit, related.allocations, ?_, ?_,
    related.staticBindings, related.stackLimit, related.heapBudget, related.slots, related.literals,
    related.literalsIssued, ?_, ?_, related.collections, related.frameLabels⟩
  · intro identity bound offset
    have same : mapping.image identity = mapping.image lease.identity ↔ identity = lease.identity :=
      ⟨mapping.injective _ _ bound issued, congrArg mapping.image⟩
    simp only [CIL.Safety.returnedMemory, Bool.and_eq_true, beq_iff_eq, same,
      related.cells identity bound offset]
  · intro reference bound writing
    have same : mapping.image reference.allocation = mapping.image lease.identity ↔
        reference.allocation = lease.identity :=
      ⟨mapping.injective _ _ bound issued, congrArg mapping.image⟩
    by_cases returned : reference.allocation = lease.identity
    · cases reference
      subst_vars
      rw [returnedMemory_noAuthority]
      exact returnedMemory_noAuthority _ _ _ _ _
    · rw [returnedMemory_otherAuthority _ _ _ _ _ returned]
      rw [returnedMemory_otherAuthority _ _ _ _ _ (by
        change mapping.image reference.allocation ≠ mapping.image lease.identity
        exact fun equal => returned (same.mp equal))]
      exact related.permissions reference bound writing
  · simp only [CIL.Safety.returnedMemory, related.pools, PoolState.mapIds, List.map_map]
    congr 1
    apply List.map_congr_left
    intro entry member
    have bound := (lease_bounded related.poolsIssued member).1
    have same : mapping.image entry.identity = mapping.image lease.identity ↔
        entry.identity = lease.identity :=
      ⟨mapping.injective _ _ bound issued, congrArg mapping.image⟩
    simp only [Function.comp_apply, beq_iff_eq, same]
    split <;> rfl
  · intro identity member
    have same : (CIL.Safety.returnedMemory source lease clear).pools.identities =
        source.pools.identities := by
      simp [CIL.Safety.returnedMemory, PoolState.identities, List.flatMap_map, apply_ite]
    rw [same] at member
    exact related.poolsIssued identity member

#print axioms Memory.Renamed.returnedMemory

/-- A successful receiver check returns the identity already bounded by its operand. -/
private theorem poolReceiver_bounded {memory : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} {identity limit : Nat} (bound : receiver.Below limit)
    (success : poolReceiver memory element receiver = .ok identity) : identity < limit := by
  unfold CIL.Safety.poolReceiver at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first | cases success | split at success
  all_goals exact bound

#print axioms poolReceiver_bounded

/-- Related storage classes agree on whether storage can be rented from an array pool. -/
private theorem managedHeap_related {scopes : Nat → Nat → Prop} {left right : StorageKind}
    (related : StorageKind.Related scopes left right) :
    right = .managedHeap ↔ left = .managedHeap := by cases related <;> simp

#print axioms managedHeap_related

/-- Returning a rental transports its checks, clearing and ownership consumption. -/
theorem Memory.Renamed.returnArray {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (element : CIL.ArrayElement) (receiver : ManagedReference) (view : ArrayView) (clear : Bool)
    (receiverBound : receiver.Below mapping.sourceLimit)
    (viewBound : view.reference.Below mapping.sourceLimit) :
    ResultRenamed mapping (Memory.Renamed mapping scopes)
      (returnArray source element receiver view clear)
      (returnArray target element (mapping.managedReference receiver)
        (mapping.arrayView view) clear) := by
  unfold CIL.Safety.returnArray
  apply (related.poolReceiver formed element receiver receiverBound).bindWithSuccess
  intro pool otherPool selected same
  subst otherPool
  have poolBound := poolReceiver_bounded receiverBound selected
  cases origin : view.reference with
  | null =>
    simp only [AllocationRenaming.arrayView, origin, AllocationRenaming.managedReference]
    exact .error _
  | address reference =>
    have bound : reference.allocation < mapping.sourceLimit := by
      simpa only [origin, ManagedReference.Below] using viewBound
    simp only [AllocationRenaming.arrayView, origin, AllocationRenaming.managedReference,
      AllocationRenaming.reference]
    rw [related.poolLease reference.allocation bound]
    cases found : source.pools.leases.find? (·.identity == reference.allocation) with
    | none => exact .error _
    | some lease =>
      have issued := lease_bounded related.poolsIssued (List.mem_of_find?_eq_some found)
      have poolSame : mapping.image lease.pool = mapping.image pool ↔ lease.pool = pool :=
        ⟨mapping.injective _ _ issued.2 poolBound, congrArg mapping.image⟩
      simp only [Option.map_some, Bool.or_eq_true, bne_iff_ne, ne_eq, poolSame]
      split
      · exact .error _
      split
      · exact .error _
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      apply ((related.liveAllocation reference.allocation bound).checkedAt
        (.address reference) 0).bind
      intro allocation otherAllocation allocations
      have kind := managedHeap_related allocations.kind
      simp only [kind, ← allocations.layout]
      split
      · exact .error _
      split
      · have accessSame := related.access reference bound allocation.layout.size 1 true
        simp only [AllocationRenaming.reference] at accessSame
        rw [accessSame]
        apply ((ResultEquivalent.eq_refl
          (CIL.Safety.access source reference allocation.layout.size 1 true)).checkedAt
          (.address reference)
          allocation.layout.size).bind
        intro _ _ _
        exact .ok (related.returnedMemory lease issued.1 clear)
      · exact .ok (related.returnedMemory lease issued.1 clear)

#print axioms Memory.Renamed.returnArray

/-- Storage selected for reuse has the same bytes after renaming its pool and allocation. -/
theorem Memory.Renamed.poolContents {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (element : CIL.ArrayElement) (choice : PoolRentChoice)
    (poolBound : choice.pool < mapping.sourceLimit) :
    ResultRenamed mapping Eq (poolContents source element choice)
      (poolContents target element { choice with pool := mapping.image choice.pool }) := by
  unfold CIL.Safety.poolContents
  cases contents : choice.contents with
  | allocated bytes | supplied bytes => exact .ok rfl
  | reused number =>
    rw [related.pools]
    simp only [PoolState.mapIds, List.find?_map, Function.comp_def]
    cases found : source.pools.leases.find? (·.number == number) with
    | none => exact .error _
    | some lease =>
      have issued := lease_bounded related.poolsIssued (List.mem_of_find?_eq_some found)
      have poolSame : mapping.image lease.pool = mapping.image choice.pool ↔
          lease.pool = choice.pool :=
        ⟨mapping.injective _ _ issued.2 poolBound, congrArg mapping.image⟩
      simp only [Option.map_some, Bool.or_eq_true, bne_iff_ne, ne_eq, poolSame]
      split
      · exact .error _
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      apply ((related.liveAllocation lease.identity issued.1).checkedAt
        (.address ⟨lease.identity, 0⟩) 0).bind
      intro allocation otherAllocation allocations
      have kind := managedHeap_related allocations.kind
      simp only [kind, ← allocations.layout]
      split
      · exact .error _
      exact .ok (funext (related.cells lease.identity issued.1)).symm

#print axioms Memory.Renamed.poolContents

/-- Consuming a previous rental preserves its position and commutes with identity renaming. -/
private theorem consumePoolStorage_map (contents : PoolContents) (leases : List PoolLease)
    (mapping : Nat → Nat) :
    consumePoolStorage contents (leases.map fun lease =>
      { lease with identity := mapping lease.identity, pool := mapping lease.pool }) =
    (consumePoolStorage contents leases).map (fun lease =>
      { lease with identity := mapping lease.identity, pool := mapping lease.pool }) := by
  cases contents with
  | allocated | supplied => rfl
  | reused number =>
    simp only [consumePoolStorage, List.map_map]
    apply List.map_congr_left
    intro lease _
    simp only [Function.comp_apply]
    split <;> rfl

#print axioms consumePoolStorage_map

/-- Installing corresponding rental bytes and obligations preserves the extended allocation map. -/
theorem Memory.Renamed.rentedMemory {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target allocated otherAllocated : Memory}
    (related : Memory.Renamed mapping scopes allocated otherAllocated)
    (pools : target.pools = source.pools.mapIds mapping.image)
    (view : ArrayView) (identity : Nat) (issued : identity < mapping.sourceLimit)
    (choice : PoolRentChoice) (remaining : List PoolRentChoice) (cells : Nat → Cell)
    (bounded : (rentedMemory source allocated view identity choice remaining cells).pools.Bounded
      mapping.sourceLimit) :
    Memory.Renamed mapping scopes
      (rentedMemory source allocated view identity choice remaining cells)
      (rentedMemory target otherAllocated (mapping.arrayView view) (mapping.image identity)
        { choice with pool := mapping.image choice.pool }
        (remaining.map fun entry => { entry with pool := mapping.image entry.pool }) cells) := by
  refine ⟨related.sourceLimit, related.targetLimit, related.allocations, ?_, related.permissions,
    related.staticBindings, related.stackLimit, related.heapBudget, related.slots, related.literals,
    related.literalsIssued, ?_, bounded, related.collections, related.frameLabels⟩
  · intro other bound offset
    have same : mapping.image other = mapping.image identity ↔ other = identity :=
      ⟨mapping.injective _ _ bound issued, congrArg mapping.image⟩
    simp only [CIL.Safety.rentedMemory, beq_iff_eq, same]
    split <;> first | rfl | exact related.cells other bound offset
  · simp only [CIL.Safety.rentedMemory, pools, PoolState.mapIds, PoolState.nextNumber,
      List.foldl_map, List.map_cons, AllocationRenaming.arrayView, consumePoolStorage_map]

#print axioms Memory.Renamed.rentedMemory

/-- Fresh array allocation faults depend on the requested shape, never on allocation names. -/
theorem allocateArray_error {mapping : AllocationRenaming} {source target : Memory}
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (element : CIL.ArrayElement) (length : Nat) (fault : ExecutionFault)
    (failed : allocateArray source element length = .error fault) :
    allocateArray target element length = .error (mapping.fault fault) := by
  unfold allocateArray allocate at failed ⊢
  simp only [sourceFormed.fresh, targetFormed.fresh] at failed ⊢
  repeat' first
    | solve | cases failed
    | (cases failed; rfl)
    | (split at failed <;> simp_all only [ite_true, ite_false, Bool.false_eq_true])
    | (simp only [checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
        at failed ⊢)

#print axioms allocateArray_error

/-- Rent extends the allocation map for the fresh rental and keeps every earlier mapping. -/
theorem Memory.Renamed.rentArray {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (element : CIL.ArrayElement) (receiver : ManagedReference) (minimumLength : BitVec 32)
    (bound : receiver.Below mapping.sourceLimit) :
    ∃ later, mapping.Extends later ∧ ResultRenamed later
      (fun left right => right.1 = later.arrayView left.1 ∧
        Memory.Renamed later scopes left.2 right.2)
      (rentArray source element receiver minimumLength)
      (rentArray target element (mapping.managedReference receiver) minimumLength) := by
  unfold CIL.Safety.rentArray
  apply (related.poolReceiver sourceFormed element receiver bound).bindExtending
  intro pool otherPool selected same
  subst otherPool
  have poolBound := poolReceiver_bounded bound selected
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  split
  · exact ⟨mapping, .refl _, .error _⟩
  split
  · exact ⟨mapping, .refl _, .error _⟩
  have freshSource : source.pools.leases.any (·.identity == source.nextIdentity) = false := by
    apply Bool.eq_false_iff.mpr
    intro recorded
    obtain ⟨lease, member, equal⟩ := List.any_eq_true.mp recorded
    have bound := (lease_bounded sourceFormed.pools member).1
    simp only [beq_iff_eq] at equal
    omega
  have freshTarget : target.pools.leases.any (·.identity == target.nextIdentity) = false := by
    apply Bool.eq_false_iff.mpr
    intro recorded
    obtain ⟨lease, member, equal⟩ := List.any_eq_true.mp recorded
    have bound := (lease_bounded targetFormed.pools member).1
    simp only [beq_iff_eq] at equal
    omega
  simp only [freshSource, freshTarget, Bool.false_eq_true, ite_false,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  have choices : target.pools.choices = source.pools.choices.map
      (fun choice => { choice with pool := mapping.image choice.pool }) := by
    rw [related.pools]; rfl
  rw [choices]
  cases outcomes : source.pools.choices with
  | nil => exact ⟨mapping, .refl _, .error _⟩
  | cons choice remaining =>
    have choiceBound : choice.pool < mapping.sourceLimit := related.poolsIssued _ (by
      simp [PoolState.identities, outcomes])
    have poolSame : mapping.image choice.pool = mapping.image pool ↔ choice.pool = pool :=
      ⟨mapping.injective _ _ choiceBound poolBound, congrArg mapping.image⟩
    simp only [List.map_cons, Bool.or_eq_true, bne_iff_ne, ne_eq, poolSame]
    split
    · exact ⟨mapping, .refl _, .error _⟩
    split
    · exact ⟨mapping, .refl _, .error _⟩
    apply (related.poolContents element choice choiceBound).bindExtending
    intro cells otherCells _ equal
    subst otherCells
    cases allocated : CIL.Safety.allocateArray source element choice.length with
    | error fault =>
      rw [allocateArray_error sourceFormed targetFormed element choice.length fault allocated]
      exact ⟨mapping, .refl _, .error _⟩
    | ok result =>
      obtain ⟨view, allocatedMemory⟩ := result
      obtain ⟨otherAllocated, targetAllocated, memories⟩ := related.allocateArray sourceFormed
        targetFormed staticBounds element choice.length view allocatedMemory allocated
      rw [targetAllocated]
      refine ⟨mapping.allocate, mapping.allocate_extends, .ok ⟨rfl, ?_⟩⟩
      have fresh : source.nextIdentity < mapping.allocate.sourceLimit := by
        simp [AllocationRenaming.allocate, related.sourceLimit]
      have image : mapping.allocate.image source.nextIdentity = target.nextIdentity := by
        rw [← related.sourceLimit, mapping.allocate_fresh, related.targetLimit]
      have oldPools : target.pools = source.pools.mapIds mapping.allocate.image := by
        rw [related.pools]
        exact source.pools.mapIds_congr _ _ fun identity member =>
          (mapping.allocate_extends.image identity (related.poolsIssued identity member)).symm
      have poolsBounded := (PoolEffect.rent (allocateArray_effect allocated)
        choice remaining cells outcomes).wellFormed sourceFormed
      have bounded : (CIL.Safety.rentedMemory source allocatedMemory view source.nextIdentity
          choice remaining cells).pools.Bounded mapping.allocate.sourceLimit := by
        rw [memories.sourceLimit]
        exact poolsBounded.pools
      have result := memories.rentedMemory oldPools view source.nextIdentity fresh choice
        remaining cells bounded
      rw [image] at result
      have choiceSame : mapping.allocate.image choice.pool = mapping.image choice.pool :=
        mapping.allocate_extends.image _ choiceBound
      have restSame : remaining.map (fun entry =>
          { entry with pool := mapping.allocate.image entry.pool }) =
          remaining.map (fun entry => { entry with pool := mapping.image entry.pool }) := by
        apply List.map_congr_left
        intro entry member
        have issued : entry.pool < mapping.sourceLimit := related.poolsIssued _ (by
          simp only [PoolState.identities, outcomes, List.mem_append, List.mem_map]
          exact Or.inl (Or.inr ⟨entry, List.mem_cons_of_mem _ member, rfl⟩))
        rw [mapping.allocate_extends.image _ issued]
      simpa only [choiceSame, restSame] using result

#print axioms Memory.Renamed.rentArray

end CIL.Safety
