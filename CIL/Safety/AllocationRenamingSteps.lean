import CIL.Safety.MemoryRenaming
import CIL.Safety.MemoryLemmas

/-!
# Fresh allocations under renaming

Fresh source and target allocations extend their identity correspondence. Views in a
well-formed memory cannot grant permissions to an identity not yet allocated.
-/

namespace CIL.Safety

/-- A well-formed memory has no allocation at its next fresh identity. -/
theorem Memory.WellFormed.fresh {memory : Memory} (formed : memory.WellFormed) :
    memory.allocations memory.nextIdentity = none := by
  cases found : memory.allocations memory.nextIdentity with
  | none => rfl
  | some allocation => exact False.elim (Nat.lt_irrefl _ (formed.allocations _ _ found).1)
#print axioms Memory.WellFormed.fresh

/-- Existing well-formed views grant no authority to future allocation identities. -/
theorem Memory.WellFormed.future_permission {memory : Memory} (formed : memory.WellFormed)
    (reference : Reference) (future : memory.nextIdentity ≤ reference.allocation) (writing : Bool) :
    permitted memory writing reference = false := by
  simp only [permitted, List.any_eq_false]
  intro view member
  obtain ⟨allocation, present, _⟩ := formed.views view member
  have bound : view.allocation < memory.nextIdentity :=
    (formed.allocations view.allocation allocation present).1
  have different : view.allocation ≠ reference.allocation :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le bound future)
  simp [viewContains, different]
#print axioms Memory.WellFormed.future_permission

/-- A well-formed memory holds no collection contents at its next identity. -/
theorem Memory.WellFormed.noCollection {memory : Memory} (formed : memory.WellFormed) :
    memory.collections memory.nextIdentity = none := by
  cases held : memory.collections memory.nextIdentity with
  | none => rfl
  | some state => exact absurd (formed.collections _ state held) (Nat.lt_irrefl _)
#print axioms Memory.WellFormed.noCollection

/-- Paired fresh allocations extend the identity map and preserve all related observations. -/
theorem Memory.Renamed.allocate {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (sourceDescriptor targetDescriptor : Allocation)
    (descriptors : Allocation.Related scopes sourceDescriptor targetDescriptor)
    (valid : sourceDescriptor.valid = true)
    (labels : ∀ sourceLabel targetLabel, sourceDescriptor.kind = .frame sourceLabel →
      targetDescriptor.kind = .frame targetLabel →
        mapping.allocate.LabelsOrdered sourceLabel targetLabel :=
      by intro _ _ kind; cases kind) :
    ∃ sourceAfter targetAfter,
      allocate source sourceDescriptor = .ok (source.nextIdentity, sourceAfter) ∧
      allocate target targetDescriptor = .ok (target.nextIdentity, targetAfter) ∧
      Memory.Renamed mapping.allocate scopes sourceAfter targetAfter := by
  let sourceAfter : Memory := { source with
    allocations := fun identity => if identity = source.nextIdentity then some sourceDescriptor
      else source.allocations identity
    cells := fun identity offset => if identity = source.nextIdentity then ⟨0, false⟩
      else source.cells identity offset
    slots := fun identity offset => if identity = source.nextIdentity then .null
      else source.slots identity offset
    nextIdentity := source.nextIdentity + 1 }
  let targetAfter : Memory := { target with
    allocations := fun identity => if identity = target.nextIdentity then some targetDescriptor
      else target.allocations identity
    cells := fun identity offset => if identity = target.nextIdentity then ⟨0, false⟩
      else target.cells identity offset
    slots := fun identity offset => if identity = target.nextIdentity then .null
      else target.slots identity offset
    nextIdentity := target.nextIdentity + 1 }
  have freshImage : mapping.allocate.image source.nextIdentity = target.nextIdentity := by
    rw [← related.sourceLimit, mapping.allocate_fresh, related.targetLimit]
  refine ⟨sourceAfter, targetAfter, ?_, ?_, ?_⟩
  · simp [CIL.Safety.allocate, valid, sourceFormed.fresh, sourceAfter]
  · simp [CIL.Safety.allocate, ← descriptors.valid, valid, targetFormed.fresh, targetAfter]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, related.stackLimit, related.heapBudget, ?_, ?_,
    fun binding member => Nat.lt_succ_of_lt (related.literalsIssued binding member), ?_,
    related.poolsIssued.mono (Nat.le_succ _), ?_, ?_⟩
  · simp only [AllocationRenaming.allocate, sourceAfter, related.sourceLimit]
  · simp only [AllocationRenaming.allocate, targetAfter, related.targetLimit]
  · intro identity bound
    change identity < mapping.sourceLimit + 1 at bound
    by_cases old : identity < mapping.sourceLimit
    · have sourceDifferent : identity ≠ source.nextIdentity := by
        rw [← related.sourceLimit]
        exact Nat.ne_of_lt old
      have targetDifferent : mapping.image identity ≠ target.nextIdentity := by
        rw [← related.targetLimit]
        exact Nat.ne_of_lt (mapping.bounded identity old)
      simpa only [sourceAfter, targetAfter, AllocationRenaming.allocate, old, ite_true,
        sourceDifferent, targetDifferent, ite_false] using related.allocations identity old
    · have fresh : identity = mapping.sourceLimit := by omega
      subst identity
      simp only [sourceAfter, targetAfter, related.sourceLimit, freshImage, ite_true]
      exact .some descriptors
  · intro identity bound offset
    change identity < mapping.sourceLimit + 1 at bound
    by_cases old : identity < mapping.sourceLimit
    · have sourceDifferent : identity ≠ source.nextIdentity := by
        rw [← related.sourceLimit]
        exact Nat.ne_of_lt old
      have targetDifferent : mapping.image identity ≠ target.nextIdentity := by
        rw [← related.targetLimit]
        exact Nat.ne_of_lt (mapping.bounded identity old)
      simpa only [sourceAfter, targetAfter, AllocationRenaming.allocate, old, ite_true,
        sourceDifferent, targetDifferent, ite_false] using related.cells identity old offset
    · have fresh : identity = mapping.sourceLimit := by omega
      subst identity
      simp [sourceAfter, targetAfter, related.sourceLimit, freshImage]
  · intro reference bound writing
    change reference.allocation < mapping.sourceLimit + 1 at bound
    by_cases old : reference.allocation < mapping.sourceLimit
    · change permitted target writing (mapping.allocate.reference reference) =
        permitted source writing reference
      rw [mapping.allocate_extends.reference reference old]
      exact related.permissions reference old writing
    · have fresh : reference.allocation = mapping.sourceLimit :=
        Nat.le_antisymm (Nat.le_of_lt_succ bound) (Nat.le_of_not_gt old)
      have sourceFresh : source.nextIdentity ≤ reference.allocation := by
        simp only [fresh, related.sourceLimit, Nat.le_refl]
      have targetFresh : target.nextIdentity ≤
          (mapping.allocate.reference reference).allocation := by
        simp only [AllocationRenaming.reference, fresh, AllocationRenaming.allocate_fresh,
          related.targetLimit, Nat.le_refl]
      exact (targetFormed.future_permission _ targetFresh writing).trans
        (sourceFormed.future_permission _ sourceFresh writing).symm
  · change target.staticBindings = source.staticBindings.map _
    rw [related.staticBindings]
    apply List.map_congr_left
    intro binding member
    exact congrArg (fun reference => (binding.1, reference))
      (mapping.allocate_extends.reference binding.2 (staticBounds binding member)).symm
  · intro identity bound offset
    change identity < mapping.sourceLimit + 1 at bound
    by_cases old : identity < mapping.sourceLimit
    · have sourceDifferent : identity ≠ source.nextIdentity := by
        rw [← related.sourceLimit]
        exact Nat.ne_of_lt old
      have targetDifferent : mapping.image identity ≠ target.nextIdentity := by
        rw [← related.targetLimit]
        exact Nat.ne_of_lt (mapping.bounded identity old)
      simp only [sourceAfter, targetAfter, AllocationRenaming.allocate, old, ite_true,
        sourceDifferent, targetDifferent, ite_false, related.slots identity old offset]
      cases held : source.slots identity offset with
      | null => rfl
      | address reference =>
        have referenceOld : reference.allocation < mapping.sourceLimit := by
          rw [related.sourceLimit]
          exact sourceFormed.slots _ _ _ held
        exact congrArg ManagedReference.address
          (mapping.allocate_extends.reference reference referenceOld).symm
    · have fresh : identity = mapping.sourceLimit := by omega
      subst identity
      simp [sourceAfter, targetAfter, related.sourceLimit, freshImage,
        AllocationRenaming.managedReference]
  · change target.literals = source.literals.map _
    rw [related.literals]
    apply List.map_congr_left
    intro binding member
    exact congrArg (fun reference => (binding.1, reference))
      (mapping.allocate_extends.reference binding.2 (related.literalsIssued binding member)).symm
  · change target.pools = source.pools.mapIds mapping.allocate.image
    rw [related.pools]
    exact source.pools.mapIds_congr _ _ fun identity member =>
      (mapping.allocate_extends.image identity (related.poolsIssued identity member)).symm
  · intro identity bound
    change identity < mapping.sourceLimit + 1 at bound
    by_cases old : identity < mapping.sourceLimit
    · change target.collections (mapping.allocate.image identity) = source.collections identity
      rw [mapping.allocate_extends.image identity old]
      exact related.collections identity old
    · have fresh : identity = mapping.sourceLimit := by omega
      subst identity
      change target.collections (mapping.allocate.image mapping.sourceLimit) =
        source.collections mapping.sourceLimit
      rw [related.sourceLimit, freshImage]
      exact (Memory.WellFormed.noCollection targetFormed).trans
        (Memory.WellFormed.noCollection sourceFormed).symm
  · intro identity bound sourceLabel targetLabel sourceFound targetFound
    change identity < mapping.sourceLimit + 1 at bound
    obtain ⟨sourceAllocation, sourcePresent, sourceKind⟩ :=
      Memory.frameLabel_eq_some.mp sourceFound
    obtain ⟨targetAllocation, targetPresent, targetKind⟩ :=
      Memory.frameLabel_eq_some.mp targetFound
    by_cases old : identity < mapping.sourceLimit
    · have sourceDifferent : identity ≠ source.nextIdentity := by
        rw [← related.sourceLimit]
        exact Nat.ne_of_lt old
      have targetDifferent : mapping.image identity ≠ target.nextIdentity := by
        rw [← related.targetLimit]
        exact Nat.ne_of_lt (mapping.bounded identity old)
      simp only [sourceAfter, sourceDifferent, ite_false] at sourcePresent
      simp only [targetAfter, AllocationRenaming.allocate, old, ite_true, targetDifferent,
        ite_false] at targetPresent
      exact (related.frameLabels identity old sourceLabel targetLabel
        (Memory.frameLabel_eq_some.mpr ⟨_, sourcePresent, sourceKind⟩)
        (Memory.frameLabel_eq_some.mpr ⟨_, targetPresent, targetKind⟩)).extend
          mapping.allocate_extends
    · have fresh : identity = mapping.sourceLimit := by omega
      subst identity
      simp only [sourceAfter, related.sourceLimit, ite_true, Option.some.injEq] at sourcePresent
      simp only [targetAfter, AllocationRenaming.allocate_fresh, related.targetLimit, ite_true,
        Option.some.injEq] at targetPresent
      subst sourcePresent targetPresent
      exact labels sourceLabel targetLabel sourceKind targetKind
#print axioms Memory.Renamed.allocate
/-- A private target-only allocation leaves every source observation unchanged. -/
theorem Memory.Renamed.skipTarget {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (formed : target.WellFormed) (descriptor : Allocation) (valid : descriptor.valid = true) :
    ∃ targetAfter, CIL.Safety.allocate target descriptor = .ok (target.nextIdentity, targetAfter) ∧
      Memory.Renamed mapping.skipTarget scopes source targetAfter := by
  let targetAfter : Memory := { target with
    allocations := fun identity => if identity = target.nextIdentity then some descriptor
      else target.allocations identity
    cells := fun identity offset => if identity = target.nextIdentity then ⟨0, false⟩
      else target.cells identity offset
    slots := fun identity offset => if identity = target.nextIdentity then .null
      else target.slots identity offset
    nextIdentity := target.nextIdentity + 1 }
  refine ⟨targetAfter, ?_, related.sourceLimit, ?_, ?_, ?_, related.permissions,
    related.staticBindings, related.stackLimit, related.heapBudget, ?_, related.literals,
    related.literalsIssued, related.pools, related.poolsIssued,
      related.collections, ?_⟩
  · simp [CIL.Safety.allocate, valid, formed.fresh, targetAfter]
  · simp only [AllocationRenaming.skipTarget, targetAfter, related.targetLimit]
  · intro identity bound
    have different : mapping.image identity ≠ target.nextIdentity := by
      rw [← related.targetLimit]
      exact Nat.ne_of_lt (mapping.bounded identity bound)
    simpa only [targetAfter, AllocationRenaming.skipTarget, different, ite_false]
      using related.allocations identity bound
  · intro identity bound offset
    have different : mapping.image identity ≠ target.nextIdentity := by
      rw [← related.targetLimit]
      exact Nat.ne_of_lt (mapping.bounded identity bound)
    simpa only [targetAfter, AllocationRenaming.skipTarget, different, ite_false]
      using related.cells identity bound offset
  · intro identity bound offset
    have different : mapping.image identity ≠ target.nextIdentity := by
      rw [← related.targetLimit]
      exact Nat.ne_of_lt (mapping.bounded identity bound)
    simp only [targetAfter, AllocationRenaming.skipTarget, different, ite_false]
    rw [related.slots identity bound offset]
    rfl
  · intro identity bound sourceLabel targetLabel sourceFound targetFound
    have different : mapping.image identity ≠ target.nextIdentity := by
      rw [← related.targetLimit]
      exact Nat.ne_of_lt (mapping.bounded identity bound)
    have targetOld : target.frameLabel (mapping.image identity) = some targetLabel := by
      simpa only [Memory.frameLabel, targetAfter, AllocationRenaming.skipTarget, different,
        ite_false] using targetFound
    exact (related.frameLabels identity bound sourceLabel targetLabel sourceFound
      targetOld).extend mapping.skipTarget_extends
#print axioms Memory.Renamed.skipTarget
end CIL.Safety
