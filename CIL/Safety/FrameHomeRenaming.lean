import CIL.Safety.AllocationRenamingSteps
import CIL.Safety.MemoryRenamingOperations
import CIL.Safety.StaticWorld
import CIL.Safety.Frames

/-!
# Frame homes under allocation renaming

Corresponding homes extend the allocation map, while deleted target-only homes leave
the source image untouched. Activation labels are related separately from allocation
identities, including when a source activation allocated no homes.
-/

namespace CIL.Safety

/-- A valid static registry in well-formed memory contains no future allocation identity. -/
theorem StaticRegistryValid.bounded {memory : Memory} (registry : StaticRegistryValid memory)
    (formed : memory.WellFormed) :
    ∀ binding ∈ memory.staticBindings, binding.2.allocation < memory.nextIdentity := by
  intro binding member
  obtain ⟨allocation, present, _⟩ := registry.2 binding member
  exact (formed.allocations _ _ present).1
#print axioms StaticRegistryValid.bounded

/-- Related activation homes allocate corresponding fresh storage and writable views, with the
    same reserved intervals. -/
theorem Memory.Renamed.allocateHome {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (sourceActivation targetActivation width alignment : Nat)
    (scope : scopes sourceActivation targetActivation)
    (labels : mapping.LabelsOrdered sourceActivation targetActivation)
    (bounded : width < nativeLimit) (positive : 0 < alignment)
    (reserved : List (Nat × Nat) := [])
    (fit : ∀ slot ∈ reserved, 0 < slot.2 ∧ slot.1 + slot.2 ≤ width := by simp) :
    ∃ sourceAfter targetAfter,
      allocateHome source sourceActivation width alignment reserved =
        .ok (⟨source.nextIdentity, 0⟩, sourceAfter) ∧
      allocateHome target targetActivation width alignment reserved =
        .ok (⟨target.nextIdentity, 0⟩, targetAfter) ∧
      Memory.Renamed mapping.allocate scopes sourceAfter targetAfter := by
  have descriptors : Allocation.Related scopes
      ⟨.frame sourceActivation, ⟨width, alignment, reserved⟩, true, [width]⟩
      ⟨.frame targetActivation, ⟨width, alignment, reserved⟩, true, [width]⟩ :=
    ⟨.frame scope, rfl, rfl, rfl⟩
  have valid : (Allocation.mk (.frame sourceActivation)
      ⟨width, alignment, reserved⟩ true [width]).valid = true := by
    simp only [Allocation.valid, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨bounded, positive⟩, Nat.le_refl _⟩, fun slot member => fit slot member⟩
  obtain ⟨sourceAllocated, targetAllocated, sourceMade, targetMade, allocated⟩ :=
    related.allocate sourceFormed targetFormed staticBounds _ _ descriptors valid
      fun _ _ sourceKind targetKind => by
        cases sourceKind; cases targetKind; exact labels.extend mapping.allocate_extends
  have freshBound : source.nextIdentity < mapping.allocate.sourceLimit := by
    change source.nextIdentity < mapping.sourceLimit + 1
    rw [related.sourceLimit]
    exact Nat.lt_succ_self _
  have freshImage : mapping.allocate.image source.nextIdentity = target.nextIdentity := by
    rw [← related.sourceLimit, mapping.allocate_fresh, related.targetLimit]
  refine ⟨{ sourceAllocated with
      views := ⟨source.nextIdentity, 0, width, true, true⟩ :: sourceAllocated.views },
    { targetAllocated with
      views := ⟨target.nextIdentity, 0, width, true, true⟩ :: targetAllocated.views }, ?_, ?_, ?_⟩
  · simp only [CIL.Safety.allocateHome, sourceMade, checkedAt, Except.mapError,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  · simp only [CIL.Safety.allocateHome, targetMade, checkedAt, Except.mapError,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  simpa only [AllocationRenaming.view, freshImage] using
    allocated.prependView ⟨source.nextIdentity, 0, width, true, true⟩ freshBound
#print axioms Memory.Renamed.allocateHome

/-- A deleted target home gains only private writable authority outside the source image. -/
theorem Memory.Renamed.skipHome {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (formed : target.WellFormed)
    (activation width alignment : Nat) (bounded : width < nativeLimit)
    (positive : 0 < alignment) (reserved : List (Nat × Nat) := [])
    (fit : ∀ slot ∈ reserved, 0 < slot.2 ∧ slot.1 + slot.2 ≤ width := by simp) :
    ∃ targetAfter, CIL.Safety.allocateHome target activation width alignment reserved =
      .ok (⟨target.nextIdentity, 0⟩, targetAfter) ∧
      Memory.Renamed mapping.skipTarget scopes source targetAfter := by
  have valid : (Allocation.mk (.frame activation)
      ⟨width, alignment, reserved⟩ true [width]).valid = true := by
    simp only [Allocation.valid, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨bounded, positive⟩, Nat.le_refl _⟩, fun slot member => fit slot member⟩
  obtain ⟨allocated, made, remains⟩ := related.skipTarget formed _ valid
  refine ⟨{ allocated with
    views := ⟨target.nextIdentity, 0, width, true, true⟩ :: allocated.views }, ?_, ?_⟩
  · simp only [CIL.Safety.allocateHome, made, checkedAt, Except.mapError,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  apply remains.prependPrivateView ⟨target.nextIdentity, 0, width, true, true⟩
  intro identity bound
  change target.nextIdentity ≠ mapping.image identity
  rw [← related.targetLimit]
  exact (Nat.ne_of_lt (mapping.bounded identity bound)).symm
#print axioms Memory.Renamed.skipHome

/-- Creating the bytes of corresponding struct homes keeps memories related. -/
theorem Memory.Renamed.initStructHome {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) {home : Reference}
    (bound : home.allocation < mapping.sourceLimit) (size : Nat) (spans : List CIL.SpanField)
    (zero : Bool) :
    Memory.Renamed mapping scopes (CIL.Safety.initStructHome source home size spans zero)
      (CIL.Safety.initStructHome target (mapping.reference home) size spans zero) := by
  refine { related with cells := ?_ }
  intro identity inside offset
  have same : mapping.image identity = mapping.image home.allocation ↔
      identity = home.allocation :=
    ⟨mapping.injective _ _ inside bound, fun equal => equal ▸ rfl⟩
  simp only [CIL.Safety.initStructHome, AllocationRenaming.reference, same,
    related.cells identity inside offset]
#print axioms Memory.Renamed.initStructHome

/-- Creating the bytes of a target-only struct home outside the source image keeps memories
    related. -/
theorem Memory.Renamed.initPrivateStructHome {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (home : Reference)
    (privateHome : ∀ identity, identity < mapping.sourceLimit →
      mapping.image identity ≠ home.allocation)
    (size : Nat) (spans : List CIL.SpanField) (zero : Bool) :
    Memory.Renamed mapping scopes source
      (CIL.Safety.initStructHome target home size spans zero) := by
  refine { related with cells := ?_ }
  intro identity inside offset
  simp only [CIL.Safety.initStructHome, privateHome identity inside, false_and, ite_false]
  exact related.cells identity inside offset
#print axioms Memory.Renamed.initPrivateStructHome

/-- Reserving both activation identities extends the map without adding byte storage. -/
theorem Memory.Renamed.enterActivation {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit) :
    Memory.Renamed mapping.allocate scopes source.enterActivation target.enterActivation := by
  let descriptor : Allocation := ⟨.callerStack, ⟨0, 1, []⟩, true, [0]⟩
  obtain ⟨left, right, first, second, paired⟩ := related.allocate sourceFormed targetFormed
    staticBounds descriptor descriptor ⟨.same _, rfl, rfl, rfl⟩ (by decide)
    (by intro _ _ kind; cases kind)
  have unused := wellFormed_next_unused source sourceFormed
  have otherUnused := wellFormed_next_unused target targetFormed
  have valid : descriptor.valid = true := by decide
  simp only [CIL.Safety.allocate, valid, Bool.not_true, Bool.false_eq_true, ite_false,
    unused, otherUnused, Option.isSome_none, Except.ok.injEq,
    Prod.mk.injEq, true_and] at first second
  subst left
  subst right
  have image : mapping.allocate.image source.nextIdentity = target.nextIdentity := by
    rw [← related.sourceLimit, mapping.allocate_fresh, related.targetLimit]
  have freshTest (m : Memory) (empty : m.allocations m.nextIdentity = none) (id : Nat) :
      (id = m.nextIdentity ∧ m.allocations id = none) ↔ id = m.nextIdentity :=
    ⟨And.left, fun equal => ⟨equal, equal ▸ empty⟩⟩
  refine { paired with allocations := ?_, cells := ?_, slots := ?_, frameLabels := ?_ }
  · intro id bound
    by_cases old : id < mapping.sourceLimit
    · simpa only [Memory.enterActivation, mapping.allocate_extends.image _ old] using
        related.allocations id old
    · have fresh : id = source.nextIdentity := by
        change id < mapping.sourceLimit + 1 at bound
        rw [← related.sourceLimit]; omega
      subst id
      simp only [Memory.enterActivation, image, unused, otherUnused]
      exact .none
  · intro id bound offset
    simpa only [Memory.enterActivation, freshTest source unused, freshTest target otherUnused]
      using paired.cells id bound offset
  · intro id bound offset
    simpa only [Memory.enterActivation, freshTest source unused, freshTest target otherUnused]
      using paired.slots id bound offset
  · intro id bound sourceLabel targetLabel sourceFound targetFound
    by_cases old : id < mapping.sourceLimit
    · rw [mapping.allocate_extends.image id old] at targetFound
      exact (related.frameLabels id old _ _ sourceFound targetFound).extend mapping.allocate_extends
    · have fresh : id = source.nextIdentity := by
        change id < mapping.sourceLimit + 1 at bound
        rw [← related.sourceLimit]; omega
      subst id
      simp [Memory.frameLabel, Memory.enterActivation, unused] at sourceFound
#print axioms Memory.Renamed.enterActivation

end CIL.Safety
