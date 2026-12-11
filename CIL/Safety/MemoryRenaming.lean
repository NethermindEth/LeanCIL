import CIL.Safety.AllocationScopes

/-!
# Memory observations under allocation renaming

The relation matches allocated source identities with target identities while allowing
additional target allocations. Cells, permissions, geometry and lifetime checks agree
on the image; frame labels retain an explicit scope correspondence.
-/

namespace CIL.Safety

/-- The activation label of the frame allocation `identity`, or `none` for other storage. -/
def Memory.frameLabel (memory : Memory) (identity : AllocationId) : Option Nat :=
  match memory.allocations identity with
  | some allocation => match allocation.kind with
    | .frame activation => some activation
    | _ => none
  | none => none

/-- Every frame allocation carries a label already issued. -/
def Memory.FrameLabelsBounded (memory : Memory) : Prop :=
  ∀ identity label, memory.frameLabel identity = some label → label < memory.nextIdentity

/-- An allocation has a frame label exactly when it is a frame allocation with that label. -/
theorem Memory.frameLabel_eq_some {memory : Memory} {identity label : Nat} :
    memory.frameLabel identity = some label ↔
      ∃ allocation, memory.allocations identity = some allocation ∧
        allocation.kind = .frame label := by
  unfold Memory.frameLabel
  cases memory.allocations identity with
  | none => simp
  | some allocation => cases kind : allocation.kind <;> simp [kind]
#print axioms Memory.frameLabel_eq_some

/-- Memory holding no frame allocation bounds its frame labels vacuously. -/
theorem Memory.FrameLabelsBounded.of_unlabeled {memory : Memory}
    (unlabeled : ∀ identity allocation, memory.allocations identity = some allocation →
      ∀ label, allocation.kind ≠ .frame label) : memory.FrameLabelsBounded := by
  intro identity label found
  obtain ⟨allocation, present, kind⟩ := Memory.frameLabel_eq_some.mp found
  exact absurd kind (unlabeled identity allocation present label)
#print axioms Memory.FrameLabelsBounded.of_unlabeled

/-- Expiring an allocation keeps every frame label. -/
@[simp] theorem Memory.frameLabel_expire (memory : Memory) (identity other : AllocationId) :
    (expire memory identity).frameLabel other = memory.frameLabel other := by
  unfold Memory.frameLabel expire
  dsimp only
  by_cases same : other = identity
  · simp only [same, ite_true]
    cases memory.allocations identity <;> rfl
  · simp only [same, ite_false]
#print axioms Memory.frameLabel_expire

/-- Memory observations agree on the image of an allocation map. -/
structure Memory.Renamed (mapping : AllocationRenaming) (scopes : Nat → Nat → Prop)
    (source target : Memory) : Prop where
  sourceLimit : mapping.sourceLimit = source.nextIdentity
  targetLimit : mapping.targetLimit = target.nextIdentity
  allocations : ∀ identity, identity < mapping.sourceLimit →
    Option.Rel (Allocation.Related scopes) (source.allocations identity)
      (target.allocations (mapping.image identity))
  cells : ∀ identity, identity < mapping.sourceLimit → ∀ offset,
    target.cells (mapping.image identity) offset = source.cells identity offset
  permissions : ∀ reference, reference.allocation < mapping.sourceLimit → ∀ writing,
    permitted target writing (mapping.reference reference) = permitted source writing reference
  staticBindings : target.staticBindings = source.staticBindings.map
    (fun binding => (binding.1, mapping.reference binding.2))
  stackLimit : target.stackLimit = source.stackLimit
  heapBudget : target.heapBudget = source.heapBudget
  slots : ∀ identity, identity < mapping.sourceLimit → ∀ offset,
    target.slots (mapping.image identity) offset =
      mapping.managedReference (source.slots identity offset)
  literals : target.literals = source.literals.map
    (fun binding => (binding.1, mapping.reference binding.2))
  /-- Literals name caller objects, so a later allocation never changes where one maps. -/
  literalsIssued : ∀ binding ∈ source.literals, binding.2.allocation < mapping.sourceLimit
  pools : target.pools = source.pools.mapIds mapping.image
  poolsIssued : source.pools.Bounded mapping.sourceLimit
  /-- Corresponding frame allocations carry labels that split mapped identities alike, so a
      lifetime check comparing a label with an identity agrees. -/
  frameLabels : ∀ identity, identity < mapping.sourceLimit → ∀ sourceLabel targetLabel,
    source.frameLabel identity = some sourceLabel →
    target.frameLabel (mapping.image identity) = some targetLabel →
    mapping.LabelsOrdered sourceLabel targetLabel

/-- Every string literal the caller binds names an identity already issued. -/
def Memory.LiteralsBounded (memory : Memory) : Prop :=
  ∀ binding ∈ memory.literals, binding.2.allocation < memory.nextIdentity

/-- Identical caller memory is related by the initial identity map. -/
theorem Memory.Renamed.refl (memory : Memory) (scopes : Nat → Nat → Prop)
    (literals : memory.LiteralsBounded) (pools : memory.pools.Bounded memory.nextIdentity)
    (labels : memory.FrameLabelsBounded) :
    Memory.Renamed (.identity memory.nextIdentity) scopes memory memory := by
  refine ⟨rfl, rfl, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, rfl, rfl, ?_, ?_, literals,
    (PoolState.mapIds_id memory.pools).symm, pools, ?_⟩
  · intro identity _
    change Option.Rel (Allocation.Related scopes) (memory.allocations identity)
      (memory.allocations identity)
    cases memory.allocations identity with
    | none => exact .none
    | some allocation => exact .some (Allocation.Related.refl scopes allocation)
  · simp [AllocationRenaming.reference, AllocationRenaming.identity]
  · intro identity _ offset
    cases held : memory.slots identity offset <;>
      simp [held, AllocationRenaming.managedReference, AllocationRenaming.reference,
        AllocationRenaming.identity]
  · simp [AllocationRenaming.reference, AllocationRenaming.identity]
  · intro identity _ sourceLabel targetLabel sourceFound targetFound
    change memory.frameLabel identity = some targetLabel at targetFound
    rw [sourceFound] at targetFound
    cases targetFound
    exact AllocationRenaming.identity_labelsOrdered (labels identity sourceLabel sourceFound)
#print axioms Memory.Renamed.refl

/-- Renaming preserves whether an issued rental has already been returned. -/
theorem Memory.Renamed.retired {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (identity : Nat) (issued : identity < mapping.sourceLimit) :
    target.pools.retired (mapping.image identity) = source.pools.retired identity := by
  rw [related.pools]
  simp only [PoolState.retired, PoolState.mapIds, List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Function.comp_apply, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨lease, member, returned, same⟩
    have bound : lease.identity < mapping.sourceLimit := related.poolsIssued _ (by
      simp [PoolState.identities]
      exact Or.inr (Or.inr ⟨lease, member, by simp⟩))
    exact ⟨lease, member, returned, mapping.injective _ _ bound issued same⟩
  · rintro ⟨lease, member, returned, same⟩
    exact ⟨lease, member, returned, congrArg mapping.image same⟩

#print axioms Memory.Renamed.retired

/-- Reference formation preserves its result after mapping an allocated identity. -/
theorem Memory.Renamed.form {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (reference : Reference) (bound : reference.allocation < mapping.sourceLimit) :
    form target (mapping.reference reference) = (form source reference).map mapping.reference := by
  have allocations := related.allocations reference.allocation bound
  unfold CIL.Safety.form liveAllocation
  simp only [AllocationRenaming.reference]
  generalize sourceFound : source.allocations reference.allocation = sourceAllocation
    at allocations ⊢
  generalize targetFound : target.allocations (mapping.image reference.allocation) =
    targetAllocation at allocations ⊢
  cases allocations with
  | none => rfl
  | some descriptor =>
    dsimp only
    rw [← descriptor.live]
    split <;> simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map]
    simp only [← descriptor.validPosition reference.offset]
    split <;> rfl
#print axioms Memory.Renamed.form

/-- Access checks agree for corresponding references, including writable static restrictions. -/
theorem Memory.Renamed.access {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (reference : Reference) (bound : reference.allocation < mapping.sourceLimit)
    (width alignment : Nat) (writing : Bool) :
    access target (mapping.reference reference) width alignment writing =
      access source reference width alignment writing := by
  unfold CIL.Safety.access
  rw [related.form reference bound]
  cases formed : CIL.Safety.form source reference with
  | error fault => simp only [Except.map, Bind.bind, Except.bind]
  | ok value =>
    simp only [Except.map, Bind.bind, Except.bind]
    have allocations := related.allocations reference.allocation bound
    have permissions : ∀ offset,
        permitted target writing ⟨mapping.image reference.allocation, offset⟩ =
          permitted source writing ⟨reference.allocation, offset⟩ :=
      fun offset => related.permissions ⟨reference.allocation, offset⟩ bound writing
    unfold liveAllocation
    simp only [AllocationRenaming.reference]
    generalize sourceFound : source.allocations reference.allocation = sourceAllocation
      at allocations ⊢
    generalize targetFound : target.allocations (mapping.image reference.allocation) =
      targetAllocation at allocations ⊢
    cases allocations with
    | none => rfl
    | @some sourceDescriptor targetDescriptor descriptor =>
      have immutable : targetDescriptor.kind = .immutableStatic ↔
          sourceDescriptor.kind = .immutableStatic := by
        have equal : (targetDescriptor.kind == .immutableStatic) = true ↔
            (sourceDescriptor.kind == .immutableStatic) = true := by
          rw [descriptor.kind.immutable]
        simpa only [beq_iff_eq] using equal
      dsimp only
      simp only [← descriptor.live]
      cases live : sourceDescriptor.live <;>
        simp [Pure.pure, Except.pure, ← descriptor.layout, immutable, permissions]
      all_goals simp only [← descriptor.layout]
      all_goals rfl
#print axioms Memory.Renamed.access

/-- Reading corresponding storage returns exactly the same bytes. -/
theorem Memory.Renamed.read {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (reference : Reference) (bound : reference.allocation < mapping.sourceLimit)
    (width alignment : Nat) :
    read target (mapping.reference reference) width alignment =
      read source reference width alignment := by
  unfold CIL.Safety.read
  rw [related.access reference bound width alignment false]
  simp only [AllocationRenaming.reference, related.cells reference.allocation bound]
#print axioms Memory.Renamed.read
/-- Adding activation correspondences retains the observations of suspended frames. -/
theorem Memory.Renamed.extendScopes {mapping : AllocationRenaming}
    {before after : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping before source target)
    (extension : ∀ left right, before left right → after left right) :
    Memory.Renamed mapping after source target := by
  refine ⟨related.sourceLimit, related.targetLimit, ?_, related.cells, related.permissions,
    related.staticBindings, related.stackLimit, related.heapBudget, related.slots,
    related.literals, related.literalsIssued, related.pools, related.poolsIssued,
    related.frameLabels⟩
  intro identity bound
  have lift : ∀ left right, Option.Rel (Allocation.Related before) left right →
      Option.Rel (Allocation.Related after) left right := by
    intro left right allocations
    cases allocations with
    | none => exact .none
    | some descriptor => exact .some (descriptor.extend extension)
  exact lift _ _ (related.allocations identity bound)
#print axioms Memory.Renamed.extendScopes
end CIL.Safety
