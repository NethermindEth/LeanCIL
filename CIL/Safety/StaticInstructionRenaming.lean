import CIL.Safety.MemoryInstructionRenaming
import CIL.Safety.StaticReferenceRenaming
import CIL.Safety.StaticMemoryLemmas

/-!
# Static instruction simulation under allocation renaming

Extraction-bound static identities stay exact. A first lookup extends the allocation map,
while cached fields preserve their existing allocation correspondence.
-/

namespace CIL.Safety

-- Stack lists are renamed by the local map of the frame that holds them.
variable {indices : LocalIndexMap}

/-- Static resolution reports model or memory faults, never a named CLR exception. -/
theorem staticReference_not_thrown (descriptor : CIL.StaticDescriptor) (memory : Memory)
    (exception : ExceptionType) :
    staticReference descriptor memory ≠ .error (.thrown exception) := by
  intro raised
  unfold staticReference at raised
  repeat' first
    | cases raised
    | split at raised
    | simp only [checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
        at raised
  all_goals rename_i found
  all_goals split at found <;> cases found
#print axioms staticReference_not_thrown

/-- Static operations preserve successful values or named throws with an extended allocation map. -/
theorem Memory.Renamed.staticInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed)
    (body : CIL.Method) (pc : Nat) (operation : CIL.MemoryOp) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (staticInstruction body pc operation stack source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later
        (fun left right => Memory.Renamed later scopes left.1 right.1 ∧
          right.2 = left.2.map (indices.value later))
        (staticInstruction body pc operation stack source)
        (staticInstruction body pc operation (stack.map (indices.value mapping)) target) := by
  unfold CIL.Safety.staticInstruction at observable ⊢
  exact ⟨mapping, .refl mapping,
    related.memoryInstructionResult _ sourceFormed _ bounds observable⟩

#print axioms Memory.Renamed.staticInstructionResult

/-- An array field load extends the allocation map only when it allocates the field's storage,
    and renames the view it pushes with it. -/
theorem Memory.Renamed.staticArrayLoadResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (descriptor : CIL.StaticDescriptor) (element : CIL.ArrayElement)
    (observable : SuccessOrThrow (staticArrayLoad descriptor element source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later
        (fun left right => Memory.Renamed later scopes left.1 right.1 ∧
          right.2 = later.value left.2)
        (staticArrayLoad descriptor element source)
        (staticArrayLoad descriptor element target) := by
  unfold CIL.Safety.staticArrayLoad at observable ⊢
  have resolvable := observable.bind_left
  have success : ∃ result, CIL.Safety.staticReference descriptor source = .ok result := by
    cases resolved : CIL.Safety.staticReference descriptor source with
    | error fault =>
      cases fault <;> simp only [resolved, SuccessOrThrow] at resolvable
      rename_i exception
      exact False.elim (staticReference_not_thrown descriptor source exception resolved)
    | ok result => exact ⟨result, rfl⟩
  obtain ⟨⟨_, reference⟩, resolved⟩ := success
  obtain ⟨later, targetAfter, extension, targetLoaded, memories⟩ :=
    related.staticReference sourceFormed targetFormed staticBounds descriptor reference resolved
  have resolution : ResultRenamed later
      (fun left right => Memory.Renamed later scopes left.1 right.1 ∧
        right.2 = later.reference left.2)
      (CIL.Safety.staticReference descriptor source)
      (CIL.Safety.staticReference descriptor target) := by
    rw [resolved, targetLoaded]
    exact .ok ⟨memories, rfl⟩
  refine ⟨later, extension, ?_⟩
  apply resolution.bindWithSuccess
  intro sourceResult targetResult sourceLoaded paired
  obtain ⟨sourceMemory, sourceReference⟩ := sourceResult
  obtain ⟨targetMemory, targetReference⟩ := targetResult
  obtain ⟨renamed, rfl⟩ := paired
  have bound : sourceReference.allocation < later.sourceLimit := by
    rw [renamed.sourceLimit]
    exact (staticReference_preserves_wellFormed _ _ _ _ sourceFormed sourceLoaded).form_below
      (staticReference_reference_valid _ _ _ _ sourceLoaded)
  dsimp only
  have valid := renamed.arrayValidate
    ⟨.address sourceReference, descriptor.bytes.length / element.width, element⟩ bound
  dsimp only [AllocationRenaming.arrayView, AllocationRenaming.managedReference] at valid
  rw [valid]
  apply ((ResultEquivalent.eq_refl _).checkedAt (.address sourceReference) 0).bind
  intro checked other same
  subst same
  exact .ok ⟨renamed, rfl⟩

#print axioms Memory.Renamed.staticArrayLoadResult

/-- A renamed live object retains its runtime class and its aliases among static slots. -/
private theorem Memory.Renamed.singletonMatches {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (descriptor : CIL.StaticDescriptor) (slot : Reference)
    (bound : slot.allocation < mapping.sourceLimit) :
    CIL.Safety.singletonMatches descriptor source slot =
      CIL.Safety.singletonMatches descriptor target (mapping.reference slot) := by
  simp only [CIL.Safety.singletonMatches, AllocationRenaming.reference,
    related.slots slot.allocation bound]
  cases held : source.slots slot.allocation slot.offset with
  | null => rfl
  | address object =>
    have issued : object.allocation < mapping.sourceLimit := by
      rw [related.sourceLimit]
      exact formed.slots _ _ _ held
    simp only [AllocationRenaming.managedReference, AllocationRenaming.reference]
    congr 1
    · have allocations := related.allocations object.allocation issued
      generalize source.allocations object.allocation = left at allocations ⊢
      generalize target.allocations (mapping.image object.allocation) = right at allocations ⊢
      cases allocations with
      | none => rfl
      | @some original mapped pair =>
        obtain ⟨kinds, layout, -, -⟩ := pair
        simp only [Option.any, layout]
        revert kinds
        generalize original.kind = originalKind
        generalize mapped.kind = mappedKind
        intro kinds
        cases kinds <;> rfl
    · rw [related.staticBindings, List.all_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Function.comp_apply]
      apply forall_congr'
      intro binding
      apply forall_congr'
      intro member
      dsimp only [AllocationRenaming.reference]
      rw [related.slots _ (staticBounds binding member)]
      cases other : source.slots binding.2.allocation binding.2.offset with
      | null => rfl
      | address reference =>
        have below : reference.allocation < mapping.sourceLimit := by
          rw [related.sourceLimit]
          exact formed.slots _ _ _ other
        have same :
            (ManagedReference.address reference == .address object) =
            (ManagedReference.address (mapping.reference reference) ==
              .address (mapping.reference object)) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq,
            ManagedReference.address.injEq, ManagedReference.address.injEq]
          exact ⟨congrArg mapping.reference, mapping.reference_injective _ _ below issued⟩
        rw [same]
        rfl

#print axioms Memory.Renamed.singletonMatches

/-- `ldsfld` extends the allocation map only when an array field's storage is allocated, and
    renames the value it pushes with the extended map. -/
theorem Memory.Renamed.staticLoadResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (body : CIL.Method) (pc : Nat) (observable : SuccessOrThrow (staticLoad body pc source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later
        (fun left right => Memory.Renamed later scopes left.1 right.1 ∧
          right.2 = later.value left.2)
        (staticLoad body pc source) (staticLoad body pc target) := by
  cases found : body.staticAt pc with
  | none =>
    refine ⟨mapping, .refl mapping, ?_⟩
    unfold CIL.Safety.staticLoad
    rw [found]
    exact .error _
  | some descriptor =>
    cases flagged : descriptor.opaqueValue
    case false =>
      cases initialized : descriptor.initializer.isSome
      case false =>
        cases array : descriptor.array with
        | none =>
          refine ⟨mapping, .refl mapping, ?_⟩
          unfold CIL.Safety.staticLoad
          simp only [found, flagged, initialized, array, Bool.false_eq_true, ite_false]
          exact .error _
        | some element =>
          rw [staticLoad_array found flagged initialized array] at observable
          rw [staticLoad_array (memory := source) found flagged initialized array,
            staticLoad_array (memory := target) found flagged initialized array]
          exact related.staticArrayLoadResult sourceFormed targetFormed staticBounds descriptor
            element observable
      refine ⟨mapping, .refl mapping, ?_⟩
      unfold CIL.Safety.staticLoad
      simp only [found, flagged, initialized, Bool.false_eq_true, ite_false, ite_true]
      repeat first
        | exact .ok ⟨related, rfl⟩
        | exact .error _
        | (split <;> try simp only [Bind.bind, Except.bind])
    refine ⟨mapping, .refl mapping, ?_⟩
    unfold CIL.Safety.staticLoad
    simp only [found, flagged, ite_true]
    cases cached : source.staticBindings.find?
        (fun binding => binding.1 == descriptor.identity)
    case none =>
      simp only [CIL.Safety.staticReference, related.staticLookup descriptor.identity, cached,
        Option.map_none, flagged, ite_true, Bind.bind, Except.bind]
      exact .error _
    rename_i binding
    obtain ⟨name, address⟩ := binding
    have bound := staticBounds (name, address) (List.mem_of_find?_eq_some cached)
    apply (related.cachedStatic descriptor name address bound cached).bindWithSuccess
    intro sourceResult targetResult sourceLoaded paired
    obtain ⟨sourceAfter, sourceReference⟩ := sourceResult
    obtain ⟨targetAfter, targetReference⟩ := targetResult
    obtain ⟨memories, rfl⟩ := paired
    obtain ⟨rfl, rfl, _⟩ := cached_static_reference_checked _ _ _ _ _ _ cached sourceLoaded
    dsimp only
    cases arrayed : descriptor.array with
    | some element =>
      apply (memories.loadArraySlot sourceFormed sourceReference bound element).bind
      intro loaded other same
      subst same
      exact .ok ⟨memories, rfl⟩
    | none =>
      simp only
      cases singleton : descriptor.field.type.objectApplication
      case true =>
        rw [← memories.singletonMatches sourceFormed staticBounds descriptor sourceReference bound]
        simp only [ite_true]
        split
        · apply (memories.loadSlot sourceFormed sourceReference bound).bind
          intro loaded other same
          subst same
          exact .ok ⟨memories, rfl⟩
        · exact .error _
      simp only [Bool.false_eq_true, ite_false]
      rw [memories.read sourceReference bound]
      apply ((ResultEquivalent.eq_refl _).checkedAt (.address sourceReference) _).bind
      intro loaded other same
      subst same
      split <;> first | exact .ok ⟨memories, rfl⟩ | exact .error _

#print axioms Memory.Renamed.staticLoadResult

/-- `ldsflda` and a field `ldtoken` extend the allocation map only when they allocate the
    field's storage, and rename the reference they push with it. -/
theorem Memory.Renamed.staticAddressResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (body : CIL.Method) (pc : Nat) (observable : SuccessOrThrow (staticAddress body pc source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later
        (fun left right => Memory.Renamed later scopes left.1 right.1 ∧
          right.2 = later.value left.2)
        (staticAddress body pc source) (staticAddress body pc target) := by
  unfold CIL.Safety.staticAddress at observable ⊢
  cases found : body.staticAt pc with
  | none => exact ⟨mapping, .refl mapping, .error _⟩
  | some descriptor =>
    simp only [found, Bind.bind, Except.bind] at observable ⊢
    cases resolved : CIL.Safety.staticReference descriptor source with
    | error fault =>
      cases fault <;> simp only [resolved, SuccessOrThrow] at observable
      rename_i exception
      exact False.elim (staticReference_not_thrown descriptor source exception resolved)
    | ok result =>
      obtain ⟨sourceAfter, reference⟩ := result
      obtain ⟨later, targetAfter, extension, targetLoaded, memories⟩ :=
        related.staticReference sourceFormed targetFormed staticBounds descriptor reference
          resolved
      refine ⟨later, extension, ?_⟩
      simp only [targetLoaded]
      exact .ok ⟨memories, by
        simp only [AllocationRenaming.value,
          AllocationRenaming.managedReference]⟩

#print axioms Memory.Renamed.staticAddressResult

end CIL.Safety
