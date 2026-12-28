import CIL.Safety.ArrayAllocationRenaming
import CIL.Safety.MemoryInstructionRenaming
import CIL.Safety.StringLemmas

/-!
# Created strings under allocation renaming

A created string takes the next identity on each side.
`Memory.Renamed.allocateString` relates the two strings under the map extended by it.
`Memory.Renamed.stringFillInstruction` transports `new string(char, int)`.
It relates the results, the named throws and the interned empty literal of both sides.
`CIL/Safety/BoundaryStepRenaming.lean` lifts it to the step of the `stringFill` runtime model.
-/

namespace CIL.Safety

-- Stack lists are renamed by the local map of the frame that holds them.
variable {indices : LocalIndexMap}

/-- Creating a string never throws a CLR exception: it can only run out of heap budget. -/
theorem allocateString_not_thrown (memory : Memory) (units : List Nat)
    (exception : ExceptionType) : allocateString memory units ≠ .error (.thrown exception) := by
  intro raised
  unfold allocateString at raised
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at raised
  cases allocated : allocateObject memory stringType (stringBytes units).length with
  | error fault =>
    simp only [allocated] at raised
    cases raised
    exact allocateObject_not_thrown _ _ _ exception allocated
  | ok created =>
    obtain ⟨string, fresh⟩ := created
    simp only [allocated] at raised
    cases written : CIL.Safety.write fresh string (stringBytes units) 1 <;>
      simp only [written, checkedAt, Except.mapError] at raised <;> cases raised

#print axioms allocateString_not_thrown

/-- Limiting authority over one allocation and over its image keeps two memories related. -/
theorem Memory.Renamed.limitAuthority {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (identity start length : Nat)
    (bound : identity < mapping.sourceLimit) :
    Memory.Renamed mapping scopes (limitAuthority source identity start length)
      (limitAuthority target (mapping.image identity) start length) := by
  refine ⟨related.sourceLimit, related.targetLimit, related.allocations, related.cells, ?_,
    related.staticBindings, related.stackLimit, related.heapBudget, related.slots,
    related.literals, related.literalsIssued, related.pools, related.poolsIssued,
    related.collections, related.frameLabels⟩
  intro reference issued writing
  have same : (mapping.reference reference).allocation = mapping.image identity ↔
      reference.allocation = identity :=
    ⟨mapping.injective _ _ issued bound, congrArg mapping.image⟩
  rw [limitAuthority_permitted, limitAuthority_permitted, related.permissions reference issued]
  simp only [same]
  rfl

#print axioms Memory.Renamed.limitAuthority

/-- Related memories create related strings.
    The target's string is the source's under the map extended by the fresh identity. -/
theorem Memory.Renamed.allocateString {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (units : List Nat) (string : Reference) (sourceAfter : Memory)
    (success : allocateString source units = .ok (string, sourceAfter)) :
    ∃ targetAfter,
      allocateString target units = .ok (mapping.allocate.reference string, targetAfter) ∧
      Memory.Renamed mapping.allocate scopes sourceAfter targetAfter := by
  unfold CIL.Safety.allocateString at success ⊢
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success ⊢
  cases allocated : CIL.Safety.allocateObject source stringType (stringBytes units).length with
  | error fault => simp only [allocated] at success; cases success
  | ok created =>
    obtain ⟨object, fresh⟩ := created
    obtain ⟨targetFresh, targetAllocated, freshRelated⟩ := related.allocateObject sourceFormed
      targetFormed staticBounds _ _ object fresh allocated
    have effect := allocateObject_effect allocated
    have bound : object.allocation < mapping.allocate.sourceLimit := by
      rw [freshRelated.sourceLimit]
      exact formObject_issued effect.object_valid (effect.wellFormed sourceFormed)
    have writes := freshRelated.write object bound (stringBytes units) 1
    simp only [allocated, targetAllocated] at success ⊢
    cases written : CIL.Safety.write fresh object (stringBytes units) 1 with
    | error rule => simp only [written, checkedAt, Except.mapError] at success; cases success
    | ok final =>
      rw [written] at writes
      obtain ⟨targetFinal, targetWritten, finalRelated⟩ := writes.success
      simp only [written, targetWritten, checkedAt, Except.mapError, Except.ok.injEq,
        Prod.mk.injEq] at success ⊢
      obtain ⟨rfl, rfl⟩ := success
      exact ⟨_, ⟨rfl, rfl⟩, finalRelated.limitAuthority object.allocation _ _ bound⟩

#print axioms Memory.Renamed.allocateString

/-- `new string(char, int)` on related memories throws alike or loads the related empty literal.
    Otherwise it creates related strings under the map extended by the new string. -/
theorem Memory.Renamed.stringFillInstruction {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (stringFillInstruction stack source)) :
    ∃ later, mapping.Extends later ∧ ResultRenamed later
      (fun left right => Memory.Renamed later scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value later))
      (stringFillInstruction stack source)
      (stringFillInstruction (stack.map (indices.value mapping)) target) := by
  cases stack with
  | nil => exact ⟨mapping, .refl _, .error _⟩
  | cons value rest =>
    cases value <;> try exact ⟨mapping, .refl _, .error _⟩
    rename_i scalar
    cases scalar <;> try exact ⟨mapping, .refl _, .error _⟩
    rename_i count
    cases rest with
    | nil => exact ⟨mapping, .refl _, .error _⟩
    | cons value rest =>
      cases value <;> try exact ⟨mapping, .refl _, .error _⟩
      rename_i scalar
      cases scalar <;> try exact ⟨mapping, .refl _, .error _⟩
      rename_i character
      have restBounds : ∀ value ∈ rest, value.Below mapping.sourceLimit := fun value member =>
        bounds value (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
      simp only [List.map_cons, LocalIndexMap.value, CIL.Safety.stringFillInstruction]
        at observable ⊢
      by_cases negative : count.toInt < 0
      · simp only [negative, ite_true]
        exact ⟨mapping, .refl _, .error _⟩
      simp only [negative, ite_false] at observable ⊢
      by_cases empty : count = 0
      · simp only [empty, ite_true] at observable ⊢
        exact ⟨mapping, .refl _,
          related.stringLiteralInstructionResult sourceFormed "" rest observable⟩
      simp only [empty, ite_false] at observable ⊢
      by_cases large : count.toNat > maxStringLength
      · simp only [large, ite_true]
        exact ⟨mapping, .refl _, .error _⟩
      simp only [large, ite_false] at observable ⊢
      cases allocated : CIL.Safety.allocateString source
          (List.replicate count.toNat (character.setWidth 16).toNat) with
      | error fault =>
        rw [allocated] at observable
        cases fault <;> simp only [SuccessOrThrow, Bind.bind, Except.bind] at observable
        rename_i exception
        exact False.elim (allocateString_not_thrown _ _ exception allocated)
      | ok created =>
        obtain ⟨string, sourceAfter⟩ := created
        obtain ⟨targetAfter, targetAllocated, memories⟩ := related.allocateString sourceFormed
          targetFormed staticBounds _ string sourceAfter allocated
        refine ⟨mapping.allocate, mapping.allocate_extends, ?_⟩
        simp only [targetAllocated, Bind.bind, Except.bind, Pure.pure, Except.pure]
        rw [← indices.values_extends mapping.allocate_extends rest restBounds]
        exact .ok ⟨memories, rfl⟩

#print axioms Memory.Renamed.stringFillInstruction

end CIL.Safety
