import CIL.Safety.CollectionEffects
import CIL.Safety.ArrayAllocationRenaming
import CIL.Safety.LocalLoadRenaming

/-!
# List operations under allocation renaming

Collection contents hold no references, so an instance keeps its contents under its image.
Construction extends the allocation map by the one instance it creates; every other member
reads or replaces the contents of an instance the map already relates.
-/

namespace CIL.Safety

/-- Replacing the contents of related instances preserves the correspondence. -/
theorem Memory.Renamed.setCollection {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (id : AllocationId) (bound : id < mapping.sourceLimit) (state : CollectionState) :
    Memory.Renamed mapping scopes (CIL.Safety.setCollection source id state)
      (CIL.Safety.setCollection target (mapping.image id) state) := by
  refine ⟨related.sourceLimit, related.targetLimit, related.allocations, related.cells,
    related.permissions, related.staticBindings, related.stackLimit, related.heapBudget,
    related.slots, related.literals, related.literalsIssued, related.pools, related.poolsIssued,
    ?_, related.frameLabels⟩
  intro other otherBound
  have same : mapping.image other = mapping.image id ↔ other = id :=
    ⟨mapping.injective _ _ otherBound bound, congrArg mapping.image⟩
  simp only [collections_setCollection, same]
  split
  · rfl
  · exact related.collections other otherBound

#print axioms Memory.Renamed.setCollection

/-- A related receiver names the image of the source list, with the same contents. -/
theorem Memory.Renamed.listItems {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (element : CIL.ArrayElement) (receiver : ManagedReference)
    (bound : receiver.Below mapping.sourceLimit) :
    ResultRenamed mapping (fun left right => right = (mapping.image left.1, left.2))
      (listItems source element receiver)
      (listItems target element (mapping.managedReference receiver)) := by
  cases receiver with
  | null => exact .error _
  | address reference =>
    have issued : reference.allocation < mapping.sourceLimit := bound
    unfold CIL.Safety.listItems
    simp only [AllocationRenaming.managedReference]
    apply ResultRenamed.bind (related.formObject (.address reference) bound)
    intro _ _ _
    simp only [AllocationRenaming.reference, related.collections _ issued]
    cases held : source.collections reference.allocation with
    | none => exact .error _
    | some state =>
      cases state with
      | list kept items =>
        by_cases same : kept = element
        · subst same
          simp only [eq_self_iff_true, ite_true]
          exact .ok rfl
        · simp only [same, ite_false]
          exact .error _

#print axioms Memory.Renamed.listItems

/-- Construction allocates related instances, extending the map by the new one, and starts both
    empty. -/
theorem Memory.Renamed.createList {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (owner : CIL.Extraction.TypeExpr) (element : CIL.ArrayElement) :
    ∃ later, mapping.Extends later ∧ ResultRenamed later
      (fun (left right : Reference × Memory) =>
        right.1 = later.reference left.1 ∧ Memory.Renamed later scopes left.2 right.2)
      (createList owner element source) (createList owner element target) := by
  have sourceMade := allocateObject_ok sourceFormed ⟨owner, []⟩ (size := 0)
    (Nat.zero_le _) (by simp [nativeLimit])
  obtain ⟨targetAfter, targetMade, renamed⟩ :=
    related.allocateObject sourceFormed targetFormed staticBounds _ 0 _ _ sourceMade
  have fresh : source.nextIdentity < mapping.allocate.sourceLimit := by
    simp [AllocationRenaming.allocate, related.sourceLimit]
  refine ⟨mapping.allocate, mapping.allocate_extends, ?_⟩
  unfold CIL.Safety.createList
  rw [sourceMade, targetMade]
  exact .ok ⟨rfl, renamed.setCollection _ fresh _⟩

#print axioms Memory.Renamed.createList

/-- Every list operation relates its results under an extension of the map: construction adds
    the new instance, and every other member keeps the map. -/
theorem Memory.Renamed.listInstruction {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (operation : CIL.ListOperation) (owner : CIL.Extraction.TypeExpr)
    (element : CIL.ArrayElement) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit) :
    ∃ later, mapping.Extends later ∧ ResultRenamed later
      (fun (left right : Memory × List Value) => Memory.Renamed later scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value later))
      (listInstruction operation owner element stack source)
      (listInstruction operation owner element (stack.map (indices.value mapping)) target) := by
  cases operation with
  | create capacity =>
    obtain ⟨later, extension, made⟩ :=
      related.createList sourceFormed targetFormed staticBounds owner element
    refine ⟨later, extension, ?_⟩
    have pushed : ∀ rest : List Value, (∀ value ∈ rest, value.Below mapping.sourceLimit) →
        ResultRenamed later (fun (left right : Memory × List Value) =>
            Memory.Renamed later scopes left.1 right.1 ∧
              right.2 = left.2.map (indices.value later))
          (do
            let (object, memory) ← CIL.Safety.createList owner element source
            return (memory, Value.object (.address object) :: rest))
          (do
            let (object, memory) ← CIL.Safety.createList owner element target
            return (memory,
              Value.object (.address object) :: rest.map (indices.value mapping))) := by
      intro rest restBounds
      apply ResultRenamed.bind made
      rintro ⟨object, memory⟩ ⟨otherObject, otherMemory⟩ ⟨rfl, memories⟩
      refine .ok ⟨memories, ?_⟩
      simp only [List.map_cons, indices.values_extends extension rest restBounds]
      all_goals rfl
    cases capacity with
    | false => exact pushed stack bounds
    | true =>
      cases stack with
      | nil => exact .error _
      | cons value rest =>
        cases value <;> try exact .error _
        rename_i scalar
        cases scalar <;> try exact .error _
        have restBounds : ∀ value ∈ rest, value.Below mapping.sourceLimit :=
          fun value member => bounds value (List.mem_cons_of_mem _ member)
        simp only [CIL.Safety.listInstruction, List.map_cons, LocalIndexMap.value]
        repeat' first
          | exact .error _
          | exact pushed rest restBounds
          | split
  | count | clear =>
    refine ⟨mapping, .refl _, ?_⟩
    cases stack with
    | nil => exact .error _
    | cons first rest =>
      cases first <;> try exact .error _
      rename_i receiver
      simp only [CIL.Safety.listInstruction, List.map_cons, LocalIndexMap.value]
      have receiverBound : receiver.Below mapping.sourceLimit := bounds (.object receiver) (by simp)
      apply ResultRenamed.bindWithSuccess (related.listItems element receiver receiverBound)
      rintro ⟨identity, items⟩ ⟨otherIdentity, otherItems⟩ found same
      cases same
      have issued : identity < mapping.sourceLimit := by
        rw [related.sourceLimit]
        exact sourceFormed.collectionIssued (listItems_held found)
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      repeat' first
        | exact .error _
        | exact .ok ⟨related, rfl⟩
        | exact .ok ⟨related.setCollection _ issued _, rfl⟩
        | split
  | add =>
    refine ⟨mapping, .refl _, ?_⟩
    cases stack with
    | nil => exact .error _
    | cons first rest =>
      cases first <;> try exact .error _
      cases rest with
      | nil => exact .error _
      | cons second rest =>
        cases second <;> try exact .error _
        rename_i receiver
        simp only [CIL.Safety.listInstruction, List.map_cons, LocalIndexMap.value]
        have receiverBound : receiver.Below mapping.sourceLimit :=
          bounds (.object receiver) (by simp)
        apply ResultRenamed.bindWithSuccess (related.listItems element receiver receiverBound)
        rintro ⟨identity, items⟩ ⟨otherIdentity, otherItems⟩ found same
        cases same
        have issued : identity < mapping.sourceLimit := by
          rw [related.sourceLimit]
          exact sourceFormed.collectionIssued (listItems_held found)
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
        repeat' first
          | exact .error _
          | exact .ok ⟨related, rfl⟩
          | exact .ok ⟨related.setCollection _ issued _, rfl⟩
          | split
  | get =>
    refine ⟨mapping, .refl _, ?_⟩
    cases stack with
    | nil => exact .error _
    | cons first rest =>
      cases first <;> try exact .error _
      rename_i index
      cases index <;> try exact .error _
      cases rest with
      | nil => exact .error _
      | cons second rest =>
        cases second <;> try exact .error _
        rename_i receiver
        simp only [CIL.Safety.listInstruction, List.map_cons, LocalIndexMap.value]
        have receiverBound : receiver.Below mapping.sourceLimit :=
          bounds (.object receiver) (by simp)
        apply ResultRenamed.bindWithSuccess (related.listItems element receiver receiverBound)
        rintro ⟨identity, items⟩ ⟨otherIdentity, otherItems⟩ found same
        cases same
        have issued : identity < mapping.sourceLimit := by
          rw [related.sourceLimit]
          exact sourceFormed.collectionIssued (listItems_held found)
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
        repeat' first
          | exact .error _
          | exact .ok ⟨related, rfl⟩
          | exact .ok ⟨related.setCollection _ issued _, rfl⟩
          | split
  | set =>
    refine ⟨mapping, .refl _, ?_⟩
    cases stack with
    | nil => exact .error _
    | cons first rest =>
      cases first <;> try exact .error _
      cases rest with
      | nil => exact .error _
      | cons second rest =>
        cases second <;> try exact .error _
        rename_i index
        cases index <;> try exact .error _
        cases rest with
        | nil => exact .error _
        | cons third rest =>
          cases third <;> try exact .error _
          rename_i receiver
          simp only [CIL.Safety.listInstruction, List.map_cons, LocalIndexMap.value]
          have receiverBound : receiver.Below mapping.sourceLimit :=
            bounds (.object receiver) (by simp)
          apply ResultRenamed.bindWithSuccess (related.listItems element receiver receiverBound)
          rintro ⟨identity, items⟩ ⟨otherIdentity, otherItems⟩ found same
          cases same
          have issued : identity < mapping.sourceLimit := by
            rw [related.sourceLimit]
            exact sourceFormed.collectionIssued (listItems_held found)
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          repeat' first
            | exact .error _
            | exact .ok ⟨related, rfl⟩
            | exact .ok ⟨related.setCollection _ issued _, rfl⟩
            | split

#print axioms Memory.Renamed.listInstruction

end CIL.Safety
