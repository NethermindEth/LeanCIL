import CIL.Safety.Collections
import CIL.Safety.ObjectAllocationLemmas
import CIL.Safety.ImmutableMemory
import CIL.Safety.ObjectsKept

/-!
# What a collection update preserves

`setCollection` changes only the collection table, so every allocation, byte, authority and
binding fact carries over. Well-formedness needs only that the instance is already issued.
-/

namespace CIL.Safety

/-- A well-formed memory holds collection contents only for issued identities. -/
theorem Memory.WellFormed.collectionIssued {memory : Memory} (formed : memory.WellFormed)
    {id : AllocationId} {state : CollectionState} (held : memory.collections id = some state) :
    id < memory.nextIdentity :=
  formed.collections id state held
#print axioms Memory.WellFormed.collectionIssued

/-- Replacing the contents of an issued instance keeps memory well formed. -/
theorem setCollection_wellFormed {memory : Memory} (formed : memory.WellFormed)
    {id : AllocationId} (issued : id < memory.nextIdentity) (state : CollectionState) :
    (setCollection memory id state).WellFormed where
  allocations := formed.allocations
  slots := formed.slots
  views := formed.views
  pools := formed.pools
  collections other held present := by
    simp only [setCollection] at present
    split at present
    · subst other
      exact issued
    · exact formed.collections other held present
#print axioms setCollection_wellFormed

/-- A collection update keeps every allocation and the next identity. -/
theorem setCollection_extension (memory : Memory) (id : AllocationId) (state : CollectionState) :
    AllocationExtension memory (setCollection memory id state) :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩
#print axioms setCollection_extension

/-- A collection update keeps every immutable byte and its authority. -/
theorem setCollection_immutable (memory : Memory) (id : AllocationId) (state : CollectionState) :
    PreservesImmutable memory (setCollection memory id state) :=
  fun _ _ present _ => ⟨present, fun _ => rfl, fun _ => rfl⟩
#print axioms setCollection_immutable

/-- A collection update creates no instance. -/
theorem setCollection_objectsKept (memory : Memory) (id : AllocationId) (state : CollectionState) :
    ObjectsKept memory (setCollection memory id state) :=
  fun _ allocation _ present kind => ⟨allocation, present, kind⟩
#print axioms setCollection_objectsKept

/-- The instance an allocation creates has an issued identity. -/
theorem ObjectAllocationEffect.issued {memory result : Memory} {type : RuntimeType}
    {object : Reference} (effect : ObjectAllocationEffect memory type object result)
    (formed : result.WellFormed) : object.allocation < result.nextIdentity := by
  have valid := effect.object_valid
  cases present : result.allocations object.allocation with
  | none =>
    simp [formObject, liveAllocation, present, checkedAt, Except.mapError, Bind.bind,
      Except.bind] at valid
  | some held => exact (formed.allocations _ _ present).1
#print axioms ObjectAllocationEffect.issued

/-- A collection update keeps which objects form. -/
theorem formObject_setCollection (memory : Memory) (id : AllocationId) (state : CollectionState)
    (reference : ManagedReference) :
    formObject (setCollection memory id state) reference = formObject memory reference := by
  cases reference <;> first | rfl | simp only [formObject, liveAllocation, setCollection]
#print axioms formObject_setCollection

/-- A constructed list is a fresh object allocation whose contents start empty, and the
    instance it returns forms in the resulting memory. -/
theorem createList_effect {owner : CIL.Extraction.TypeExpr} {element : CIL.ArrayElement}
    {memory result : Memory} {object : Reference}
    (made : createList owner element memory = .ok (object, result)) :
    ∃ allocated, ObjectAllocationEffect memory ⟨owner, []⟩ object allocated ∧
      result = setCollection allocated object.allocation (.list element []) ∧
      formObject (setCollection allocated object.allocation (.list element [])) (.address object) =
        .ok (.object (.address object)) := by
  unfold createList at made
  cases allocation : allocateObject memory ⟨owner, []⟩ 0 with
  | error fault =>
    rw [allocation] at made
    cases made
  | ok pair =>
    obtain ⟨_, allocated⟩ := pair
    rw [allocation] at made
    cases made
    have effect := allocateObject_effect allocation
    exact ⟨allocated, effect, rfl,
      (formObject_setCollection _ _ _ _).trans effect.object_valid⟩
#print axioms createList_effect

/-- A list found through a receiver is held by the collection table under its identity. -/
theorem listItems_held {memory : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} {identity : AllocationId} {items : List Nat}
    (found : listItems memory element receiver = .ok (identity, items)) :
    memory.collections identity = some (.list element items) := by
  unfold listItems at found
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at found
  repeat' first
    | (cases found; done)
    | split at found
  all_goals
    cases found
    simp_all
#print axioms listItems_held

end CIL.Safety
