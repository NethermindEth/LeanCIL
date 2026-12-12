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
  cases effect with
  | fresh _ allocation =>
    have lookup := allocation_lookup _ _ _ _ allocation
    exact (formed.allocations _ _ lookup).1
#print axioms ObjectAllocationEffect.issued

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
