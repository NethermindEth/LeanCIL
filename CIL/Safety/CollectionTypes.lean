import CIL.ArrayTypes

/-!
# Collection contents

The contents a runtime collection model keeps outside its instance's field bytes. An instance of
a modelled collection is an object allocation with no field bytes; the memory's collection table
holds what it contains, keyed by the instance's allocation identity.
-/

namespace CIL.Safety

/-- A persistent index for allocation identities and list positions. Zero names the node.
    Keys `2 * n + 1` and `2 * n + 2` use key `n` in the odd and even children respectively. -/
inductive CollectionIndex (α : Type) where
  | empty
  | node (value : Option α) (odd even : CollectionIndex α)
  deriving DecidableEq, Repr

namespace CollectionIndex

variable {α : Type}

/-- The value at a key. Each descent halves the remaining index, even in a sparse tree. -/
def find? : CollectionIndex α → Nat → Option α
  | .empty, _ => none
  | .node value _ _, 0 => value
  | .node _ odd even, key + 1 =>
    if key % 2 = 0 then odd.find? (key / 2) else even.find? (key / 2)

/-- The root and both subtrees, all empty at a missing node. -/
private def parts : CollectionIndex α → Option α × CollectionIndex α × CollectionIndex α
  | .empty => (none, .empty, .empty)
  | .node value odd even => (value, odd, even)

/-- The lookup equation at zero also accounts for absent roots. -/
private theorem find_zero (tree : CollectionIndex α) : tree.find? 0 = tree.parts.1 := by
  cases tree <;> rfl
#print axioms find_zero

/-- A nonzero lookup reads just one of the two disjoint subtrees. -/
private theorem find_succ (tree : CollectionIndex α) (key : Nat) :
    tree.find? (key + 1) = if key % 2 = 0 then tree.parts.2.1.find? (key / 2)
      else tree.parts.2.2.find? (key / 2) := by
  cases tree with
  | empty => simp [parts, find?]
  | node => rfl
#print axioms find_succ

/-- An update rebuilds just the path to the key. The index plus one bounds its depth. -/
private def write (value : α) : Nat → Nat → CollectionIndex α → CollectionIndex α
  | 0, _, tree => tree
  | _ + 1, 0, tree => .node (some value) tree.parts.2.1 tree.parts.2.2
  | fuel + 1, key + 1, tree =>
    let branches := tree.parts.2
    if key % 2 = 0 then .node tree.parts.1 (write value fuel (key / 2) branches.1) branches.2
    else .node tree.parts.1 branches.1 (write value fuel (key / 2) branches.2)

/-- This bound reaches the selected node and no other entry changes. -/
private theorem find_write (value : α) (fuel key index : Nat) (tree : CollectionIndex α)
    (bound : key < fuel) :
    (write value fuel key tree).find? index =
      if index = key then some value else tree.find? index := by
  induction fuel generalizing key index tree with
  | zero => exact False.elim (Nat.not_lt_zero key bound)
  | succ fuel ih =>
    cases key with
    | zero => cases index <;> simp [write, find_zero, find_succ, parts]
    | succ key =>
      have smaller : key / 2 < fuel :=
        Nat.lt_of_le_of_lt (Nat.div_le_self key 2) (Nat.lt_of_succ_lt_succ bound)
      have next := fun index tree => ih (key / 2) index tree smaller
      cases index with
      | zero =>
        rcases Nat.mod_two_eq_zero_or_one key with parity | parity <;>
          simp only [write, parity, find_zero, parts, Nat.zero_ne_add_one, Nat.one_ne_zero,
            eq_self, ite_true, ite_false]
      | succ index =>
        have same : index = key ↔ index % 2 = key % 2 ∧ index / 2 = key / 2 := by
          constructor
          · rintro rfl
            exact ⟨rfl, rfl⟩
          · rintro ⟨parity, half⟩
            calc
              index = index % 2 + 2 * (index / 2) := (Nat.mod_add_div index 2).symm
              _ = key % 2 + 2 * (key / 2) := by rw [parity, half]
              _ = key := Nat.mod_add_div key 2
        rcases Nat.mod_two_eq_zero_or_one key with first | first <;>
          rcases Nat.mod_two_eq_zero_or_one index with second | second <;>
            simp [write, first, second, find_succ, parts, next, same]
#print axioms find_write

/-- Store the value under its key, replacing any prior contents. -/
def insert (tree : CollectionIndex α) (key : Nat) (value : α) : CollectionIndex α :=
  write value (key + 1) key tree

/-- Insertion implements pointwise function update for every key. -/
theorem find_insert (tree : CollectionIndex α) (key : Nat) (value : α) (index : Nat) :
    (tree.insert key value).find? index =
      if index = key then some value else tree.find? index :=
  find_write value (key + 1) key index tree (Nat.lt_succ_self key)
/--
info: 'CIL.Safety.CollectionIndex.find_insert' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in #print axioms find_insert

end CollectionIndex

/-- Caller-supplied list contents have no holes or hidden suffix. -/
structure ListContents where
  length : Nat
  entries : CollectionIndex Nat
  dense : ∀ index, (entries.find? index).isSome = true ↔ index < length
  deriving DecidableEq, Repr

/-- The contents after construction or clearing. -/
def ListContents.empty : ListContents := ⟨0, .empty, by simp [CollectionIndex.find?]⟩

/-- Appending changes just the entry at the old length and extends the valid index range. -/
def ListContents.push (items : ListContents) (number : Nat) : ListContents :=
  ⟨items.length + 1, items.entries.insert items.length number, by
    intro index
    rw [CollectionIndex.find_insert]
    split
    next same =>
      subst index
      exact ⟨fun _ => Nat.lt_succ_self _, fun _ => rfl⟩
    next different => rw [items.dense, Nat.lt_add_one_iff_lt_or_eq, or_iff_left different]⟩

/-- Replacing an in-range element preserves the set of valid positions. -/
def ListContents.set (items : ListContents) (index number : Nat) : ListContents :=
  if bound : index < items.length then
    ⟨items.length, items.entries.insert index number, by
      intro position
      rw [CollectionIndex.find_insert]
      split
      next same =>
        subst position
        exact ⟨fun _ => bound, fun _ => rfl⟩
      next => exact items.dense position⟩
  else items

/-- The new element is at the old count, and every other lookup is unchanged. -/
theorem ListContents.get_push (items : ListContents) (number index : Nat) :
    (items.push number).entries.find? index =
      if index = items.length then some number else items.entries.find? index :=
  CollectionIndex.find_insert items.entries items.length number index
#print axioms ListContents.get_push

/-- A successful indexed replacement changes only that element. -/
theorem ListContents.get_set (items : ListContents) (index number position : Nat)
    (valid : index < items.length) :
    (items.set index number).entries.find? position =
      if position = index then some number else items.entries.find? position := by
  simp only [ListContents.set, dite_eq_left valid, CollectionIndex.find_insert]
#print axioms ListContents.get_set

/-- The ordered elements a contract observes, with no default value for a missing entry. -/
def ListContents.toList (items : ListContents) : List Nat :=
  List.ofFn fun index : Fin items.length =>
    (items.entries.find? index.val).get ((items.dense index.val).mpr index.isLt)

/-- The indexed count agrees with the number of elements in order. -/
theorem ListContents.length_toList (items : ListContents) :
    items.toList.length = items.length := by
  simp only [ListContents.toList, List.length_ofFn]
#print axioms ListContents.length_toList

/-- Indexing agrees with list lookup both inside and outside the valid range. -/
theorem ListContents.getElem?_toList (items : ListContents) (index : Nat) :
    items.toList[index]? = items.entries.find? index := by
  rw [ListContents.toList, List.getElem?_ofFn]
  split
  next inside => exact Option.some_get ((items.dense index).mpr inside)
  next outside =>
    exact (Option.not_isSome_iff_eq_none.mp (mt (items.dense index).mp outside)).symm
#print axioms ListContents.getElem?_toList

/-- Appending to the index appends one number to the sequence. -/
theorem ListContents.toList_push (items : ListContents) (number : Nat) :
    (items.push number).toList = items.toList ++ [number] := by
  apply List.ext_getElem?
  intro index
  rw [ListContents.getElem?_toList, ListContents.get_push,
    ← ListContents.getElem?_toList, ← ListContents.length_toList]
  by_cases inside : index < items.toList.length
  · rw [List.getElem?_append_left inside, ite_eq_right (Nat.ne_of_lt inside)]
  · have reached := Nat.le_of_not_lt inside
    have last : index - items.toList.length = 0 ↔ index = items.toList.length := by
      rw [Nat.sub_eq_zero_iff_le, Nat.le_antisymm_iff, and_iff_left reached]
    rw [List.getElem?_append_right reached, List.getElem?_singleton,
      List.getElem?_eq_none reached]
    simp only [last]
#print axioms ListContents.toList_push

/-- A valid replacement updates the same position as `List.set`. -/
theorem ListContents.toList_set (items : ListContents) (index number : Nat)
    (valid : index < items.length) :
    (items.set index number).toList = items.toList.set index number := by
  apply List.ext_getElem?
  intro position
  rw [ListContents.getElem?_toList, ListContents.get_set items index number position valid,
    List.getElem?_set, ListContents.length_toList, ListContents.getElem?_toList,
    ite_eq_left valid]
  by_cases same : index = position
  · subst position; rfl
  · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]
#print axioms ListContents.toList_set

/-- The contents of one modelled collection instance. Elements are reference-free, so renaming
    allocations never changes them. -/
inductive CollectionState where
  /-- A `List<T>` of `element`s, in order, each the little-endian number its storage holds. -/
  | list (element : CIL.ArrayElement) (items : ListContents)
  deriving DecidableEq, Repr

end CIL.Safety
