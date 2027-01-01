import CIL.Extraction.MetadataBytes

/-!
# Merging metadata slices

A method body carries one slice of each assembly, so a caller that needs the rows of several
dependencies in one assembly needs their union. `MetadataSlice.merge?` builds it from slices whose
heap keys follow one numbering. Two slices that give a token, a heap key or a link source different
contents have no union. `MetadataSlice.merge?_mem` shows that the union holds exactly the items of
both slices, and `MetadataSlice.merge?_keyed` that each key still names one of them.
-/

namespace CIL.Extraction

open scoped KernelDecisions

section Items

variable {α : Type} [DecidableEq α]

/-- `items`, in key order, with `item` in its place. An equal item is kept once, and a different
    item with the same key gives `none`. -/
def insertDistinct? (key : α → Nat) (item : α) : List α → Option (List α)
  | [] => some [item]
  | head :: tail =>
    if key item == key head then if item = head then some (head :: tail) else none
    else if key item < key head then some (item :: head :: tail)
    else (head :: ·) <$> insertDistinct? key item tail

/-- The union of two lists in key order, or `none` when they hold different items under one key. -/
def mergeItems? (key : α → Nat) (first second : List α) : Option (List α) :=
  second.foldlM (fun merged item => insertDistinct? key item merged) first

/-- Each item has a greater key than the items before it, so a key names one item. -/
def Keyed (key : α → Nat) (items : List α) : Prop := items.Pairwise (key · < key ·)

instance (key : α → Nat) (items : List α) : Decidable (Keyed key items) :=
  inferInstanceAs (Decidable (items.Pairwise _))

omit [DecidableEq α] in
/-- Two items of a keyed list with one key are the same item. -/
theorem Keyed.unique {key : α → Nat} {items : List α} (keyed : Keyed key items) {left right : α}
    (first : left ∈ items) (second : right ∈ items) (same : key left = key right) :
    left = right := by
  induction items with
  | nil => cases first
  | cons head tail ih =>
    obtain ⟨above, rest⟩ := List.pairwise_cons.mp keyed
    rcases List.mem_cons.mp first with rfl | before <;>
      rcases List.mem_cons.mp second with rfl | after
    · rfl
    · exact absurd same (Nat.ne_of_lt (above _ after))
    · exact absurd same.symm (Nat.ne_of_lt (above _ before))
    · exact ih rest before after

#print axioms Keyed.unique

/-- An accepted insertion adds the item and keeps every other one. -/
theorem insertDistinct?_mem {key : α → Nat} {item : α} {items result : List α}
    (inserted : insertDistinct? key item items = some result) (other : α) :
    other ∈ result ↔ other ∈ items ∨ other = item := by
  induction items generalizing result with
  | nil =>
    cases inserted
    simp
  | cons head tail ih =>
    unfold insertDistinct? at inserted
    split at inserted
    · split at inserted
      · rename_i same
        cases inserted
        constructor
        · exact .inl
        · rintro (member | rfl)
          · exact member
          · exact same ▸ List.mem_cons_self
      · cases inserted
    · split at inserted
      · cases inserted
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | member)
          · exact .inr rfl
          · exact .inl member
        · rintro (member | rfl)
          · exact .inr member
          · exact .inl rfl
      · obtain ⟨rest, tailed, rfl⟩ := Option.map_eq_some_iff.mp inserted
        simp only [List.mem_cons, ih tailed, or_assoc]

#print axioms insertDistinct?_mem

/-- An accepted insertion into a keyed list gives a keyed list. -/
theorem insertDistinct?_keyed {key : α → Nat} {item : α} {items result : List α}
    (inserted : insertDistinct? key item items = some result) (keyed : Keyed key items) :
    Keyed key result := by
  induction items generalizing result with
  | nil =>
    cases inserted
    exact List.pairwise_singleton _ _
  | cons head tail ih =>
    obtain ⟨above, rest⟩ := List.pairwise_cons.mp keyed
    unfold insertDistinct? at inserted
    split at inserted
    · split at inserted
      · cases inserted
        exact keyed
      · cases inserted
    · rename_i differs
      split at inserted
      · rename_i below
        cases inserted
        refine List.pairwise_cons.mpr ⟨fun other member => ?_, keyed⟩
        rcases List.mem_cons.mp member with rfl | member
        · exact below
        · exact Nat.lt_trans below (above _ member)
      · rename_i notBelow
        obtain ⟨added, tailed, rfl⟩ := Option.map_eq_some_iff.mp inserted
        refine List.pairwise_cons.mpr ⟨fun other member => ?_, ih tailed rest⟩
        rcases (insertDistinct?_mem tailed other).mp member with member | rfl
        · exact above _ member
        · have different : key other ≠ key head := by simpa using differs
          omega

#print axioms insertDistinct?_keyed

/-- The union holds exactly the items of both lists. -/
theorem mergeItems?_mem {key : α → Nat} {first second result : List α}
    (merged : mergeItems? key first second = some result) (item : α) :
    item ∈ result ↔ item ∈ first ∨ item ∈ second := by
  unfold mergeItems? at merged
  induction second generalizing first with
  | nil =>
    cases merged
    simp
  | cons head tail ih =>
    rw [List.foldlM_cons] at merged
    obtain ⟨next, inserted, rest⟩ := Option.bind_eq_some_iff.mp merged
    rw [ih rest, insertDistinct?_mem inserted, List.mem_cons, or_assoc]

#print axioms mergeItems?_mem

/-- The union of a keyed list with another keeps one item under each key. -/
theorem mergeItems?_keyed {key : α → Nat} {first second result : List α}
    (merged : mergeItems? key first second = some result) (keyed : Keyed key first) :
    Keyed key result := by
  unfold mergeItems? at merged
  induction second generalizing first with
  | nil =>
    cases merged
    exact keyed
  | cons head tail ih =>
    rw [List.foldlM_cons] at merged
    obtain ⟨next, inserted, rest⟩ := Option.bind_eq_some_iff.mp merged
    exact ih rest (insertDistinct?_keyed inserted keyed)

#print axioms mergeItems?_keyed

end Items

/-- The number a slice's link table files a link under: its kind, then its source token. -/
def MetadataLink.key (link : MetadataLink) : Nat := link.kind * 0x100000000 + link.source

/-- One slice with the rows, heap entries and links of two slices of one assembly, whose heap keys
    follow one numbering. Slices that disagree about a key have none. -/
def MetadataSlice.merge? (first second : MetadataSlice) : Option MetadataSlice := do
  guard (first.assembly = second.assembly ∧ first.corlib = second.corlib)
  return { first with
    rows := ← mergeItems? Prod.fst first.rows second.rows
    strings := ← mergeItems? Prod.fst first.strings second.strings
    blobs := ← mergeItems? Prod.fst first.blobs second.blobs
    userStrings := ← mergeItems? Prod.fst first.userStrings second.userStrings
    links := ← mergeItems? MetadataLink.key first.links second.links }

/-- The parts of an accepted merge. -/
private theorem MetadataSlice.merge?_parts {first second merged : MetadataSlice}
    (found : first.merge? second = some merged) :
    (first.assembly = second.assembly ∧ first.corlib = second.corlib) ∧
      (merged.assembly = first.assembly ∧ merged.corlib = first.corlib) ∧
      mergeItems? Prod.fst first.rows second.rows = some merged.rows ∧
      mergeItems? Prod.fst first.strings second.strings = some merged.strings ∧
      mergeItems? Prod.fst first.blobs second.blobs = some merged.blobs ∧
      mergeItems? Prod.fst first.userStrings second.userStrings = some merged.userStrings ∧
      mergeItems? MetadataLink.key first.links second.links = some merged.links := by
  unfold MetadataSlice.merge? at found
  by_cases same : first.assembly = second.assembly ∧ first.corlib = second.corlib
  · simp only [guard, same, and_self, ite_true, Option.bind_eq_bind, Option.pure_def,
      Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at found
    obtain ⟨rows, hasRows, strings, hasStrings, blobs, hasBlobs, users, hasUsers, links, hasLinks,
      rfl⟩ := found
    exact ⟨same, ⟨same.1.symm, same.2.symm⟩, hasRows, hasStrings, hasBlobs, hasUsers, hasLinks⟩
  · rw [guard, ite_eq_right same] at found
    cases found

/-- The merged slice's `items` are exactly those of the two slices. -/
private abbrev HoldsBoth (first second merged : MetadataSlice) {α : Type}
    (items : MetadataSlice → List α) : Prop :=
  ∀ item, item ∈ items merged ↔ item ∈ items first ∨ item ∈ items second

/-- A merged slice belongs to the assembly of both slices and holds exactly their rows, heap entries
    and links. -/
theorem MetadataSlice.merge?_mem {first second merged : MetadataSlice}
    (found : first.merge? second = some merged) :
    (merged.assembly = first.assembly ∧ merged.assembly = second.assembly) ∧
      (merged.corlib = first.corlib ∧ merged.corlib = second.corlib) ∧
      HoldsBoth first second merged rows ∧ HoldsBoth first second merged strings ∧
      HoldsBoth first second merged blobs ∧ HoldsBoth first second merged userStrings ∧
      HoldsBoth first second merged links := by
  obtain ⟨same, kept, hasRows, hasStrings, hasBlobs, hasUsers, hasLinks⟩ := merge?_parts found
  exact ⟨⟨kept.1, kept.1.trans same.1⟩, ⟨kept.2, kept.2.trans same.2⟩, mergeItems?_mem hasRows,
    mergeItems?_mem hasStrings, mergeItems?_mem hasBlobs, mergeItems?_mem hasUsers,
    mergeItems?_mem hasLinks⟩

#print axioms MetadataSlice.merge?_mem

/-- Each token, heap key and link source of a slice names one item. -/
def MetadataSlice.Keyed (slice : MetadataSlice) : Prop :=
  Extraction.Keyed Prod.fst slice.rows ∧ Extraction.Keyed Prod.fst slice.strings ∧
    Extraction.Keyed Prod.fst slice.blobs ∧ Extraction.Keyed Prod.fst slice.userStrings ∧
    Extraction.Keyed MetadataLink.key slice.links

instance (slice : MetadataSlice) : Decidable slice.Keyed :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Merging another slice into a keyed slice keeps one item under each key, so no token resolves to
    another row than it does in the slice that carries it. -/
theorem MetadataSlice.merge?_keyed {first second merged : MetadataSlice}
    (found : first.merge? second = some merged) (keyed : first.Keyed) : merged.Keyed := by
  obtain ⟨_, _, hasRows, hasStrings, hasBlobs, hasUsers, hasLinks⟩ := merge?_parts found
  exact ⟨mergeItems?_keyed hasRows keyed.1, mergeItems?_keyed hasStrings keyed.2.1,
    mergeItems?_keyed hasBlobs keyed.2.2.1, mergeItems?_keyed hasUsers keyed.2.2.2.1,
    mergeItems?_keyed hasLinks keyed.2.2.2.2⟩

#print axioms MetadataSlice.merge?_keyed

/-- Merge the slices two dependencies carry of the same assemblies, in the same order. -/
def mergeSlices? : List MetadataSlice → List MetadataSlice → Option (List MetadataSlice)
  | [], [] => some []
  | first :: rest, second :: others => do
    return (← first.merge? second) :: (← mergeSlices? rest others)
  | _, _ => none

end CIL.Extraction
