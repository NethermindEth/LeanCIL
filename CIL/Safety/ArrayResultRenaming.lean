import CIL.Safety.PoolRenaming
import CIL.Safety.MemoryInstructionRenaming
import CIL.Safety.ArrayResultLemmas

/-! # Allocation renaming of calls that return a fresh array -/

namespace CIL.Safety

/-- Reading a whole view returns the same bytes and renames the reported reference. -/
theorem Memory.Renamed.checkedSpanBytes {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (view : SpanView)
    (bound : view.reference.Below mapping.sourceLimit) (width : Nat) :
    ResultRenamed mapping Eq (checkedAt view.reference width (view.bytes source))
      (checkedAt (mapping.managedReference view.reference) width
        ((mapping.spanView view).bytes target)) := by
  cases address : view.reference with
  | null =>
    simp only [SpanView.bytes, AllocationRenaming.spanView, address,
      AllocationRenaming.managedReference]
    exact .ok rfl
  | address reference =>
    simp only [address, ManagedReference.Below] at bound
    simp only [SpanView.bytes, AllocationRenaming.spanView, address,
      AllocationRenaming.managedReference]
    exact related.checkedRead reference bound _ _ _ _

#print axioms Memory.Renamed.checkedSpanBytes

/-- `Array.Empty<T>()` extends the allocation map with its fresh empty array. -/
theorem Memory.Renamed.emptyArray {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (element : CIL.ArrayElement) :
    ∃ later, mapping.Extends later ∧ ResultRenamed later
      (fun left right => right.1 = later.arrayView left.1 ∧
        Memory.Renamed later scopes left.2 right.2)
      (emptyArray source element) (emptyArray target element) := by
  unfold CIL.Safety.emptyArray
  cases allocated : CIL.Safety.allocateArray source element 0 with
  | error fault =>
    rw [allocateArray_error sourceFormed targetFormed element 0 fault allocated]
    exact ⟨mapping, .refl _, .error _⟩
  | ok result =>
    obtain ⟨view, allocatedMemory⟩ := result
    obtain ⟨otherAllocated, targetAllocated, memories⟩ := related.allocateArray sourceFormed
      targetFormed staticBounds element 0 view allocatedMemory allocated
    rw [targetAllocated]
    exact ⟨mapping.allocate, mapping.allocate_extends, .ok ⟨rfl, memories⟩⟩

#print axioms Memory.Renamed.emptyArray

/-- `ToArray` reads the same bytes on both sides and extends the allocation map by its array. -/
theorem Memory.Renamed.spanToArray {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (element : CIL.ArrayElement) (view : SpanView)
    (bound : view.reference.Below mapping.sourceLimit) :
    ∃ later, mapping.Extends later ∧ ResultRenamed later
      (fun left right => right.1 = later.arrayView left.1 ∧
        Memory.Renamed later scopes left.2 right.2)
      (spanToArray source element view) (spanToArray target element (mapping.spanView view)) := by
  unfold CIL.Safety.spanToArray
  -- Rewriting, unlike `dsimp`, also reaches the decidability instances of the two tests.
  have width : (mapping.spanView view).width = view.width := rfl
  have length : (mapping.spanView view).length = view.length := rfl
  have reference :
      (mapping.spanView view).reference = mapping.managedReference view.reference := rfl
  rw [width, length, reference]
  apply (related.checkedSpanValidate view bound).bindExtending
  intro _ _ _ _
  split
  · exact ⟨mapping, .refl _, .error _⟩
  apply (related.checkedSpanBytes view bound _).bindExtending
  intro bytes otherBytes _ same
  subst otherBytes
  cases allocated : CIL.Safety.allocateArray source element view.length with
  | error fault =>
    rw [allocateArray_error sourceFormed targetFormed element view.length fault allocated]
    exact ⟨mapping, .refl _, .error _⟩
  | ok result =>
    obtain ⟨⟨reference, length, kind⟩, allocatedMemory⟩ := result
    obtain ⟨otherAllocated, targetAllocated, memories⟩ := related.allocateArray sourceFormed
      targetFormed staticBounds element view.length ⟨reference, length, kind⟩ allocatedMemory
      allocated
    rw [targetAllocated]
    refine ⟨mapping.allocate, mapping.allocate_extends, ?_⟩
    have effect := allocateArray_effect allocated
    have arrayBound : reference.Below mapping.allocate.sourceLimit := by
      rw [memories.sourceLimit]
      exact Value.Valid.below (value := .array ⟨reference, length, kind⟩)
        (effect.wellFormed sourceFormed) effect.view_valid
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, AllocationRenaming.arrayView]
    split
    · exact .ok ⟨rfl, memories⟩
    cases reference with
    | null => exact .error _
    | address target =>
      apply (memories.checkedWrite target arrayBound bytes 1 _ _).bind
      intro result otherResult written
      exact .ok ⟨rfl, written⟩

#print axioms Memory.Renamed.spanToArray

end CIL.Safety