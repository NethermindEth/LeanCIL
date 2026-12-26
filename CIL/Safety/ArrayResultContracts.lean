import CIL.Safety.ArrayResultLemmas
import CIL.Safety.MemorySteps

/-!
# Caller-facing facts about fresh array results

A successful `Array.Empty` or `ToArray` exposes the shape and fresh identity of its array.
The copy of a nonempty span reads back as the bytes the span held.
-/

namespace CIL.Safety

/-- A successful allocation returns the requested shape at the allocator's fresh identity. -/
private theorem allocatedArray_view {memory result : Memory} {element : CIL.ArrayElement}
    {length : Nat} {view : ArrayView}
    (success : allocateArray memory element length = .ok (view, result)) :
    view = ⟨.address ⟨memory.nextIdentity, 0⟩, length, element⟩ := by
  unfold allocateArray at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first
    | solve |
        have fresh := (allocation_identity_fresh _ _ _ _ (checkedAt_ok (by assumption))).1
        rw [fresh]
    | cases success
    | split at success

#print axioms allocatedArray_view

/-- `Array.Empty<T>()` returns an array of no elements at the allocator's fresh identity. -/
theorem emptyArray_view {memory result : Memory} {element : CIL.ArrayElement} {view : ArrayView}
    (success : emptyArray memory element = .ok (view, result)) :
    view = ⟨.address ⟨memory.nextIdentity, 0⟩, 0, element⟩ :=
  allocatedArray_view success

#print axioms emptyArray_view

/-- `ToArray` returns an array of the span's length and its own element at the fresh identity. -/
theorem spanToArray_view {memory result : Memory} {element : CIL.ArrayElement} {span : SpanView}
    {array : ArrayView} (success : spanToArray memory element span = .ok (array, result)) :
    array = ⟨.address ⟨memory.nextIdentity, 0⟩, span.length, element⟩ := by
  unfold spanToArray at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first
    | solve | exact allocatedArray_view (by assumption)
    | cases success
    | split at success

#print axioms spanToArray_view

/-- The array `ToArray` returns for a nonempty span reads back as the bytes the span held. -/
theorem spanToArray_bytes {memory result : Memory} {element : CIL.ArrayElement} {span : SpanView}
    {array : ArrayView} {bytes : List (BitVec 8)} (loaded : span.bytes memory = .ok bytes)
    (nonempty : span.length ≠ 0)
    (success : spanToArray memory element span = .ok (array, result)) :
    (array.span false).bytes result = .ok bytes := by
  have valid : span.validate memory = .ok () := by
    unfold spanToArray at success
    cases validated : span.validate memory with
    | error fault =>
      simp [validated, checkedAt, Except.mapError, Bind.bind, Except.bind] at success
    | ok _ => rfl
  have sized := SpanView.bytes_length valid loaded
  unfold spanToArray at success
  rw [loaded, show checkedAt span.reference (span.length * span.width)
    (Except.ok bytes : Checked (List (BitVec 8))) = .ok bytes from rfl] at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first | cases success | split at success
  · exact absurd (by simpa using ‹(span.length == 0) = true›) nonempty
  · have width : span.width = element.width := by
      simpa using ‹¬(span.width != element.width) = true›
    have written : write _ _ bytes 1 = .ok result := checkedAt_ok (by assumption)
    have shape := allocatedArray_view (by assumption)
    simp only [shape, ManagedReference.address.injEq] at *
    subst_vars
    simp only [ArrayView.span, SpanView.bytes]
    exact write_readback_of_len written (by rw [sized, width])
#print axioms spanToArray_bytes

end CIL.Safety
