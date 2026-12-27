import CIL.Safety.MethodContract
import CIL.Safety.SpanFieldLemmas
import CIL.Safety.ViewReuse

/-!
# Span field assignments are confined

Assigning a span field writes its reference slot and length cells and grants read access.
The collection table stays unchanged, even for the allocation that holds the field.
`storeSpanField_confined` lets a method contract list just those 16 bytes in its footprint.
-/

namespace CIL.Safety

/-- Writing a view changes only the field's reference slot, length cells and read authority. -/
theorem spanFieldWrite_confined {footprint : List (Reference × Nat)} {memory : Memory}
    {field : Reference} (view : SpanView) (member : (field, spanFieldSize) ∈ footprint) :
    Confined footprint memory (spanFieldWrite memory field view) := by
  have authority : ∀ writing reference,
      permitted (spanFieldWrite memory field view) writing reference =
        permitted { memory with
          views := ⟨field.allocation, field.offset, spanFieldSize, true, false⟩ :: memory.views }
          writing reference := by
    intro writing reference
    change permitted { setSlot memory field view.reference with
      views := writeViews (setSlot memory field view.reference) field spanFieldSize } writing
        reference = _
    rw [writeViews_permitted]
    rfl
  refine ⟨Nat.le_refl _, fun _ _ => rfl, ?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩
  · intro id _ offset outside
    have out := outside _ member
    simp only [spanFieldSize] at out
    by_cases hit : id = field.allocation ∧ field.offset + spanFieldLengthOffset ≤ offset ∧
        offset < field.offset + spanFieldLengthOffset + spanFieldLengthBytes
    · simp only [spanFieldLengthOffset, spanFieldLengthBytes] at hit
      omega
    · simp only [spanFieldWrite, setSlot]
      rw [ite_eq_right_iff.mpr (fun inside => absurd inside hit)]
  · intro id _ offset
    rw [authority]
    simp [permitted]
  · intro id _ offset outside
    rw [authority]
    have out := outside _ member
    simp only [spanFieldSize] at out
    rcases out with different | below | above
    · simp [permitted, viewContains, Ne.symm different]
    · simp [permitted, viewContains, show ¬ field.offset ≤ offset by omega]
    · simp [permitted, viewContains, spanFieldSize, show ¬ offset < field.offset + 16 by omega]
  · intro id _ offset outside
    have out := outside _ member
    simp only [spanFieldSize] at out
    simp only [spanFieldWrite, setSlot]
    rcases out with different | below | above
    · simp [different]
    · simp [show offset ≠ field.offset by omega]
    · simp [show offset ≠ field.offset by omega]
#print axioms spanFieldWrite_confined

/-- A span field assignment is confined to any footprint that lists the field. -/
theorem storeSpanField_confined {footprint : List (Reference × Nat)} {memory result : Memory}
    {field : Reference} {view : SpanView} (stored : storeSpanField memory field view = .ok result)
    (member : (field, spanFieldSize) ∈ footprint) :
    Confined footprint memory result := by
  rw [(storeSpanField_ok stored).2]
  exact spanFieldWrite_confined view member
#print axioms storeSpanField_confined

end CIL.Safety
