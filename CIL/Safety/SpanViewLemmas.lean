import CIL.Safety.SpanViews
import CIL.Safety.AllocationExtension

/-! # Checked span fills and preservation of extents under allocation extension -/

namespace CIL.Safety

/-- A nonempty fill performs one checked write of exactly the repeated element encoding. -/
theorem SpanView.fill_written (view : SpanView) (before after : Memory)
    (base : Reference) (element : List (BitVec 8))
    (address : view.reference = .address base) (nonempty : view.length ≠ 0)
    (filled : view.fill before element = .ok after) :
    Safety.write before base (List.replicate view.length element).flatten 1 = .ok after := by
  unfold SpanView.fill SpanView.fillWith at filled
  simp only [address, nonempty, beq_iff_eq, ite_false] at filled
  repeat' first
    | exact filled
    | cases filled
    | split at filled
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at filled
#print axioms SpanView.fill_written

/-- Span formation depends on allocation metadata, not cells or permissions. -/
theorem SpanView.validate_congr (view : SpanView) (before after : Memory)
    (same : before.allocations = after.allocations) :
    view.validate before = view.validate after := by
  simp only [SpanView.validate, liveAllocation, same]

/-- A valid span remains valid when existing allocation descriptors are unchanged. -/
theorem SpanView.validate_preserved (view : SpanView) {before after : Memory}
    (formed : view.validate before = .ok ()) (wellFormed : before.WellFormed)
    (extension : AllocationExtension before after) : view.validate after = .ok () := by
  cases reference : view.reference with
  | null => simpa only [SpanView.validate, reference] using formed
  | address address =>
    cases present : before.allocations address.allocation with
    | none =>
      simp only [SpanView.validate, reference, liveAllocation, present] at formed
      repeat' first
        | contradiction
        | split at formed
        | simp_all [Bind.bind, Except.bind, Pure.pure, Except.pure]
    | some allocation =>
      have same := extension.lookup address.allocation (wellFormed.allocations _ _ present).1
      simpa only [SpanView.validate, reference, liveAllocation, same] using formed

#print axioms SpanView.validate_congr
#print axioms SpanView.validate_preserved

/-- Successful slicing retains a complete checked extent. -/
theorem SpanView.slice_valid (view result : SpanView) (memory : Memory) (start length : Nat)
    (sliced : view.slice memory start length = .ok result) : result.validate memory = .ok () := by
  unfold SpanView.slice at sliced
  repeat' first
    | assumption
    | cases sliced
    | split at sliced
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at sliced

/-- Slicing an addressed view retains its allocation and advances by whole elements. -/
theorem SpanView.slice_reference (view result : SpanView) (memory : Memory)
    (start length : Nat) (base : Reference) (address : view.reference = .address base)
    (sliced : view.slice memory start length = .ok result) :
    result.reference = .address { base with offset := base.offset + start * view.width } := by
  unfold SpanView.slice at sliced
  simp only [address] at sliced
  repeat' first
    | cases sliced
    | split at sliced
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at sliced
  rfl
#print axioms SpanView.slice_reference

/-- A successful element lookup yields a reference that forms in the same memory. -/
theorem SpanView.element_formed (view : SpanView) (memory : Memory) (index : Nat)
    (reference : Reference) (found : view.element memory index = .ok reference) :
    form memory reference = .ok reference := by
  unfold SpanView.element at found
  repeat' first
    | solve |
        have same := form_preserves_provenance _ _ _ found
        subst reference
        exact found
    | cases found
    | split at found
    | simp only [Bind.bind, Except.bind] at found

#print axioms SpanView.slice_valid
#print axioms SpanView.element_formed

/-- Any checked byte access in a well-formed memory validates a `SpanView` covering the same
    extent, because `access` checks live allocation, bounds and absence of reference slots, and
    `Memory.WellFormed` bounds the allocation size below `nativeLimit`. -/
theorem SpanView.validate_of_access {memory : Memory} {reference : Reference}
    {length width alignment : Nat} {writing writable : Bool}
    (formed : memory.WellFormed)
    (ready : access memory reference (length * width) alignment writing = .ok ())
    (widthOk : 0 < width ∧ width < 2 ^ 64) (lengthOk : length < 2 ^ 31) :
    SpanView.validate ⟨.address reference, length, width, writable⟩ memory = .ok () := by
  unfold access form liveAllocation at ready
  cases present : memory.allocations reference.allocation with
  | none =>
    simp [present, Bind.bind, Except.bind] at ready
  | some allocation =>
    cases live : allocation.live with
    | false =>
      simp [present, live, Bind.bind, Except.bind] at ready
    | true =>
      have sizeBound : allocation.layout.size < nativeLimit :=
        (formed.allocations _ _ present).2.1
      simp only [present, live, ite_true, Bind.bind, Except.bind, Pure.pure, Except.pure] at ready
      cases pos : validPosition allocation reference.offset with
      | false =>
        simp [pos] at ready
      | true =>
        simp only [pos, ite_true] at ready
        simp only [validPosition, Bool.and_eq_true, decide_eq_true_eq] at pos
        split at ready
        · cases ready
        · rename_i noSlots
          have noSlotsFalse : (allocation.layout.referenceSlots.any fun slot =>
              decide (reference.offset < slot.1 + slot.2 ∧
                slot.1 < reference.offset + length * width)) = false :=
            Bool.eq_false_iff.mpr noSlots
          split at ready
          · rename_i extent
            have finishBound : reference.offset + length * width < nativeLimit :=
              Nat.lt_of_le_of_lt extent sizeBound
            simp only [SpanView.validate, liveAllocation, present, live, widthOk, lengthOk,
              pos.1, finishBound, extent, noSlotsFalse, and_self, decide_true, Bool.and_self,
              Bool.false_eq_true, ite_true, ite_false,
              Bind.bind, Except.bind, Pure.pure, Except.pure]
          · cases ready

/-- Any successful byte read in a well-formed memory validates a `SpanView` covering the same
    extent. -/
theorem SpanView.validate_of_read {memory : Memory} {reference : Reference}
    {length width alignment : Nat} {writable : Bool} {bytes : List (BitVec 8)}
    (formed : memory.WellFormed)
    (loaded : Safety.read memory reference (length * width) alignment = .ok bytes)
    (widthOk : 0 < width ∧ width < 2 ^ 64) (lengthOk : length < 2 ^ 31) :
    SpanView.validate ⟨.address reference, length, width, writable⟩ memory = .ok () := by
  have ready : access memory reference (length * width) alignment false = .ok () := by
    unfold Safety.read at loaded
    cases ha : access memory reference (length * width) alignment false with
    | error _ => simp [ha, Bind.bind, Except.bind] at loaded
    | ok _ => rfl
  exact SpanView.validate_of_access formed ready widthOk lengthOk

/-- A valid nonempty addressed span view's base reference forms in the same memory. -/
theorem SpanView.validate_reference_valid {memory : Memory} {reference : Reference}
    {length width : Nat} {writable : Bool}
    (valid : SpanView.validate ⟨.address reference, length, width, writable⟩ memory = .ok ())
    (nonempty : 0 < length) : form memory reference = .ok reference := by
  unfold SpanView.validate liveAllocation at valid
  cases present : memory.allocations reference.allocation with
  | none =>
    simp only [present, Bind.bind, Except.bind] at valid
    repeat' first | contradiction | split at valid | simp at valid
  | some allocation =>
    cases live : allocation.live with
    | false =>
      simp only [present, live, Bind.bind, Except.bind] at valid
      repeat' first | contradiction | split at valid | simp at valid
    | true =>
      simp only [present, live, ite_true, Bind.bind, Except.bind, Pure.pure, Except.pure] at valid
      split at valid
      · rename_i widthOk
        split at valid
        · split at valid
          · rename_i bounds
            simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
            have mulPos : 0 < length * width := Nat.mul_pos nonempty widthOk.1
            have offLtSize : reference.offset < allocation.layout.size :=
              Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right mulPos) bounds.2
            have offLtLimit : reference.offset < nativeLimit := bounds.1.1
            simp only [form, liveAllocation, present, live, validPosition, offLtLimit, offLtSize,
              decide_true, Bool.true_or, Bool.and_self, ite_true, Bind.bind, Except.bind,
              Pure.pure, Except.pure]
          · cases valid
        · cases valid
      · cases valid

#print axioms SpanView.validate_of_access
#print axioms SpanView.validate_of_read
#print axioms SpanView.validate_reference_valid

end CIL.Safety
