import CIL.Safety.FrameSetupLemmas

/-! # Caller storage during frame entry

Issuing an activation identity clears the unused cells and slots at the watermark. Reads and
writes to existing storage retain their addresses, permissions and contents.
-/

namespace CIL.Safety

/-- Issuing a frame identity preserves the formation of an existing reference. -/
@[simp] theorem form_enterActivation (memory : Memory) (reference : Reference) :
    form memory.enterActivation reference = form memory reference := rfl
#print axioms form_enterActivation

/-- Issuing a frame identity preserves the formation of a managed reference. -/
@[simp] theorem formValue_enterActivation (memory : Memory) (reference : ManagedReference) :
    formValue memory.enterActivation reference = formValue memory reference := rfl
#print axioms formValue_enterActivation

/-- Issuing a frame identity preserves object identity and liveness. Proved by `id rfl`, which
    simp puts in the proof, so the kernel checks the calls one at a time by a shared proof. -/
@[simp] theorem formObject_enterActivation (memory : Memory) (reference : ManagedReference) :
    formObject memory.enterActivation reference = formObject memory reference := id rfl
#print axioms formObject_enterActivation

/-- Issuing a frame identity leaves every access check unchanged. -/
@[simp] theorem access_enterActivation (memory : Memory) (reference : Reference)
    (width alignment : Nat) (writing : Bool) :
    access memory.enterActivation reference width alignment writing =
      access memory reference width alignment writing := rfl
#print axioms access_enterActivation

/-- A checked read observes the same bytes after frame entry. -/
@[simp] theorem read_enterActivation (memory : Memory) (reference : Reference)
    (width alignment : Nat) :
    read memory.enterActivation reference width alignment =
      read memory reference width alignment := by
  unfold read
  rw [access_enterActivation]
  cases ready : access memory reference width alignment false with
  | error => rfl
  | ok _ =>
    obtain ⟨_, present, _, _⟩ := access_within_allocation _ _ _ _ _ ready
    simp [Memory.enterActivation, present]
#print axioms read_enterActivation

/-- Frame entry preserves the bytes and initialization bits of a snapshot. -/
theorem readSnapshot_enterActivation (memory : Memory) (reference : Reference)
    (width alignment : Nat) : readSnapshot memory.enterActivation reference width alignment =
      readSnapshot memory reference width alignment := by
  unfold readSnapshot
  rw [access_enterActivation]
  cases ready : access memory reference width alignment false with
  | error => rfl
  | ok _ =>
    obtain ⟨_, present, _, _⟩ := access_within_allocation _ _ _ _ _ ready
    simp [Memory.enterActivation, present]
#print axioms readSnapshot_enterActivation

/-- A typed load from the caller's storage retains its value and fault after entry. -/
theorem loadValue_enterActivation (memory : Memory) (reference : ManagedReference)
    (width : Nat) (signed : Bool) :
    loadValue memory.enterActivation reference width signed =
      loadValue memory reference width signed := by
  cases reference <;>
    simp only [loadValue, dereference, loadSnapshot, read_enterActivation,
      readSnapshot_enterActivation]
#print axioms loadValue_enterActivation

/-- A write to existing storage commutes with issuing the activation identity. -/
theorem write_enterActivation {memory after : Memory} {reference : Reference}
    {bytes : List (BitVec 8)} {alignment : Nat} (written : write memory reference bytes alignment =
      .ok after) : write memory.enterActivation reference bytes alignment =
        .ok after.enterActivation := by
  unfold write at written ⊢
  rw [access_enterActivation]
  cases ready : access memory reference bytes.length alignment true <;>
    simp only [ready, Bind.bind, Except.bind, Pure.pure, Except.pure] at written ⊢
  · cases written
  · obtain ⟨_, present, _, _⟩ := access_within_allocation _ _ _ _ _ ready
    cases written
    congr 2
    funext id offset
    by_cases owner : id = reference.allocation
    · subst id
      simp [Memory.enterActivation, present]
    · simp [Memory.enterActivation, owner]
#print axioms write_enterActivation

/-- Frame entry preserves both the fault of a failed write and the bytes of a successful write. -/
theorem write_enterActivation_eq (memory : Memory) (reference : Reference)
    (bytes : List (BitVec 8)) (alignment : Nat) :
    write memory.enterActivation reference bytes alignment =
      (write memory reference bytes alignment).map Memory.enterActivation := by
  cases stored : write memory reference bytes alignment with
  | ok after => exact write_enterActivation stored
  | error fault =>
    unfold write at stored ⊢
    rw [access_enterActivation]
    cases ready : access memory reference bytes.length alignment true <;>
      simp only [ready, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map] at stored ⊢
    · cases stored; rfl
    · cases stored
#print axioms write_enterActivation_eq

/-- Frame entry keeps checked pointer arithmetic on existing addresses unchanged. -/
theorem add_enterActivation (memory : Memory) (reference : Reference) (width : Nat)
    (offset : BitVec 64) :
    add memory.enterActivation reference width offset = add memory reference width offset := rfl
#print axioms add_enterActivation

/-- A live object retains the address of each of its fields when a method enters. -/
theorem objectFieldAddress_enterActivation (memory : Memory) (reference : ManagedReference)
    (owner : CIL.Extraction.TypeExpr) (offset : Nat) :
    objectFieldAddress memory.enterActivation reference owner offset =
      objectFieldAddress memory reference owner offset := by cases reference <;> rfl
#print axioms objectFieldAddress_enterActivation

/-- A field read through a caller reference produces the same stack on entry. -/
theorem loadValueField_enterActivation {memory : Memory} {reference : Reference}
    {offset width : Nat} {signed : Bool} {stack result : List Value}
    (loaded : loadValueField offset width signed (.reference (.address reference) :: stack) memory =
      .ok (memory, result)) :
    loadValueField offset width signed (.reference (.address reference) :: stack)
      memory.enterActivation = .ok (memory.enterActivation, result) := by
  simp only [loadValueField, unspecifiedOperands, List.take, List.any, Value.hasUnspecified,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, add_enterActivation,
    loadValue_enterActivation] at loaded ⊢
  cases located : checkedAt (.address reference) 0
      (add memory reference 1 (BitVec.ofNat 64 offset)) <;>
    simp only [located, Bind.bind, Except.bind] at loaded ⊢
  case error => cases loaded
  case ok address =>
    cases readback : loadValue memory (.address address) width signed <;>
      simp only [readback, Pure.pure, Except.pure] at loaded ⊢ <;> cases loaded <;> rfl
#print axioms loadValueField_enterActivation

/-- Span validation depends only on the live allocation and its layout. -/
@[simp] theorem SpanView.validate_enterActivation (view : SpanView) (memory : Memory) :
    view.validate memory.enterActivation = view.validate memory := rfl
#print axioms SpanView.validate_enterActivation

/-- Array validation depends only on the live allocation and its layout, which entry keeps. -/
@[simp] theorem ArrayView.validate_enterActivation (view : ArrayView) (memory : Memory) :
    view.validate memory.enterActivation = view.validate memory := rfl
#print axioms ArrayView.validate_enterActivation

/-- Slicing a span retains the same view after an activation is issued. -/
theorem SpanView.slice_enterActivation (view : SpanView) (memory : Memory) (start length : Nat) :
    view.slice memory.enterActivation start length = view.slice memory start length := rfl
#print axioms SpanView.slice_enterActivation

/-- Frame entry preserves the addresses of all span elements. -/
theorem SpanView.element_enterActivation (view : SpanView) (memory : Memory) (index : Nat) :
    view.element memory.enterActivation index = view.element memory index := rfl
#print axioms SpanView.element_enterActivation

/-- Entry preserves array validation and the checked addresses of array elements. -/
theorem arrayElement_enterActivation (memory : Memory) (view : ArrayView) (index width : Nat) :
    arrayElement memory.enterActivation view index width =
      arrayElement memory view index width := rfl
#print axioms arrayElement_enterActivation

/-- Loading an array reference from a caller's field yields the same view and fault after entry. -/
theorem loadArraySlot_enterActivation (memory : Memory) (field : Reference)
    (element : CIL.ArrayElement) :
    loadArraySlot memory.enterActivation field element = loadArraySlot memory field element := by
  unfold loadArraySlot
  rw [access_enterActivation]
  cases ready : access memory field objectFieldSlot ordinaryAccessAlignment false with
  | error => rfl
  | ok _ =>
    obtain ⟨_, present, _, _⟩ := access_within_allocation _ _ _ _ _ ready
    simp only [checkedAt, Except.mapError, bind, Except.bind]
    have slots : memory.enterActivation.slots field.allocation field.offset =
        memory.slots field.allocation field.offset := by simp [Memory.enterActivation, present]
    rw [slots]
    cases memory.slots field.allocation field.offset with
    | null => simp [arrayOfSlot, ArrayView.validate_enterActivation]
    | address held =>
      simp only [arrayOfSlot, ArrayView.validate_enterActivation]
      rfl
#print axioms loadArraySlot_enterActivation

/-- Loading a reference from a caller's field yields the same object and fault after entry. -/
theorem loadSlot_enterActivation (memory : Memory) (field : Reference) :
    loadSlot memory.enterActivation field = loadSlot memory field := by
  unfold loadSlot
  rw [access_enterActivation]
  cases ready : access memory field objectFieldSlot ordinaryAccessAlignment false with
  | error => rfl
  | ok _ =>
    obtain ⟨_, present, _, _⟩ := access_within_allocation _ _ _ _ _ ready
    simp only [checkedAt, Except.mapError, bind, Except.bind]
    have slots : memory.enterActivation.slots field.allocation field.offset =
        memory.slots field.allocation field.offset := by simp [Memory.enterActivation, present]
    rw [slots, formObject_enterActivation]
#print axioms loadSlot_enterActivation

/-- A reference array keeps its origin, element class and length after entry. -/
theorem referenceArrayOf_enterActivation (memory : Memory) (array : ManagedReference) :
    referenceArrayOf memory.enterActivation array = referenceArrayOf memory array := by
  cases array <;> rfl
#print axioms referenceArrayOf_enterActivation

/-- Each element slot of a reference array keeps its address and bound check after entry. -/
theorem referenceArraySlot_enterActivation (memory : Memory) (array : ManagedReference)
    (index : Nat) :
    referenceArraySlot memory.enterActivation array index =
      referenceArraySlot memory array index := by
  simp only [referenceArraySlot, referenceArrayOf_enterActivation]
#print axioms referenceArraySlot_enterActivation

/-- Entering a frame preserves the runtime type of each live object. -/
theorem runtimeTypeOf_enterActivation (memory : Memory) (reference : Reference) :
    runtimeTypeOf memory.enterActivation reference = runtimeTypeOf memory reference := rfl
#print axioms runtimeTypeOf_enterActivation

end CIL.Safety
