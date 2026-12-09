import CIL.Safety.SpanFields
import CIL.Safety.MemoryLemmas

/-!
# Span field laws

What a span field assignment changes: the slot table entry and length cells of the field and
read authority over it, inside a live mutable allocation that reserves the field's bytes, with a
view that outlives the field. Assignment keeps memory well formed and every other allocation's
bytes, and equivalent memories load and assign span fields alike.
-/

namespace CIL.Safety

/-- An assignable field lies in a live mutable allocation that reserves its bytes, and the view
    passes the field's lifetime check. -/
theorem spanFieldAssignable_ok {memory : Memory} {field : Reference} {view : SpanView}
    (assignable : spanFieldAssignable memory field view = .ok ()) :
    ∃ storage, memory.allocations field.allocation = some storage ∧
      storage.kind ≠ .immutableStatic ∧
      (field.offset, spanFieldSize) ∈ storage.layout.referenceSlots ∧
      spanFieldLifetime field storage memory view = .ok () := by
  unfold spanFieldAssignable at assignable
  cases found : spanFieldStorage memory field with
  | error _ => simp [found, Bind.bind, Except.bind] at assignable
  | ok storage =>
    simp only [found, Bind.bind, Except.bind, Pure.pure, Except.pure] at assignable
    have located : memory.allocations field.allocation = some storage ∧
        (field.offset, spanFieldSize) ∈ storage.layout.referenceSlots := by
      unfold spanFieldStorage at found
      cases formed : form memory field <;>
        simp only [formed, Bind.bind, Except.bind] at found
      · cases found
      cases live : liveAllocation memory field.allocation <;>
        simp only [live] at found
      · cases found
      split at found
      · cases found
        exact ⟨(liveAllocation_ok _ _ _ live).1, List.mem_of_elem_eq_true (by assumption)⟩
      · cases found
    repeat' first | contradiction | split at assignable
    exact ⟨storage, located.1, by assumption, located.2, assignable⟩
#print axioms spanFieldAssignable_ok

/-- A span field assignment checks the field and the view, then writes the field. -/
theorem storeSpanField_ok {memory result : Memory} {field : Reference} {view : SpanView}
    (stored : storeSpanField memory field view = .ok result) :
    spanFieldAssignable memory field view = .ok () ∧
      result = spanFieldWrite memory field view := by
  unfold storeSpanField at stored
  cases assignable : spanFieldAssignable memory field view with
  | error _ => simp [assignable, Bind.bind, Except.bind] at stored
  | ok unit =>
    cases unit
    simp only [assignable, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq]
      at stored
    exact ⟨rfl, stored.symm⟩
#print axioms storeSpanField_ok

@[simp] theorem spanFieldWrite_allocations (memory : Memory) (field : Reference)
    (view : SpanView) : (spanFieldWrite memory field view).allocations = memory.allocations := rfl

@[simp] theorem spanFieldWrite_nextIdentity (memory : Memory) (field : Reference)
    (view : SpanView) : (spanFieldWrite memory field view).nextIdentity = memory.nextIdentity := rfl

@[simp] theorem spanFieldWrite_staticBindings (memory : Memory) (field : Reference)
    (view : SpanView) :
    (spanFieldWrite memory field view).staticBindings = memory.staticBindings := rfl

@[simp] theorem spanFieldWrite_literals (memory : Memory) (field : Reference) (view : SpanView) :
    (spanFieldWrite memory field view).literals = memory.literals := rfl

@[simp] theorem spanFieldWrite_heapBudget (memory : Memory) (field : Reference)
    (view : SpanView) : (spanFieldWrite memory field view).heapBudget = memory.heapBudget := rfl

@[simp] theorem spanFieldWrite_stackLimit (memory : Memory) (field : Reference)
    (view : SpanView) : (spanFieldWrite memory field view).stackLimit = memory.stackLimit := rfl

@[simp] theorem spanFieldWrite_pools (memory : Memory) (field : Reference) (view : SpanView) :
    (spanFieldWrite memory field view).pools = memory.pools := rfl

/-- A span field write changes the bytes and slots of the field's allocation only. -/
theorem spanFieldWrite_other {memory : Memory} {field : Reference} {view : SpanView} {id : Nat}
    (other : id ≠ field.allocation) :
    (spanFieldWrite memory field view).cells id = memory.cells id ∧
      (spanFieldWrite memory field view).slots id = memory.slots id ∧
      ∀ writing offset, permitted (spanFieldWrite memory field view) writing ⟨id, offset⟩ =
        permitted memory writing ⟨id, offset⟩ := by
  refine ⟨?_, ?_, fun writing offset => ?_⟩
  · funext offset
    simp [spanFieldWrite, setSlot, other]
  · funext offset
    simp [spanFieldWrite, setSlot, other]
  · change permitted { setSlot memory field view.reference with
        views := writeViews (setSlot memory field view.reference) field spanFieldSize }
        writing ⟨id, offset⟩ = _
    rw [writeViews_permitted]
    simp [permitted, viewContains, setSlot, Ne.symm other]
#print axioms spanFieldWrite_other

/-- A view that passes a span field's lifetime check names an allocation already issued. -/
theorem spanFieldLifetime_issued {field : Reference} {storage : Allocation} {memory : Memory}
    {view : SpanView} (formed : memory.WellFormed)
    (checked : spanFieldLifetime field storage memory view = .ok ())
    {reference : Reference} (address : view.reference = .address reference) :
    reference.allocation < memory.nextIdentity := by
  cases live : liveAllocation memory reference.allocation with
  | ok backing => exact (formed.allocations _ _ (liveAllocation_ok _ _ _ live).1).1
  | error reason =>
    cases valid : view.validate memory <;>
      simp [spanFieldLifetime, valid, address, live, Bind.bind, Except.bind] at checked

#print axioms spanFieldLifetime_issued

/-- A view that passes a span field's lifetime check is a valid view. -/
theorem spanFieldLifetime_validate {field : Reference} {storage : Allocation} {memory : Memory}
    {view : SpanView} {done : Unit}
    (checked : spanFieldLifetime field storage memory view = .ok done) :
    view.validate memory = .ok () := by
  unfold spanFieldLifetime at checked
  cases valid : view.validate memory with
  | error _ => simp [valid, Bind.bind, Except.bind] at checked
  | ok unit => rfl
#print axioms spanFieldLifetime_validate

/-- A loaded span field holds a valid view. -/
theorem loadSpanField_validate {memory : Memory} {field : Reference} {view : SpanView}
    (loaded : loadSpanField memory field = .ok view) : view.validate memory = .ok () := by
  unfold loadSpanField at loaded
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded
  repeat' first
    | contradiction
    | (cases loaded; first | assumption | (rename_i done valid; cases done; exact valid))
    | split at loaded
#print axioms loadSpanField_validate

/-- A loaded span field view refers to what the field's slot holds. -/
theorem loadSpanField_reference {memory : Memory} {field : Reference} {view : SpanView}
    (loaded : loadSpanField memory field = .ok view) :
    view.reference = memory.slots field.allocation field.offset := by
  unfold loadSpanField at loaded
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded
  repeat' first
    | contradiction
    | (cases loaded; rfl)
    | split at loaded
#print axioms loadSpanField_reference

/-- A span field assignment keeps memory well formed. -/
theorem storeSpanField_wellFormed {memory result : Memory} {field : Reference} {view : SpanView}
    (formed : memory.WellFormed) (stored : storeSpanField memory field view = .ok result) :
    result.WellFormed := by
  obtain ⟨assignable, rfl⟩ := storeSpanField_ok stored
  obtain ⟨storage, found, -, slot, lifetime⟩ := spanFieldAssignable_ok assignable
  have saved : (setSlot memory field view.reference).WellFormed :=
    setSlot_preserves_wellFormed formed fun _ held => spanFieldLifetime_issued formed lifetime held
  refine {
    allocations := saved.allocations
    slots := saved.slots
    pools := saved.pools
    views := ?_ }
  intro grant member
  change grant ∈ writeViews (setSlot memory field view.reference) field spanFieldSize at member
  unfold writeViews at member
  split at member
  · exact saved.views grant member
  · rcases List.mem_cons.mp member with rfl | earlier
    · exact ⟨storage, found, ((formed.allocations _ _ found).2.2.2.2 _ slot).2⟩
    · exact saved.views grant earlier
#print axioms storeSpanField_wellFormed

/-- A span field assignment keeps every allocation. -/
theorem storeSpanField_extension {memory result : Memory} {field : Reference} {view : SpanView}
    (stored : storeSpanField memory field view = .ok result) :
    AllocationExtension memory result := by
  obtain ⟨-, rfl⟩ := storeSpanField_ok stored
  exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
#print axioms storeSpanField_extension

/-- Equivalent memories agree on which span fields exist, what they hold and what they accept. -/
theorem Memory.Equivalent.spanFieldStorage {m n : Memory} (same : m.Equivalent n)
    (field : Reference) :
    CIL.Safety.spanFieldStorage m field = CIL.Safety.spanFieldStorage n field := by
  simp only [CIL.Safety.spanFieldStorage, same.form, liveAllocation, same.allocations]

theorem Memory.Equivalent.spanFieldPermitted {m n : Memory} (same : m.Equivalent n)
    (writing : Bool) (field : Reference) :
    CIL.Safety.spanFieldPermitted m writing field =
      CIL.Safety.spanFieldPermitted n writing field := by
  simp only [CIL.Safety.spanFieldPermitted, same.permissions]

theorem Memory.Equivalent.spanFieldType {m n : Memory} (same : m.Equivalent n)
    (field : Reference) : CIL.Safety.spanFieldType m field = CIL.Safety.spanFieldType n field := by
  simp only [CIL.Safety.spanFieldType, same.cells]

theorem Memory.Equivalent.spanFieldLengthCells {m n : Memory} (same : m.Equivalent n)
    (field : Reference) :
    CIL.Safety.spanFieldLengthCells m field = CIL.Safety.spanFieldLengthCells n field := by
  simp only [CIL.Safety.spanFieldLengthCells, same.cells]

theorem Memory.Equivalent.spanFieldLifetime {m n : Memory} (same : m.Equivalent n)
    (field : Reference) (storage : Allocation) (view : SpanView) :
    CIL.Safety.spanFieldLifetime field storage m view =
      CIL.Safety.spanFieldLifetime field storage n view := by
  have validated : view.validate m = view.validate n := by
    simp only [SpanView.validate, liveAllocation, same.allocations]
  simp only [CIL.Safety.spanFieldLifetime, validated, liveAllocation, same.allocations]

theorem Memory.Equivalent.spanFieldAssignable {m n : Memory} (same : m.Equivalent n)
    (field : Reference) (view : SpanView) :
    CIL.Safety.spanFieldAssignable m field view = CIL.Safety.spanFieldAssignable n field view := by
  simp only [CIL.Safety.spanFieldAssignable, same.spanFieldStorage, same.spanFieldPermitted,
    same.spanFieldType, same.spanFieldLifetime]

theorem Memory.Equivalent.loadSpanField {m n : Memory} (same : m.Equivalent n)
    (field : Reference) :
    CIL.Safety.loadSpanField m field = CIL.Safety.loadSpanField n field := by
  have validated (view : SpanView) : view.validate m = view.validate n := by
    simp only [SpanView.validate, liveAllocation, same.allocations]
  simp only [CIL.Safety.loadSpanField, same.spanFieldStorage, same.spanFieldPermitted,
    same.spanFieldType, same.spanFieldLengthCells, validated, same.slots]

theorem Memory.Equivalent.spanFieldWrite {m n : Memory} (same : m.Equivalent n)
    (field : Reference) (view : SpanView) :
    (CIL.Safety.spanFieldWrite m field view).Equivalent
      (CIL.Safety.spanFieldWrite n field view) := by
  refine ⟨same.allocations, ?_, ?_, same.nextIdentity, same.staticBindings, same.stackLimit,
    same.heapBudget, ?_, same.literals, same.pools⟩
  · simp only [CIL.Safety.spanFieldWrite, setSlot, same.cells]
  · intro writing reference
    change permitted { setSlot m field view.reference with
        views := writeViews (setSlot m field view.reference) field spanFieldSize }
        writing reference =
      permitted { setSlot n field view.reference with
        views := writeViews (setSlot n field view.reference) field spanFieldSize }
        writing reference
    rw [writeViews_permitted, writeViews_permitted]
    simp only [permitted, List.any_cons, setSlot]
    rw [show (m.views.any fun view => viewContains view reference &&
        if writing then view.writable else view.readable) = permitted m writing reference
      from rfl, show (n.views.any fun view => viewContains view reference &&
        if writing then view.writable else view.readable) = permitted n writing reference
      from rfl, same.permissions]
  · simp only [CIL.Safety.spanFieldWrite, setSlot, same.slots]

theorem Memory.Equivalent.storeSpanField {m n : Memory} (same : m.Equivalent n)
    (field : Reference) (view : SpanView) :
    ResultEquivalent Memory.Equivalent (CIL.Safety.storeSpanField m field view)
      (CIL.Safety.storeSpanField n field view) := by
  unfold CIL.Safety.storeSpanField
  rw [same.spanFieldAssignable]
  cases CIL.Safety.spanFieldAssignable n field view with
  | error fault => exact .error fault
  | ok unit => exact .ok (same.spanFieldWrite field view)

theorem Memory.Equivalent.spanFieldOperand {m n : Memory} (same : m.Equivalent n)
    (value : Value) :
    CIL.Safety.spanFieldOperand m value = CIL.Safety.spanFieldOperand n value := by
  cases value <;> simp only [CIL.Safety.spanFieldOperand]
  all_goals first
    | rfl
    | (rename_i reference
       cases reference <;> simp only [same.loadSpanField, same.spanFieldStorage])

theorem Memory.Equivalent.spanFieldOperands {m n : Memory} (same : m.Equivalent n) :
    ∀ (count : Nat) (stack : List Value),
      CIL.Safety.spanFieldOperands m count stack = CIL.Safety.spanFieldOperands n count stack
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | count + 1, value :: rest => by
    simp only [CIL.Safety.spanFieldOperands, same.spanFieldOperand,
      same.spanFieldOperands count rest]

end CIL.Safety
