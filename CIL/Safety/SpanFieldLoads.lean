import CIL.Safety.SpanFieldConfinement
import CIL.Safety.LoopCallerFacts

/-!
# Span field loads and frames across other changes

A span field's load reads its allocation record, its 16 bytes and read authority over them.
It also reads its slot and the allocation of the view it holds.
So the load survives a write elsewhere (`loadSpanField_after_write`).
It survives a change below a watermark (`loadSpanField_after_below`).
It survives a confined call (`loadSpanField_after_confined`).
A field that loads is typed at the loaded view's element width and access.
An assignment changes only the field's allocation (`storeSpanField_below`).
A loop frame survives an assignment into frame storage above the caller.
The field must lie apart from every remembered home, as `LoopFrame.after_spanField` states.
A frame also survives a call confined to such storage, as `LoopFrame.after_fresh` states.
-/

namespace CIL.Safety

/-- A span field loads the same view in any memory that agrees on what the load reads.
    That is the field's allocation, its 16 bytes, read authority over them and its slot.
    The view's own allocation must also agree. -/
theorem loadSpanField_congr {before after : Memory} {field : Reference} {view : SpanView}
    (loaded : loadSpanField before field = .ok view)
    (storage : after.allocations field.allocation = before.allocations field.allocation)
    (backing : ∀ base, view.reference = .address base →
      after.allocations base.allocation = before.allocations base.allocation)
    (cells : ∀ offset, offset < spanFieldSize →
      after.cells field.allocation (field.offset + offset) =
        before.cells field.allocation (field.offset + offset))
    (readable : ∀ offset, offset < spanFieldSize →
      permitted after false { field with offset := field.offset + offset } =
        permitted before false { field with offset := field.offset + offset })
    (slot :
      after.slots field.allocation field.offset = before.slots field.allocation field.offset) :
    loadSpanField after field = .ok view := by
  have stored : spanFieldStorage after field = spanFieldStorage before field := by
    simp only [spanFieldStorage, form, liveAllocation, storage]
  have permittedSame :
      spanFieldPermitted after false field = spanFieldPermitted before false field := by
    unfold spanFieldPermitted
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun held index bound => (readable index bound).symm.trans (held index bound),
      fun held index bound => (readable index bound).trans (held index bound)⟩
  have typeCells : ((List.range spanFieldWidthBytes).map fun index =>
      after.cells field.allocation (field.offset + index)) =
      (List.range spanFieldWidthBytes).map fun index =>
        before.cells field.allocation (field.offset + index) :=
    List.map_congr_left fun index member => cells index (by
      have := List.mem_range.mp member
      simp only [spanFieldWidthBytes] at this
      simp only [spanFieldSize]
      omega)
  have accessCell := cells spanFieldAccessOffset (by decide)
  have lengthCells : spanFieldLengthCells after field = spanFieldLengthCells before field :=
    List.map_congr_left fun index member => by
      have := List.mem_range.mp member
      simp only [spanFieldLengthBytes] at this
      have kept := cells (spanFieldLengthOffset + index) (by
        simp only [spanFieldLengthOffset, spanFieldSize]
        omega)
      simpa [Nat.add_assoc] using kept
  have typeSame : spanFieldType after field = spanFieldType before field := by
    simp only [spanFieldType, typeCells, accessCell]
  have reference := loadSpanField_reference loaded
  have validCongr : ∀ (length width : Nat) (writable : Bool),
      (⟨before.slots field.allocation field.offset, length, width, writable⟩ : SpanView).validate
        after =
      (⟨before.slots field.allocation field.offset, length, width, writable⟩ : SpanView).validate
        before := by
    intro length width writable
    apply (SpanView.memory_congr _).1
    intro base address
    exact backing base (by rw [reference]; exact address)
  unfold loadSpanField at loaded ⊢
  rw [stored, permittedSame, typeSame, lengthCells, slot]
  simp only [validCongr]
  exact loaded
#print axioms loadSpanField_congr

/-- A write outside a span field's 16 bytes keeps the view a load of the field returns. -/
theorem loadSpanField_after_write {memory after : Memory} {field target : Reference}
    {bytes : List (BitVec 8)} {alignment : Nat} {view : SpanView}
    (loaded : loadSpanField memory field = .ok view)
    (written : write memory target bytes alignment = .ok after)
    (apart : Apart field spanFieldSize (target, bytes.length)) :
    loadSpanField after field = .ok view := by
  have shape := write_views_nextIdentity written
  have allocations := write_allocations _ _ _ _ _ written
  have kept : ∀ offset, offset < spanFieldSize →
      after.cells field.allocation (field.offset + offset) =
        memory.cells field.allocation (field.offset + offset) := by
    intro offset bound
    refine write_outside _ _ _ _ _ _ _ written ?_
    dsimp only [Apart] at apart
    simp only [spanFieldSize] at apart bound
    rcases apart with different | before | beyond
    · exact Or.inl different
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have grows : ∀ reference, permitted memory false reference = true →
      permitted after false reference = true := by
    intro reference held
    have viewsOnly : permitted after false reference =
        permitted { memory with views := writeViews memory target bytes.length } false
          reference := by
      simp only [permitted, shape.1]
    rw [viewsOnly, writeViews_permitted]
    simp only [permitted, List.any_cons] at held ⊢
    rw [held, Bool.or_true]
  unfold loadSpanField at loaded ⊢
  rw [spanFieldStorage_congr field allocations]
  cases storage : spanFieldStorage memory field with
  | error _ => simp [storage, Bind.bind, Except.bind] at loaded
  | ok _ =>
    simp only [storage, Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded ⊢
    by_cases readable : spanFieldPermitted memory false field = true
    · have readableAfter : spanFieldPermitted after false field = true := by
        unfold spanFieldPermitted at readable ⊢
        exact List.all_eq_true.mpr fun index member =>
          grows _ (List.all_eq_true.mp readable index member)
      have typeCells : ((List.range spanFieldWidthBytes).map fun index =>
          after.cells field.allocation (field.offset + index)) =
          (List.range spanFieldWidthBytes).map fun index =>
            memory.cells field.allocation (field.offset + index) :=
        List.map_congr_left fun index member => kept index (by
          have := List.mem_range.mp member
          simp only [spanFieldWidthBytes] at this
          simp only [spanFieldSize]
          omega)
      have accessCell := kept spanFieldAccessOffset (by decide)
      have lengthCells : spanFieldLengthCells after field = spanFieldLengthCells memory field :=
        List.map_congr_left fun index member => by
          have := List.mem_range.mp member
          simp only [spanFieldLengthBytes] at this
          have same := kept (spanFieldLengthOffset + index) (by
            simp only [spanFieldLengthOffset, spanFieldSize]
            omega)
          simpa [Nat.add_assoc] using same
      have validated : ∀ candidate : SpanView, candidate.validate after =
          candidate.validate memory := fun candidate =>
        SpanView.validate_congr candidate _ _ allocations
      simp only [readable, readableAfter, spanFieldType, typeCells, accessCell, lengthCells,
        write_slots written, validated] at loaded ⊢
      exact loaded
    · simp [readable] at loaded
#print axioms loadSpanField_after_write

/-- A span field of storage below a watermark loads the same view after a change.
    The change must keep everything below that watermark. -/
theorem loadSpanField_after_below {watermark : Nat} {before after : Memory} {field : Reference}
    {view : SpanView} (loaded : loadSpanField before field = .ok view)
    (kept : MemoryBelow watermark before after) (formed : before.WellFormed)
    (old : field.allocation < watermark) (covers : before.nextIdentity ≤ watermark) :
    loadSpanField after field = .ok view :=
  loadSpanField_congr loaded (kept.allocations _ old)
    (fun _ address => kept.allocations _ (Nat.lt_of_lt_of_le
      (SpanView.allocation_below (loadSpanField_validate loaded) formed address) covers))
    (fun _ _ => kept.cells _ old _) (fun _ _ => kept.permissions _ old _ false)
    (kept.slots _ old _)
#print axioms loadSpanField_after_below

/-- A span field of older storage apart from a call's footprint loads the same view afterwards. -/
theorem loadSpanField_after_confined {footprint : List (Reference × Nat)} {before after : Memory}
    {field : Reference} {view : SpanView} (loaded : loadSpanField before field = .ok view)
    (framed : Confined footprint before after) (formed : before.WellFormed)
    (old : field.allocation < before.nextIdentity)
    (apart : ∀ entry ∈ footprint, Apart field spanFieldSize entry) :
    loadSpanField after field = .ok view := by
  have outside : ∀ offset, offset < spanFieldSize →
      Outside footprint field.allocation (field.offset + offset) := by
    intro offset bound entry member
    rcases apart entry member with different | below | above
    · exact Or.inl different
    · exact Or.inr (Or.inl (by simp only [spanFieldSize] at bound below; omega))
    · exact Or.inr (Or.inr (by omega))
  refine loadSpanField_congr loaded (framed.allocations _ old)
    (fun base address => framed.allocations _
      (SpanView.allocation_below (loadSpanField_validate loaded) formed address))
    (fun offset bound => framed.cells _ old _ (outside offset bound))
    (fun offset bound => framed.readable _ old _ (outside offset bound)) ?_
  have slotOutside := outside 0 (by decide)
  simp only [Nat.add_zero] at slotOutside
  exact framed.slots _ old _ slotOutside
#print axioms loadSpanField_after_confined

/-- A span field that loads lies in struct storage that reserves it.
    The storage records the loaded view's element width and access as the field's type. -/
theorem spanFieldTyped_of_load {memory : Memory} {field : Reference} {view : SpanView}
    (loaded : loadSpanField memory field = .ok view) :
    (∃ storage, spanFieldStorage memory field = .ok storage) ∧
      spanFieldTyped memory field view.width view.writable = .ok () := by
  unfold loadSpanField at loaded
  cases storage : spanFieldStorage memory field with
  | error _ => simp [storage, Bind.bind, Except.bind] at loaded
  | ok found =>
    refine ⟨⟨found, rfl⟩, ?_⟩
    simp only [storage, Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded
    cases typed : spanFieldType memory field with
    | error _ =>
      simp only [typed] at loaded
      split at loaded <;> cases loaded
    | ok shape =>
      obtain ⟨width, writable⟩ := shape
      simp only [typed] at loaded
      repeat' first | contradiction | (cases loaded; done) | split at loaded
      all_goals
        cases loaded
        simp [spanFieldTyped, storage, typed, Bind.bind, Except.bind, Pure.pure, Except.pure]
#print axioms spanFieldTyped_of_load

/-- Issuing a frame identity keeps whether a view may be assigned to an existing span field. -/
theorem spanFieldAssignable_enterActivation {memory : Memory} {field : Reference}
    {view : SpanView} (present : memory.allocations field.allocation ≠ none) :
    spanFieldAssignable memory.enterActivation field view =
      spanFieldAssignable memory field view := by
  have cells : ∀ offset, memory.enterActivation.cells field.allocation offset =
      memory.cells field.allocation offset := by
    intro offset
    simp [Memory.enterActivation, present]
  simp only [spanFieldAssignable, spanFieldStorage, spanFieldPermitted, spanFieldType,
    spanFieldLifetime, cells, form_enterActivation, SpanView.validate_enterActivation]
  rfl
#print axioms spanFieldAssignable_enterActivation

/-- Offsetting a reference reads only its allocation's record.
    So memories that agree on that record offset it alike. -/
theorem add_congr {before after : Memory} {reference : Reference} {width : Nat}
    {offset : BitVec 64}
    (same : after.allocations reference.allocation = before.allocations reference.allocation) :
    add after reference width offset = add before reference width offset := by
  simp only [add, form, liveAllocation, same]
#print axioms add_congr

/-- A span field assignment changes only the field's allocation.
    So it keeps everything below a watermark at most that allocation. -/
theorem storeSpanField_below {memory after : Memory} {field : Reference} {view : SpanView}
    {watermark : Nat} (stored : storeSpanField memory field view = .ok after)
    (above : watermark ≤ field.allocation) : MemoryBelow watermark memory after := by
  obtain ⟨-, rfl⟩ := storeSpanField_ok stored
  have other : ∀ id, id < watermark → id ≠ field.allocation := fun id below => by omega
  exact ⟨fun _ _ => rfl,
    fun id below offset => congrFun (spanFieldWrite_other (other id below)).1 offset,
    fun id below offset writing => (spanFieldWrite_other (other id below)).2.2 writing offset,
    fun id below offset => congrFun (spanFieldWrite_other (other id below)).2.1 offset,
    fun _ _ => rfl⟩
#print axioms storeSpanField_below

/-- A change confined to the frame's footprint and storage newer than the caller keeps the frame.
    Such a change is a call that fills a struct home of the frame, as a constructor does.
    It must leave every remembered home's bytes alone. -/
theorem LoopFrame.after_fresh {footprint called fresh : List (Reference × Nat)}
    {caller current after : Memory} {kinds : List CIL.LocalKind} {slots : List LocalSlot}
    {known : Nat → Option CIL.Value}
    (context : LoopFrame footprint caller current kinds slots known)
    (framed : Confined called current after) (formed : after.WellFormed)
    (covered : ∀ entry ∈ called, ∃ outer ∈ fresh ++ footprint, Within entry outer)
    (young : ∀ entry ∈ fresh, caller.nextIdentity ≤ entry.1.allocation)
    (apart : ∀ index value kind home, known index = some value →
      slots[index]? = some (.bytes kind home) →
      ∀ entry ∈ called, Apart home (localWidth kind) entry) :
    LoopFrame footprint caller after kinds slots known :=
  ⟨((context.confined.widen (large := fresh ++ footprint)
      (fun _ member => List.mem_append_right _ member)).trans
      (framed.widen_within covered)).forget_fresh young,
    formed, context.homes.after_confined framed context.wellFormed,
    context.snapshots.after_confined framed context.wellFormed apart⟩
#print axioms LoopFrame.after_fresh

/-- A span field assignment in frame storage above the caller keeps the loop frame.
    The field must lie apart from every remembered home. -/
theorem LoopFrame.after_spanField {footprint : List (Reference × Nat)}
    {caller current after : Memory}
    {kinds : List CIL.LocalKind} {slots : List LocalSlot} {known : Nat → Option CIL.Value}
    {field : Reference} {view : SpanView}
    (context : LoopFrame footprint caller current kinds slots known)
    (stored : storeSpanField current field view = .ok after)
    (fresh : caller.nextIdentity ≤ field.allocation)
    (apart : ∀ index value kind home, known index = some value →
      slots[index]? = some (.bytes kind home) → home.allocation ≠ field.allocation) :
    LoopFrame footprint caller after kinds slots known := by
  have framed := storeSpanField_confined stored (List.mem_singleton_self _)
  have expanded := context.confined.widen (large := (field, spanFieldSize) :: footprint)
    (fun entry member => List.mem_cons_of_mem _ member)
  have combined := expanded.trans (framed.widen fun entry member => by
    rw [List.mem_singleton.mp member]
    exact List.mem_cons_self)
  have callerConfined : Confined footprint caller after :=
    combined.forget_fresh (fresh := [(field, spanFieldSize)]) fun entry member => by
      rw [List.mem_singleton.mp member]
      exact fresh
  exact ⟨callerConfined, storeSpanField_wellFormed context.wellFormed stored,
    context.homes.after_confined framed context.wellFormed,
    context.snapshots.after_confined framed context.wellFormed
      fun index value kind home specified slot entry member => by
        rw [List.mem_singleton.mp member]
        exact Or.inl (apart index value kind home specified slot)⟩
#print axioms LoopFrame.after_spanField

end CIL.Safety
