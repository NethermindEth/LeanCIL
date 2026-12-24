import CIL.Safety.NumericLocals
import CIL.Safety.FrameProgress
import CIL.Safety.SpanFieldLoads

/-!
# Struct homes with span fields

Frame entry gives a local of a byref-like struct with span fields a home of its own.
The home is frame storage that reserves each span field's 16 bytes.
It records each field's element width and access in model cells of those bytes.
`StructHome` states what such a home holds, and `make_struct_entry_local` gives it at entry.
`bind_entry` records it as the home's `structN` evidence.
From it a proof offsets to a field, shows the field typed and a view assignable to it.
It also accesses the bytes outside every span field.
-/

namespace CIL.Safety

/-- The allocation frame entry gives a struct local of `size` bytes holding `spans`.
    It is storage of the frame `activation` that reserves each span field's bytes. -/
def structAllocation (activation : Nat) (size : Fin (2^64)) (spans : List CIL.SpanField) :
    Allocation :=
  ⟨.frame activation, ⟨size, localAlignment (.structWithSpans size spans),
    spans.map CIL.SpanField.slot⟩, true, [size]⟩

/-- The cell at byte `offset` of a zeroed struct home holding `spans`.
    A span field's model cell records its element width or access, and every other byte is zero. -/
def structCell (spans : List CIL.SpanField) (offset : Nat) : Cell :=
  match (spans.flatMap CIL.SpanField.descriptor).lookup offset with
  | some bits => ⟨bits, true⟩
  | none => ⟨0, true⟩

/-- A struct home of `size` bytes holding `spans`, as entry of the frame `activation` leaves it.
    The home starts its allocation, and each span field's model cells record its type.
    Every byte is readable and writable.
    When `zero` holds, as for a local initialized to its default, every other byte is zero. -/
structure StructHome (memory : Memory) (activation : Nat) (size : Fin (2^64))
    (spans : List CIL.SpanField) (zero : Bool) (home : Reference) : Prop where
  offset : home.offset = 0
  allocation : memory.allocations home.allocation = some (structAllocation activation size spans)
  typed : ∀ offset < size.val,
    ((spans.flatMap CIL.SpanField.descriptor).lookup offset).isSome →
      memory.cells home.allocation offset = structCell spans offset
  zeroed : zero = true → ∀ offset < size.val,
    memory.cells home.allocation offset = structCell spans offset
  writable : ∀ offset < size.val, permitted memory true ⟨home.allocation, offset⟩ = true
  readable : ∀ offset < size.val, permitted memory false ⟨home.allocation, offset⟩ = true

/-- A struct local's home in the entered memory, as `StructHome` describes it.
    It is allocated at or above the caller's next identity and below the entered memory's. -/
structure StructEntryHome (caller entered : Memory) (activation : Nat) (size : Fin (2^64))
    (spans : List CIL.SpanField) (zero : Bool) (home : Reference) : Prop
    extends StructHome entered activation size spans zero home where
  fresh : caller.nextIdentity ≤ home.allocation
  bounded : home.allocation < entered.nextIdentity

variable {memory : Memory} {activation : Nat} {size : Fin (2^64)} {spans : List CIL.SpanField}
  {zero : Bool} {home : Reference}

/-- A home that frame entry allocates starts a new allocation of its frame.
    Every byte of it is readable and writable. -/
theorem allocateHome_home {alignment : Nat} {reserved : List (Nat × Nat)} {result : Memory}
    {width : Nat}
    (allocated : allocateHome memory activation width alignment reserved = .ok (home, result)) :
    home.offset = 0 ∧
      result.allocations home.allocation =
        some ⟨.frame activation, ⟨width, alignment, reserved⟩, true, [width]⟩ ∧
      ∀ offset < width, ∀ writing, permitted result writing ⟨home.allocation, offset⟩ = true := by
  unfold allocateHome at allocated
  cases found : allocate memory ⟨.frame activation, ⟨width, alignment, reserved⟩, true, [width]⟩
    with
  | error _ => simp [found, checkedAt, Except.mapError, Bind.bind, Except.bind] at allocated
  | ok pair =>
    obtain ⟨identity, allocatedMemory⟩ := pair
    simp only [found, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at allocated
    obtain ⟨rfl, rfl⟩ := allocated
    refine ⟨rfl, allocation_lookup memory _ identity allocatedMemory found,
      fun offset small writing => ?_⟩
    apply permitted_by_view (view := ⟨identity, 0, width, true, true⟩) List.mem_cons_self rfl
      (Nat.zero_le _) (by simpa using small)
    cases writing <;> rfl
#print axioms allocateHome_home

/-- Creating a struct local during frame entry gives its home and extends entry memory.
    The home is zeroed when its initializer is the default value. -/
theorem make_struct_entry_local {caller : Memory} (entered : EntryMemory caller memory)
    (activation : Nat) (size : Fin (2^64)) (spans : List CIL.SpanField) (initial : CIL.Value)
    (zero : Bool)
    (initializer : zero = false ∧ initial = .unmodeled ∨
      zero = true ∧ initial = .aggregate (List.replicate size.val 0))
    (placed : ∀ span ∈ spans, span.offset + spanFieldSize ≤ size.val)
    (issued : activation ≤ memory.nextIdentity := by cil_activation_issued) :
    ∃ home result,
      makeLocal activation (.structWithSpans size spans) initial memory =
        .ok (.structWithSpans size spans home, [home.allocation], result) ∧
      StructEntryHome caller result activation size spans zero home ∧
      EntryMemory memory result := by
  obtain ⟨home, reserved, allocated⟩ := allocateHome_reserved_succeeds
    (alignment := localAlignment (.structWithSpans size spans))
    (reserved := spans.map CIL.SpanField.slot) memory activation size entered.wellFormed
    (localWidth_bounded (.structWithSpans size spans)) (localAlignment_pos _)
    (spanSlots_fit placed)
  have made : makeLocal activation (.structWithSpans size spans) initial memory =
      .ok (.structWithSpans size spans home, [home.allocation],
        initStructHome reserved home size spans zero) := by
    rcases initializer with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [makeLocal, allocated, ite_true, Bind.bind, Except.bind, Pure.pure,
        Except.pure] <;> rfl
  have fresh := (makeLocal_fresh _ _ _ _ _ _ _ made).2 home.allocation (by simp)
  obtain ⟨offset, allocation, permittedAll⟩ := allocateHome_home allocated
  refine ⟨home, _, made, ⟨⟨offset, allocation, fun index small described => ?_,
    fun zeroed index small => ?_, fun index small => permittedAll index small true,
    fun index small => permittedAll index small false⟩,
    Nat.le_trans entered.grown fresh.1, fresh.2⟩,
    EntryMemory.of_makeLocal entered.wellFormed made issued⟩
  · obtain ⟨bits, found⟩ := Option.isSome_iff_exists.mp described
    simp [initStructHome, structCell, offset, small, found]
  · subst zeroed
    cases found : (spans.flatMap CIL.SpanField.descriptor).lookup index <;>
      simp [initStructHome, structCell, offset, small, found]
#print axioms make_struct_entry_local

/-- A local that frame entry allocates lies at or above the next identity of the memory before it.
    So it lies apart from every home allocated earlier. -/
theorem makeLocal_above {result : Memory} {kind : CIL.LocalKind} {initial : CIL.Value}
    {slot : LocalSlot}
    (made : makeLocal activation kind initial memory = .ok (slot, [home.allocation], result)) :
    memory.nextIdentity ≤ home.allocation :=
  ((makeLocal_fresh _ _ _ _ _ _ _ made).2 home.allocation (by simp)).1
#print axioms makeLocal_above

/-- A change that keeps everything below a watermark above the home keeps it. -/
theorem StructHome.after_below {watermark : Nat} {after : Memory}
    (holds : StructHome memory activation size spans zero home)
    (kept : MemoryBelow watermark memory after) (old : home.allocation < watermark) :
    StructHome after activation size spans zero home :=
  ⟨holds.offset, (kept.allocations _ old).trans holds.allocation,
    fun offset small described =>
      (kept.cells _ old offset).trans (holds.typed offset small described),
    fun zeroed offset small => (kept.cells _ old offset).trans (holds.zeroed zeroed offset small),
    fun offset small => (kept.permissions _ old offset true).trans (holds.writable offset small),
    fun offset small => (kept.permissions _ old offset false).trans (holds.readable offset small)⟩
#print axioms StructHome.after_below

/-- A change confined away from every byte of the home keeps it. -/
theorem StructHome.after_confined {footprint : List (Reference × Nat)} {after : Memory}
    (holds : StructHome memory activation size spans zero home)
    (framed : Confined footprint memory after) (old : home.allocation < memory.nextIdentity)
    (outside : ∀ offset < size.val, Outside footprint home.allocation offset) :
    StructHome after activation size spans zero home :=
  ⟨holds.offset, (framed.allocations _ old).trans holds.allocation,
    fun offset small described => (framed.cells _ old offset (outside offset small)).trans
      (holds.typed offset small described),
    fun zeroed offset small => (framed.cells _ old offset (outside offset small)).trans
      (holds.zeroed zeroed offset small),
    fun offset small => (framed.writable _ old offset).trans (holds.writable offset small),
    fun offset small => (framed.readable _ old offset (outside offset small)).trans
      (holds.readable offset small)⟩
#print axioms StructHome.after_confined

/-- Later frame-entry allocations keep an earlier struct home. -/
theorem StructEntryHome.after {caller last : Memory}
    (holds : StructEntryHome caller memory activation size spans zero home)
    (later : EntryMemory memory last) :
    StructEntryHome caller last activation size spans zero home :=
  { toStructHome := holds.toStructHome.after_below later.kept holds.bounded,
    fresh := holds.fresh, bounded := Nat.lt_of_lt_of_le holds.bounded later.grown }
#print axioms StructEntryHome.after

/-- Every offset inside the home, its end included, is a valid position of its allocation. -/
theorem structAllocation_position {offset : Nat} (inside : offset ≤ size.val) :
    validPosition (structAllocation activation size spans) offset = true := by
  have large : size.val < nativeLimit := size.isLt
  rcases Nat.lt_or_eq_of_le inside with below | edge
  · have bounded : offset < nativeLimit := Nat.lt_trans below large
    simp [validPosition, structAllocation, below, bounded]
  · subst edge
    simp [validPosition, structAllocation, large]
#print axioms structAllocation_position

/-- A struct home's allocation is live. -/
theorem StructHome.live (holds : StructHome memory activation size spans zero home) :
    liveAllocation memory home.allocation = .ok (structAllocation activation size spans) := by
  simp [liveAllocation, holds.allocation, structAllocation, Pure.pure, Except.pure]
#print axioms StructHome.live

/-- Each byte address inside a struct home, its end included, forms. -/
theorem StructHome.form_at {offset : Nat}
    (holds : StructHome memory activation size spans zero home) (inside : offset ≤ size.val) :
    form memory (home.element 1 offset) = .ok (home.element 1 offset) := by
  have position := structAllocation_position (activation := activation) (spans := spans) inside
  simp only [CIL.Safety.form, Reference.element_allocation, holds.live, Reference.element_offset,
    holds.offset, Nat.zero_add, Nat.one_mul, position, Bind.bind, Except.bind, Pure.pure,
    Except.pure, ite_true]
#print axioms StructHome.form_at

/-- A struct home forms. -/
theorem StructHome.form (holds : StructHome memory activation size spans zero home) :
    form memory home = .ok home := by
  simpa using holds.form_at (offset := 0) (Nat.zero_le _)
#print axioms StructHome.form

/-- Offsetting a struct home by a byte offset inside it reaches that byte. -/
theorem StructHome.add {offset : Nat} (holds : StructHome memory activation size spans zero home)
    (inside : offset ≤ size.val) :
    add memory home 1 (BitVec.ofNat 64 offset) = .ok (home.element 1 offset) := by
  have bound : home.offset + 1 * offset < 2^64 := by
    have large := size.isLt
    rw [holds.offset]
    omega
  have formed := holds.form_at inside
  simp only [Reference.element] at formed
  simp only [CIL.Safety.add, holds.form, Bind.bind, Except.bind, BitVec.ofNat_mul_ofNat,
    BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  exact formed
#print axioms StructHome.add

/-- A span field of the home lies in its allocation, which reserves the field's bytes. -/
theorem StructHome.storage {field : CIL.SpanField}
    (holds : StructHome memory activation size spans zero home) (member : field ∈ spans)
    (placed : field.offset + spanFieldSize ≤ size.val) :
    spanFieldStorage memory (home.element 1 field.offset) =
      .ok (structAllocation activation size spans) := by
  have formed := holds.form_at (offset := field.offset) (by
    simp only [spanFieldSize] at placed
    omega)
  have reserved : (structAllocation activation size spans).layout.referenceSlots.contains
      ((home.element 1 field.offset).offset, spanFieldSize) = true := by
    simp only [structAllocation, Reference.element_offset, holds.offset, Nat.zero_add,
      Nat.one_mul]
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨field, member, rfl⟩)
  simp only [spanFieldStorage, formed, Reference.element_allocation, holds.live, reserved,
    Bind.bind, Except.bind, Pure.pure, Except.pure, ite_true]
#print axioms StructHome.storage

/-- The model cells of a span field give the field's element width and access.
    The home must record the field's descriptor there. -/
theorem StructHome.type {field : CIL.SpanField}
    (holds : StructHome memory activation size spans zero home)
    (placed : field.offset + spanFieldSize ≤ size.val)
    (widthCells : ∀ index < spanFieldWidthBytes,
      (spans.flatMap CIL.SpanField.descriptor).lookup (field.offset + index) =
        (numberBytes field.width spanFieldWidthBytes)[index]?)
    (accessCell : (spans.flatMap CIL.SpanField.descriptor).lookup
      (field.offset + spanFieldAccessOffset) = some (if field.writable then 1 else 0))
    (narrow : field.width < 2^64) :
    spanFieldType memory (home.element 1 field.offset) = .ok (field.width, field.writable) := by
  have fieldOffset : (home.element 1 field.offset).offset = field.offset := by
    simp [holds.offset]
  have cells : ((List.range spanFieldWidthBytes).map fun index =>
      memory.cells (home.element 1 field.offset).allocation
        ((home.element 1 field.offset).offset + index)) =
      (numberBytes field.width spanFieldWidthBytes).map fun bits => (⟨bits, true⟩ : Cell) := by
    apply List.ext_getElem
    · simp [numberBytes_length]
    · intro index inRange _
      simp only [List.length_map, List.length_range] at inRange
      have present : index < (numberBytes field.width spanFieldWidthBytes).length := by
        simpa [numberBytes_length] using inRange
      have found := widthCells index inRange
      rw [List.getElem?_eq_getElem present] at found
      simp only [List.getElem_map, List.getElem_range, fieldOffset, Reference.element_allocation]
      have inside : field.offset + index < size.val := by
        simp only [spanFieldWidthBytes, spanFieldSize] at inRange placed
        omega
      rw [holds.typed _ inside (by simp [found])]
      simp [structCell, found]
  have access : memory.cells (home.element 1 field.offset).allocation
      ((home.element 1 field.offset).offset + spanFieldAccessOffset) =
      ⟨if field.writable then 1 else 0, true⟩ := by
    rw [fieldOffset, Reference.element_allocation,
      holds.typed _ (by simp only [spanFieldAccessOffset, spanFieldSize] at placed ⊢; omega)
        (by simp [accessCell])]
    simp [structCell, accessCell]
  have decoded : byteNumber (((numberBytes field.width spanFieldWidthBytes).map
      fun bits => (⟨bits, true⟩ : Cell)).map (·.bits)) = field.width := by
    rw [List.map_map]
    simp only [Function.comp_def, List.map_id']
    rw [byteNumber_numberBytes, Nat.mod_eq_of_lt (by simpa [spanFieldWidthBytes] using narrow)]
  simp only [spanFieldType, cells, access, decoded]
  cases field.writable <;> simp [List.all_map, Function.comp_def, Pure.pure, Except.pure]
#print axioms StructHome.type

/-- A span field whose descriptor the home records is typed at its declaration.
    So `ldflda` of it succeeds. -/
theorem StructHome.typed_field {field : CIL.SpanField}
    (holds : StructHome memory activation size spans zero home) (member : field ∈ spans)
    (placed : field.offset + spanFieldSize ≤ size.val)
    (widthCells : ∀ index < spanFieldWidthBytes,
      (spans.flatMap CIL.SpanField.descriptor).lookup (field.offset + index) =
        (numberBytes field.width spanFieldWidthBytes)[index]?)
    (accessCell : (spans.flatMap CIL.SpanField.descriptor).lookup
      (field.offset + spanFieldAccessOffset) = some (if field.writable then 1 else 0))
    (narrow : field.width < 2^64) :
    spanFieldTyped memory (home.element 1 field.offset) field.width field.writable = .ok () := by
  simp [spanFieldTyped, holds.storage member placed,
    holds.type placed widthCells accessCell narrow, Bind.bind, Except.bind, Pure.pure,
    Except.pure]
#print axioms StructHome.typed_field

/-- A span field whose descriptor the home records accepts a view of its type that outlives it.
    So `stfld` of it succeeds. -/
theorem StructHome.assignable {field : CIL.SpanField} {view : SpanView}
    (holds : StructHome memory activation size spans zero home) (member : field ∈ spans)
    (placed : field.offset + spanFieldSize ≤ size.val)
    (widthCells : ∀ index < spanFieldWidthBytes,
      (spans.flatMap CIL.SpanField.descriptor).lookup (field.offset + index) =
        (numberBytes field.width spanFieldWidthBytes)[index]?)
    (accessCell : (spans.flatMap CIL.SpanField.descriptor).lookup
      (field.offset + spanFieldAccessOffset) = some (if field.writable then 1 else 0))
    (narrow : field.width < 2^64) (width : view.width = field.width)
    (access : view.writable = field.writable)
    (lifetime : spanFieldLifetime (structAllocation activation size spans) memory view = .ok ()) :
    spanFieldAssignable memory (home.element 1 field.offset) view = .ok () := by
  have permittedField : spanFieldPermitted memory true (home.element 1 field.offset) = true := by
    simp only [spanFieldPermitted, List.all_eq_true, List.mem_range]
    intro index inside
    have small : field.offset + index < size.val := by
      simp only [spanFieldSize] at inside placed
      omega
    simpa [Reference.element, holds.offset] using holds.writable _ small
  have kind : (structAllocation activation size spans).kind = .frame activation := rfl
  simp [spanFieldAssignable, holds.storage member placed, kind, permittedField,
    holds.type placed widthCells accessCell narrow, width, access, lifetime, Bind.bind,
    Except.bind]
#print axioms StructHome.assignable

/-- Bytes of the home outside every span field are accessible with byte alignment.
    They are readable and writable. -/
theorem StructHome.access {offset width : Nat} {writing : Bool}
    (holds : StructHome memory activation size spans zero home)
    (inside : offset + width ≤ size.val)
    (apart : ∀ span ∈ spans, offset + width ≤ span.offset ∨ span.offset + spanFieldSize ≤ offset) :
    access memory (home.element 1 offset) width 1 writing = .ok () := by
  apply AccessRequirements.access (allocation := structAllocation activation size spans)
  refine ⟨by simpa using holds.allocation, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [holds.offset] using structAllocation_position (activation := activation)
      (spans := spans) (offset := offset) (by omega)
  · intro slot member
    have listed : slot ∈ spans.map CIL.SpanField.slot := member
    obtain ⟨span, declared, rfl⟩ := List.mem_map.mp listed
    have separate := apart span declared
    simp only [CIL.SpanField.slot, Reference.element_offset, holds.offset, Nat.zero_add,
      Nat.one_mul]
    omega
  · simp [structAllocation, holds.offset, inside]
  · exact ⟨Nat.one_pos, by simp [structAllocation, localAlignment], Nat.mod_one _⟩
  · intro _
    simp [structAllocation]
  · intro index small
    have byte : offset + index < size.val := by omega
    cases writing
    · simpa [Reference.element, holds.offset, Nat.add_assoc] using holds.readable _ byte
    · simpa [Reference.element, holds.offset, Nat.add_assoc] using holds.writable _ byte
#print axioms StructHome.access

end CIL.Safety
