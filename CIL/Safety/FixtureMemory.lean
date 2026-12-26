import CIL.Safety.Calling
import CIL.Safety.StaticLinking

/-!
# Fixture witness memories

Constructs concrete caller memories for safety fixtures and refutation witnesses
(`MethodContract.Refuted`). Three layers share one `FixtureCallable` bundle:

- `memoryOfAllocations` and `validCall_of_check` wrap arbitrary `Allocation` and `View` lists with
  decidable `Memory.WellFormed` and `ValidCall` checks.
- `FixtureBuffer` and `bufferMemory` configure per-buffer size, alignment, view offset and length,
  read/write authority, storage kind and optional initialization (`none` leaves cells
  uninitialized) with O(1)-per-view checks that remain decidable even when byte contents are
  symbolic.
- `fixtureMemory` specializes `bufferMemory` to uniform-width, alignment-1, initialized read/write
  caller-stack buffers.
-/

namespace CIL.Safety

/-- Caller memory built from explicit `Allocation` and `View` lists and a byte-cell table.
    Static bindings, object slots, literals and pools are empty. -/
def memoryOfAllocations (allocations : List Allocation) (views : List View)
    (cells : AllocationId → Nat → Cell) : Memory where
  allocations := fun id => allocations[id]?
  cells := cells
  views := views
  nextIdentity := allocations.length

/-- Decidable check that `view` names an allocation in `allocations` and lies within its size. -/
def viewValid (allocations : List Allocation) (view : View) : Bool :=
  match allocations[view.allocation]? with
  | some allocation => decide (view.start + view.length ≤ allocation.layout.size)
  | none => false

/-- Decidable check that a frame allocation's activation label lies below `limit`; other storage
    carries no label. -/
def Allocation.labelBelow (allocation : Allocation) (limit : Nat) : Bool :=
  match allocation.kind with
  | .frame label => decide (label < limit)
  | _ => true

/-- Decidable check that every allocation is well formed, every view lies inside its
    allocation, and every frame label is issued. -/
def allocationsViewsValid (allocations : List Allocation) (views : List View) : Bool :=
  allocations.all Allocation.valid && views.all (viewValid allocations) &&
    allocations.all (·.labelBelow allocations.length)

/-- `memoryOfAllocations` is well formed whenever its allocations and views pass
    `allocationsViewsValid`. Independent of `cells`. -/
theorem memoryOfAllocations_wellFormed (allocations : List Allocation) (views : List View)
    (cells : AllocationId → Nat → Cell)
    (valid : allocationsViewsValid allocations views = true := by decide +kernel) :
    (memoryOfAllocations allocations views cells).WellFormed where
  allocations id allocation present := by
    simp only [allocationsViewsValid, Bool.and_eq_true, List.all_eq_true] at valid
    simp only [memoryOfAllocations] at present
    have ⟨inBounds, _⟩ := List.getElem?_eq_some_iff.mp present
    have member : allocation ∈ allocations := List.mem_of_getElem? present
    exact ⟨inBounds, (allocation_valid_iff allocation).mp (valid.1.1 allocation member)⟩
  slots _ _ _ held := nomatch held
  views view member := by
    simp only [allocationsViewsValid, Bool.and_eq_true, List.all_eq_true] at valid
    have checked := valid.1.2 view member
    simp only [viewValid] at checked
    cases atId : allocations[view.allocation]? with
    | none => simp [atId] at checked
    | some allocation =>
      simp only [atId, decide_eq_true_eq] at checked
      exact ⟨allocation, by simp [memoryOfAllocations, atId], checked⟩
  pools _ member := nomatch member
  collections _ _ held := nomatch held
  frameLabels identity label found := by
    simp only [allocationsViewsValid, Bool.and_eq_true, List.all_eq_true] at valid
    obtain ⟨allocation, present, kind⟩ := Memory.frameLabel_eq_some.mp found
    have checked := valid.2 allocation (List.mem_of_getElem? present)
    simp only [Allocation.labelBelow, kind, decide_eq_true_eq] at checked
    exact checked

/-- Decidable check that every input view is readable and every output view is writable at
    alignment `1` in `memory`. -/
def validCallCheck (memory : Memory) (inputs outputs : List ArgumentView) : Bool :=
  inputs.all (fun input => (read memory input.reference input.width 1).isOk) &&
    outputs.all (fun output => (access memory output.reference output.width 1 true).isOk)

/-- Proves `ValidCall` for any well-formed `memory` passing `validCallCheck`. -/
theorem validCall_of_check (memory : Memory) (inputs outputs : List ArgumentView)
    (wellFormed : memory.WellFormed)
    (checked : validCallCheck memory inputs outputs = true := by decide +kernel) :
    ValidCall memory inputs outputs where
  wellFormed := wellFormed
  readable input member := by
    simp only [validCallCheck, Bool.and_eq_true, List.all_eq_true] at checked
    have ok := checked.1 input member
    cases readAt : read memory input.reference input.width 1 with
    | error fault => simp [readAt, Except.isOk, Except.toBool] at ok
    | ok bytes => exact ⟨bytes, rfl⟩
  writable output member := by
    simp only [validCallCheck, Bool.and_eq_true, List.all_eq_true] at checked
    have ok := checked.2 output member
    cases accessAt : access memory output.reference output.width 1 true with
    | error fault => simp [accessAt, Except.isOk, Except.toBool] at ok
    | ok _ => rfl

/-- Any memory with an empty static registry satisfies `StaticWorldValid` for native-sized,
    compatible static descriptors. -/
theorem staticWorld_of_empty (memory : Memory) (descriptors : List CIL.StaticDescriptor)
    (emptyStatics : memory.staticBindings = [] := by rfl)
    (descriptorsFit : ∀ descriptor ∈ descriptors,
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide +kernel)
    (compatible : StaticDescriptorsCompatible descriptors := by decide +kernel) :
    StaticWorldValid descriptors memory :=
  empty_static_world_valid descriptors memory descriptorsFit compatible.identities emptyStatics

/-- The entry facts a concrete fixture or refutation witness over `memory` needs: well-formed
    memory, `ValidCall` for its views and `StaticWorldValid` for its statics. -/
structure FixtureCallable (memory : Memory)
    (inputs outputs : List ArgumentView) (descriptors : List CIL.StaticDescriptor) : Prop where
  /-- The fixture memory satisfies the checked memory invariants. -/
  wellFormed : memory.WellFormed
  /-- Every listed input view is readable and every listed output view is writable. -/
  validCall : ValidCall memory inputs outputs
  /-- The static registry satisfies `StaticWorldValid` for `descriptors`. -/
  staticWorld : StaticWorldValid descriptors memory

/-- Constructs `FixtureCallable` in one step for an arbitrary `memoryOfAllocations` memory using
    decidable well-formedness, `ValidCall` and static-descriptor checks. -/
theorem memoryOfAllocations_call (allocations : List Allocation) (views : List View)
    (cells : AllocationId → Nat → Cell)
    (inputs outputs : List ArgumentView) (descriptors : List CIL.StaticDescriptor)
    (valid : allocationsViewsValid allocations views = true := by decide +kernel)
    (checked : validCallCheck (memoryOfAllocations allocations views cells) inputs outputs = true :=
      by decide +kernel)
    (descriptorsFit : ∀ descriptor ∈ descriptors,
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide +kernel)
    (compatible : StaticDescriptorsCompatible descriptors := by decide +kernel) :
    FixtureCallable (memoryOfAllocations allocations views cells) inputs outputs descriptors :=
  let wellFormed := memoryOfAllocations_wellFormed allocations views cells valid
  { wellFormed := wellFormed
    validCall := validCall_of_check _ inputs outputs wellFormed checked
    staticWorld := staticWorld_of_empty _ descriptors rfl descriptorsFit compatible }

/-- Per-buffer specification for `bufferMemory`: allocation size, alignment, optional initial
    bytes (`none` leaves every cell uninitialized), granted view slice and permissions, storage
    kind and declared sentinel offsets. -/
structure FixtureBuffer where
  /-- Allocation size in bytes. -/
  size : Nat
  /-- Allocation alignment (must be positive). -/
  alignment : Nat := 1
  /-- Initialized byte payload relative to `viewStart` (zero-padded past its length), or `none`
      for uninitialized storage. -/
  bytes : Option (List (BitVec 8)) := none
  /-- Start offset of the granted view inside the allocation. -/
  viewStart : Nat := 0
  /-- Byte length of the granted view inside the allocation. -/
  viewLength : Nat := size - viewStart
  /-- Whether the granted view permits reads. -/
  readable : Bool := true
  /-- Whether the granted view permits writes. -/
  writable : Bool := true
  /-- Storage kind of the allocation. -/
  kind : StorageKind := .callerStack
  /-- Declared sentinel offsets inside the allocation. -/
  sentinels : List Nat := [size]

/-- The live `Allocation` described by `buffer`. -/
def FixtureBuffer.allocation (buffer : FixtureBuffer) : Allocation :=
  ⟨buffer.kind, ⟨buffer.size, buffer.alignment, []⟩, true, buffer.sentinels⟩

/-- The `View` granted for `buffer` at allocation identity `id`. -/
def FixtureBuffer.view (buffer : FixtureBuffer) (id : AllocationId) : View :=
  ⟨id, buffer.viewStart, buffer.viewLength, buffer.readable, buffer.writable⟩

/-- The `ArgumentView` matching `buffer`'s granted view slice at allocation identity `id`. -/
def FixtureBuffer.argView (buffer : FixtureBuffer) (id : AllocationId) : ArgumentView :=
  ⟨⟨id, buffer.viewStart⟩, buffer.viewLength⟩

/-- Decidable check that `buffer`'s allocation is well formed and its view lies within `size`. -/
def FixtureBuffer.valid (buffer : FixtureBuffer) : Bool :=
  buffer.allocation.valid && decide (buffer.viewStart + buffer.viewLength ≤ buffer.size)

/-- Byte cell lookup for `bufferMemory`: initialized buffers return bytes relative to `viewStart`
    (zero-padded past the list length); buffers with `bytes = none` are uninitialized. -/
def bufferCells (buffers : List FixtureBuffer) (id offset : Nat) : Cell :=
  match buffers[id]? with
  | some buffer =>
    match buffer.bytes with
    | some data => ⟨data.getD (offset - buffer.viewStart) 0, true⟩
    | none => ⟨0, false⟩
  | none => ⟨0, false⟩

/-- Look up `offset` in sparse `(offset, byte)` overrides, returning `defaultByte` (`0`) when
    absent. When an offset appears more than once, the first entry wins. -/
def sparseByte (entries : List (Nat × BitVec 8)) (offset : Nat)
    (defaultByte : BitVec 8 := 0) : BitVec 8 :=
  match entries with
  | [] => defaultByte
  | (index, byte) :: rest =>
    if index == offset then byte else sparseByte rest offset defaultByte

/-- Materialize a `width`-byte list initialized to `defaultByte` (`0`) except at the `(offset,
    byte)` overrides in `entries` (offsets `≥ width` are ignored; first entry wins). -/
def sparseBytes (width : Nat) (entries : List (Nat × BitVec 8))
    (defaultByte : BitVec 8 := 0) : List (BitVec 8) :=
  (List.range width).map fun offset => sparseByte entries offset defaultByte

/-- `sparseBytes width entries defaultByte` always has length `width`. -/
@[simp] theorem sparseBytes_length (width : Nat) (entries : List (Nat × BitVec 8))
    (defaultByte : BitVec 8 := 0) :
    (sparseBytes width entries defaultByte).length = width := by
  simp [sparseBytes]

/-- Indexing into `sparseBytes` at an in-bounds `offset` yields `sparseByte`. -/
theorem sparseBytes_getElem (width : Nat) (entries : List (Nat × BitVec 8))
    (defaultByte : BitVec 8) (offset : Nat)
    (inBounds : offset < (sparseBytes width entries defaultByte).length) :
    (sparseBytes width entries defaultByte)[offset] = sparseByte entries offset defaultByte := by
  simp [sparseBytes]

/-- `List.getD` on `sparseBytes` at an in-bounds `offset` yields `sparseByte`. -/
theorem sparseBytes_getD (width : Nat) (entries : List (Nat × BitVec 8))
    (defaultByte : BitVec 8) (offset : Nat) (inBounds : offset < width) :
    (sparseBytes width entries defaultByte).getD offset 0 =
      sparseByte entries offset defaultByte := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa [sparseBytes_length] using inBounds)]
  simp [sparseBytes]

/-- An empty sparse override list produces `List.replicate width defaultByte`. -/
theorem sparseBytes_nil (width : Nat) (defaultByte : BitVec 8 := 0) :
    sparseBytes width [] defaultByte = List.replicate width defaultByte := by
  apply List.ext_getElem
  · simp [sparseBytes]
  · intro _ _ _
    simp [sparseBytes, sparseByte]

/-- A `FixtureBuffer` initialized from sparse `(offset, byte)` overrides relative to `viewStart`
    (filled with `defaultByte` elsewhere). -/
def FixtureBuffer.sparse (size : Nat) (entries : List (Nat × BitVec 8))
    (alignment : Nat := 1) (viewStart : Nat := 0) (viewLength : Nat := size - viewStart)
    (readable : Bool := true) (writable : Bool := true)
    (kind : StorageKind := .callerStack) (sentinels : List Nat := [size])
    (defaultByte : BitVec 8 := 0) : FixtureBuffer :=
  { size, alignment, bytes := some (sparseBytes viewLength entries defaultByte),
    viewStart, viewLength, readable, writable, kind, sentinels }

/-- Builds one `View` per buffer starting at allocation identity `start`, without going through
    `List.mapIdx` (avoiding `Array` conversion and `Classical.choice`). -/
def bufferViewsFrom (start : Nat) : List FixtureBuffer → List View
  | [] => []
  | buffer :: rest => buffer.view start :: bufferViewsFrom (start + 1) rest

/-- Membership in `bufferViewsFrom start buffers` corresponds to an in-bounds buffer index. -/
theorem mem_bufferViewsFrom_iff {start : Nat} {buffers : List FixtureBuffer} {view : View} :
    view ∈ bufferViewsFrom start buffers ↔
      ∃ (offset : Nat) (buffer : FixtureBuffer),
        buffers[offset]? = some buffer ∧ view = buffer.view (start + offset) := by
  induction buffers generalizing start with
  | nil =>
    simp [bufferViewsFrom]
  | cons head tail ih =>
    simp only [bufferViewsFrom, List.mem_cons]
    constructor
    · rintro (rfl | tailMem)
      · exact ⟨0, head, rfl, by simp⟩
      · obtain ⟨offset, buffer, atOff, rfl⟩ := ih.mp tailMem
        exact ⟨offset + 1, buffer, atOff, by rw [Nat.add_assoc, Nat.add_comm 1 offset]⟩
    · rintro ⟨offset, buffer, atOff, rfl⟩
      cases offset with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at atOff
        subst atOff
        exact Or.inl (by simp)
      | succ prev =>
        simp only [List.getElem?_cons_succ] at atOff
        exact Or.inr (ih.mpr ⟨prev, buffer, atOff, by rw [Nat.add_assoc, Nat.add_comm 1 prev]⟩)

/-- Caller memory containing one allocation and one view per entry of `buffers`, with per-buffer
    sizes, alignments, view offsets, permissions and optional initialization. -/
def bufferMemory (buffers : List FixtureBuffer) : Memory :=
  memoryOfAllocations
    (buffers.map FixtureBuffer.allocation)
    (bufferViewsFrom 0 buffers)
    (bufferCells buffers)

/-- O(1) decidable check that `view` has read or write access at `requiredAlignment` inside its
    buffer's granted view in `bufferMemory buffers`. -/
def bufferAccessCheck (buffers : List FixtureBuffer) (requiredAlignment : Nat) (writing : Bool)
    (view : ArgumentView) : Bool :=
  match buffers[view.reference.allocation]? with
  | some buffer =>
    validPosition buffer.allocation view.reference.offset &&
      decide (view.reference.offset + view.width ≤ buffer.size) &&
      decide (0 < requiredAlignment) &&
      (buffer.alignment % requiredAlignment == 0) &&
      (view.reference.offset % requiredAlignment == 0) &&
      !(writing && buffer.kind == .immutableStatic) &&
      (view.width == 0 ||
        (decide (buffer.viewStart ≤ view.reference.offset) &&
          decide (view.reference.offset + view.width ≤ buffer.viewStart + buffer.viewLength) &&
          if writing then buffer.writable else buffer.readable))
  | none => false

/-- O(1) decidable check that `view` is readable and initialized at `requiredAlignment` in
    `bufferMemory buffers`. -/
def bufferReadCheck (buffers : List FixtureBuffer) (requiredAlignment : Nat)
    (view : ArgumentView) : Bool :=
  bufferAccessCheck buffers requiredAlignment false view &&
    match buffers[view.reference.allocation]? with
    | some buffer => view.width == 0 || buffer.bytes.isSome
    | none => false

/-- Discharges a `FixtureBuffer` metadata, access or read check by `decide +kernel` on closed
    buffers, falling back to `simp` when byte payloads are symbolic. -/
macro "cil_fixture_check" : tactic =>
  `(tactic| (first
    | decide +kernel
    | simp [FixtureBuffer.valid, FixtureBuffer.allocation, FixtureBuffer.argView,
        FixtureBuffer.sparse, sparseBytes_length,
        bufferReadCheck, bufferAccessCheck, validPosition, Allocation.valid, nativeLimit,
        Allocation.labelBelow]))

/-- Discharges a fixture's frame-label check by evaluation. Labels depend only on each buffer's
    kind, so `rfl` closes the check when a byte payload is a free variable, which `decide`
    refuses; `cil_fixture_check` remains the fallback. -/
macro "cil_fixture_labels" : tactic =>
  `(tactic| (first | decide +kernel | rfl | cil_fixture_check))

/-- Every `bufferMemory` whose buffers pass `FixtureBuffer.valid` and whose frame labels are
    issued is well formed. -/
theorem bufferMemory_wellFormed (buffers : List FixtureBuffer)
    (valid : buffers.all FixtureBuffer.valid = true := by cil_fixture_check)
    (labels : buffers.all (·.allocation.labelBelow buffers.length) = true :=
      by cil_fixture_labels) :
    (bufferMemory buffers).WellFormed := by
  apply memoryOfAllocations_wellFormed
  simp only [List.all_eq_true, FixtureBuffer.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  simp only [List.all_eq_true] at labels
  simp only [allocationsViewsValid, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro allocation member
    obtain ⟨buffer, bufferMember, rfl⟩ := List.mem_map.mp member
    exact (valid buffer bufferMember).1
  · intro view member
    obtain ⟨id, buffer, atId, rfl⟩ := mem_bufferViewsFrom_iff.mp member
    simp only [Nat.zero_add, viewValid, FixtureBuffer.view, List.getElem?_map, atId,
      Option.map_some, decide_eq_true_eq]
    exact (valid buffer (List.mem_of_getElem? atId)).2
  · intro allocation member
    obtain ⟨buffer, bufferMember, rfl⟩ := List.mem_map.mp member
    simpa only [List.length_map] using labels buffer bufferMember

/-- Any slice passing `bufferAccessCheck` succeeds under `access` in `bufferMemory buffers` at
    `requiredAlignment`. -/
theorem bufferMemory_access (buffers : List FixtureBuffer) (reference : Reference)
    (viewWidth : Nat) (requiredAlignment : Nat := 1) (writing : Bool)
    (checked : bufferAccessCheck buffers requiredAlignment writing ⟨reference, viewWidth⟩ = true :=
      by cil_fixture_check) :
    access (bufferMemory buffers) reference viewWidth requiredAlignment writing = .ok () := by
  simp only [bufferAccessCheck] at checked
  cases atId : buffers[reference.allocation]? with
  | none => simp [atId] at checked
  | some buffer =>
    simp only [atId, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨⟨posOk, withinSize⟩, alignPos⟩, allocAligned⟩, offAligned⟩,
      notImmutable⟩, widthOrPerm⟩ := checked
    have allocAt : (bufferMemory buffers).allocations reference.allocation =
        some buffer.allocation := by
      simp [bufferMemory, memoryOfAllocations, atId]
    have liveAt : liveAllocation (bufferMemory buffers) reference.allocation =
        .ok buffer.allocation := by
      simp [liveAllocation, allocAt, FixtureBuffer.allocation, Pure.pure, Except.pure]
    have formAt : form (bufferMemory buffers) reference = .ok reference := by
      simp [form, liveAt, posOk, Pure.pure, Except.pure]
    have noImmutable : (writing && (buffer.kind == .immutableStatic)) = false := by
      rcases notImmutable with notWriting | notStatic
      · simp [notWriting]
      · simp [notStatic]
    have allPermitted :
        (List.range viewWidth).all (fun index =>
          permitted (bufferMemory buffers) writing
            { reference with offset := reference.offset + index }) = true := by
      rcases widthOrPerm with zeroWidth | ⟨⟨startLe, endLe⟩, permOk⟩
      · subst zeroWidth
        rfl
      · simp only [List.all_eq_true, List.mem_range]
        intro index indexBound
        have viewMem : buffer.view reference.allocation ∈ (bufferMemory buffers).views :=
          mem_bufferViewsFrom_iff.mpr ⟨reference.allocation, buffer, atId, by simp⟩
        simp only [permitted, List.any_eq_true]
        refine ⟨buffer.view reference.allocation, viewMem, ?_⟩
        simp only [FixtureBuffer.view, viewContains, Bool.and_eq_true, decide_eq_true_eq]
        have lowerBound : buffer.viewStart ≤ reference.offset + index :=
          Nat.le_trans startLe (Nat.le_add_right _ _)
        have upperBound : reference.offset + index < buffer.viewStart + buffer.viewLength :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left indexBound reference.offset) endLe
        exact ⟨⟨trivial, lowerBound, upperBound⟩, permOk⟩
    have zeroBeq : ((0 : Nat) == 0) = true := rfl
    simp only [access, formAt, liveAt, Bind.bind, Except.bind, Pure.pure, Except.pure,
      FixtureBuffer.allocation, List.any_nil, Bool.false_eq_true, ite_false, withinSize,
      ite_true, alignPos, allocAligned, offAligned, zeroBeq, decide_true, Bool.and_self,
      noImmutable, allPermitted]

/-- Reading `viewWidth` bytes passing `bufferReadCheck` succeeds in `bufferMemory buffers` and
    returns the bits of `bufferCells`. -/
theorem bufferMemory_read (buffers : List FixtureBuffer) (reference : Reference)
    (viewWidth : Nat) (requiredAlignment : Nat := 1)
    (checked : bufferReadCheck buffers requiredAlignment ⟨reference, viewWidth⟩ = true :=
      by cil_fixture_check) :
    read (bufferMemory buffers) reference viewWidth requiredAlignment =
      .ok ((List.range viewWidth).map fun index =>
        (bufferCells buffers reference.allocation (reference.offset + index)).bits) := by
  simp only [bufferReadCheck, Bool.and_eq_true] at checked
  have accessOk := bufferMemory_access buffers reference viewWidth requiredAlignment false checked.1
  have initOk := checked.2
  have allInit :
      ((List.range viewWidth).map fun index =>
        bufferCells buffers reference.allocation (reference.offset + index)).all
        (·.initialized) = true := by
    cases atId : buffers[reference.allocation]? with
    | none => simp [atId] at initOk
    | some buffer =>
      simp only [atId, Bool.or_eq_true, beq_iff_eq] at initOk
      rcases initOk with zeroWidth | hasBytes
      · subst zeroWidth
        rfl
      · cases dataAt : buffer.bytes with
        | none => simp [dataAt] at hasBytes
        | some data =>
          simp [List.all_eq_true, bufferCells, atId, dataAt]
  simp only [read, accessOk, Bind.bind, Except.bind, Pure.pure, Except.pure]
  change (if ((List.range viewWidth).map fun index =>
      bufferCells buffers reference.allocation (reference.offset + index)).all (·.initialized)
    then Except.ok (((List.range viewWidth).map fun index =>
      bufferCells buffers reference.allocation (reference.offset + index)).map (·.bits))
    else Except.error Fault.uninitialized) = _
  rw [allInit]
  simp [List.map_map, Function.comp_def]

/-- Reading the full granted view of initialized `buffer` at `id` returns its exact byte list
    when that list has length `buffer.viewLength`. -/
theorem bufferMemory_read_exact (buffers : List FixtureBuffer) (id : Nat)
    (buffer : FixtureBuffer) (data : List (BitVec 8)) (requiredAlignment : Nat := 1)
    (atId : buffers[id]? = some buffer) (hasBytes : buffer.bytes = some data)
    (exactLength : data.length = buffer.viewLength)
    (checked : bufferReadCheck buffers requiredAlignment (buffer.argView id) = true :=
      by cil_fixture_check) :
    read (bufferMemory buffers) ⟨id, buffer.viewStart⟩ buffer.viewLength requiredAlignment =
      .ok data := by
  have readOk :=
    bufferMemory_read buffers ⟨id, buffer.viewStart⟩ buffer.viewLength requiredAlignment checked
  rw [readOk]
  congr 1
  apply List.ext_getElem
  · simp [exactLength]
  · intro index leftBound rightBound
    simp only [List.getElem_map, List.getElem_range, bufferCells, atId, hasBytes,
      Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem rightBound]
    rfl

/-- `bufferMemory buffers` satisfies `ValidCall` whenever its buffers are valid and every input
    and output passes its O(1) view check. -/
theorem bufferMemory_validCall (buffers : List FixtureBuffer)
    (inputs outputs : List ArgumentView)
    (valid : buffers.all FixtureBuffer.valid = true := by cil_fixture_check)
    (inputsOk : inputs.all (bufferReadCheck buffers 1) = true := by cil_fixture_check)
    (outputsOk : outputs.all (bufferAccessCheck buffers 1 true) = true := by cil_fixture_check)
    (labels : buffers.all (·.allocation.labelBelow buffers.length) = true :=
      by cil_fixture_labels) :
    ValidCall (bufferMemory buffers) inputs outputs where
  wellFormed := bufferMemory_wellFormed buffers valid labels
  readable input member := by
    simp only [List.all_eq_true] at inputsOk
    exact ⟨_, bufferMemory_read buffers input.reference input.width 1 (inputsOk input member)⟩
  writable output member := by
    simp only [List.all_eq_true] at outputsOk
    exact bufferMemory_access buffers output.reference output.width 1 true (outputsOk output member)

/-- Constructs `FixtureCallable` in one step for `bufferMemory buffers` with O(1) per-view
    checks and decidable static-descriptor compatibility. -/
theorem bufferMemory_call (buffers : List FixtureBuffer)
    (inputs outputs : List ArgumentView) (descriptors : List CIL.StaticDescriptor)
    (valid : buffers.all FixtureBuffer.valid = true := by cil_fixture_check)
    (inputsOk : inputs.all (bufferReadCheck buffers 1) = true := by cil_fixture_check)
    (outputsOk : outputs.all (bufferAccessCheck buffers 1 true) = true := by cil_fixture_check)
    (descriptorsFit : ∀ descriptor ∈ descriptors,
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide +kernel)
    (compatible : StaticDescriptorsCompatible descriptors := by decide +kernel)
    (labels : buffers.all (·.allocation.labelBelow buffers.length) = true :=
      by cil_fixture_labels) :
    FixtureCallable (bufferMemory buffers) inputs outputs descriptors where
  wellFormed := bufferMemory_wellFormed buffers valid labels
  validCall := bufferMemory_validCall buffers inputs outputs valid inputsOk outputsOk labels
  staticWorld := staticWorld_of_empty _ descriptors rfl descriptorsFit compatible

/-- The zero-offset reference to fixture buffer `id`. -/
def fixtureRef (id : Nat) : Reference := ⟨id, 0⟩

/-- A `width`-byte argument view covering fixture buffer `id`. -/
def fixtureView (width id : Nat) : ArgumentView := ⟨fixtureRef id, width⟩

/-- Caller memory containing `buffers.length` live `callerStack` allocations, each of `width`
    bytes, initialized from `buffers` (zero-padded past a buffer's length) and granted both read
    and write authority. Static bindings, object slots, literals and pools are empty. -/
def fixtureMemory (width : Nat) (buffers : List (List (BitVec 8))) : Memory where
  allocations := fun id =>
    if id < buffers.length then some ⟨.callerStack, ⟨width, 1, []⟩, true, [width]⟩ else none
  cells := fun id offset =>
    ⟨match buffers[id]? with
      | some bytes => bytes.getD offset 0
      | none => 0, true⟩
  views := (List.range buffers.length).map fun id => ⟨id, 0, width, true, true⟩
  nextIdentity := buffers.length

/-- Every fixture memory with a native-sized `width` is well formed. -/
theorem fixtureMemory_wellFormed (width : Nat) (buffers : List (List (BitVec 8)))
    (fits : width < nativeLimit := by decide) :
    (fixtureMemory width buffers).WellFormed where
  allocations id allocation present := by
    simp only [fixtureMemory] at present
    split at present
    · cases present
      refine ⟨by assumption, fits, Nat.zero_lt_one, ?_, ?_⟩
      · intro offset member
        simp only [List.mem_singleton] at member
        exact Nat.le_of_eq member
      · intro _ member
        exact nomatch member
    · cases present
  slots _ _ _ held := nomatch held
  views view member := by
    simp only [fixtureMemory, List.mem_map, List.mem_range] at member
    obtain ⟨id, inBounds, rfl⟩ := member
    exact ⟨⟨.callerStack, ⟨width, 1, []⟩, true, [width]⟩,
      by simp [fixtureMemory, inBounds], by simp⟩
  pools _ member := nomatch member
  collections _ _ held := nomatch held
  frameLabels := .of_unlabeled fun _ _ present _ kind => by
    simp only [fixtureMemory] at present
    split at present
    · cases present
      cases kind
    · cases present

/-- Any slice inside one of `buffers` has both read and write access at alignment `1`. -/
theorem fixtureMemory_access (width : Nat) (buffers : List (List (BitVec 8)))
    (reference : Reference) (viewWidth : Nat) (writing : Bool)
    (fits : width < nativeLimit := by decide +kernel)
    (inBounds : reference.allocation < buffers.length := by decide +kernel)
    (within : reference.offset + viewWidth ≤ width := by decide +kernel) :
    access (fixtureMemory width buffers) reference viewWidth 1 writing = .ok () := by
  have offsetLeWidth : reference.offset ≤ width :=
    Nat.le_trans (Nat.le_add_right reference.offset viewWidth) within
  have offsetFits : reference.offset < nativeLimit := Nat.lt_of_le_of_lt offsetLeWidth fits
  have positionValid :
      validPosition ⟨.callerStack, ⟨width, 1, []⟩, true, [width]⟩ reference.offset = true := by
    simp only [validPosition, offsetFits, decide_true, Bool.true_and, Bool.or_eq_true,
      decide_eq_true_eq, Bool.and_eq_true, List.contains_eq_mem, List.mem_singleton]
    by_cases strictlyInside : reference.offset < width
    · exact Or.inl strictlyInside
    · exact Or.inr ⟨offsetLeWidth, Nat.le_antisymm offsetLeWidth (Nat.le_of_not_lt strictlyInside)⟩
  have allPermitted :
      (List.range viewWidth).all (fun index =>
        permitted (fixtureMemory width buffers) writing
          { reference with offset := reference.offset + index }) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro index indexBound
    simp only [permitted, fixtureMemory, List.any_eq_true, List.mem_map, List.mem_range]
    refine ⟨⟨reference.allocation, 0, width, true, true⟩,
      ⟨reference.allocation, inBounds, rfl⟩, ?_⟩
    have byteBound : reference.offset + index < width :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left indexBound reference.offset) within
    cases writing <;> simp [viewContains, byteBound]
  have allocAt : (fixtureMemory width buffers).allocations reference.allocation =
      some ⟨.callerStack, ⟨width, 1, []⟩, true, [width]⟩ := by
    simp [fixtureMemory, inBounds]
  have zeroBeq : ((0 : Nat) == 0) = true := rfl
  simp only [access, form, liveAllocation, allocAt, positionValid, within, allPermitted,
    Bind.bind, Except.bind, Pure.pure, Except.pure, List.any_nil, Bool.false_eq_true, ite_false,
    ite_true, Nat.zero_lt_one, Nat.mod_one, zeroBeq, Bool.and_self, decide_true]
  cases writing <;> rfl

/-- Reading `viewWidth` bytes inside a fixture buffer succeeds and returns its bytes,
    zero-padded past that buffer's length. -/
theorem fixtureMemory_read (width : Nat) (buffers : List (List (BitVec 8)))
    (reference : Reference) (viewWidth : Nat)
    (fits : width < nativeLimit := by decide)
    (inBounds : reference.allocation < buffers.length := by decide)
    (within : reference.offset + viewWidth ≤ width := by decide) :
    read (fixtureMemory width buffers) reference viewWidth 1 =
      .ok ((List.range viewWidth).map fun index =>
        match buffers[reference.allocation]? with
        | some bytes => bytes.getD (reference.offset + index) 0
        | none => 0) := by
  have readable := fixtureMemory_access width buffers reference viewWidth false fits inBounds within
  simp only [read, readable, Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [fixtureMemory]

/-- Reading the full `width` bytes of fixture buffer `id` returns its exact byte list when that
    list has length `width`. -/
theorem fixtureMemory_read_exact (width : Nat) (buffers : List (List (BitVec 8)))
    (id : Nat) (bytes : List (BitVec 8))
    (atId : buffers[id]? = some bytes) (exactLength : bytes.length = width)
    (fits : width < nativeLimit := by decide) :
    read (fixtureMemory width buffers) (fixtureRef id) width 1 = .ok bytes := by
  have inBounds : id < buffers.length := (List.getElem?_eq_some_iff.mp atId).1
  have readOk := fixtureMemory_read width buffers (fixtureRef id) width fits inBounds (by
    simp [fixtureRef])
  rw [readOk]
  congr 1
  simp only [fixtureRef, atId, Nat.zero_add]
  apply List.ext_getElem
  · simp [exactLength]
  · intro index leftBound rightBound
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem rightBound]
    rfl

/-- A fixture memory satisfies `ValidCall` for any input and output views fitting inside its
    buffers. -/
theorem fixtureMemory_validCall (width : Nat) (buffers : List (List (BitVec 8)))
    (inputs outputs : List ArgumentView)
    (fits : width < nativeLimit := by decide +kernel)
    (inputsIn : ∀ view ∈ inputs,
      view.reference.allocation < buffers.length ∧ view.reference.offset + view.width ≤ width :=
      by first | decide +kernel | simp [fixtureView, fixtureRef])
    (outputsIn : ∀ view ∈ outputs,
      view.reference.allocation < buffers.length ∧ view.reference.offset + view.width ≤ width :=
      by first | decide +kernel | simp [fixtureView, fixtureRef]) :
    ValidCall (fixtureMemory width buffers) inputs outputs where
  wellFormed := fixtureMemory_wellFormed width buffers fits
  readable input member := by
    have ⟨inBounds, within⟩ := inputsIn input member
    exact ⟨_, fixtureMemory_read width buffers input.reference input.width fits inBounds within⟩
  writable output member := by
    have ⟨inBounds, within⟩ := outputsIn output member
    exact fixtureMemory_access width buffers output.reference output.width true fits inBounds within

/-- A fixture memory has an empty static registry, so it satisfies `StaticWorldValid` for any
    native-sized, non-colliding list of static descriptors. -/
theorem fixtureMemory_staticWorld (width : Nat) (buffers : List (List (BitVec 8)))
    (descriptors : List CIL.StaticDescriptor)
    (descriptorsFit : ∀ descriptor ∈ descriptors,
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide +kernel)
    (identities : ∀ left ∈ descriptors, ∀ right ∈ descriptors,
      left.identity = right.identity → left = right) :
    StaticWorldValid descriptors (fixtureMemory width buffers) :=
  empty_static_world_valid descriptors (fixtureMemory width buffers) descriptorsFit identities rfl

/-- Decidable-compatibility form of `fixtureMemory_staticWorld`, using
    `StaticDescriptorsCompatible`. -/
theorem fixtureMemory_staticWorld_compatible (width : Nat) (buffers : List (List (BitVec 8)))
    (descriptors : List CIL.StaticDescriptor)
    (descriptorsFit : ∀ descriptor ∈ descriptors,
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide +kernel)
    (compatible : StaticDescriptorsCompatible descriptors := by decide +kernel) :
    StaticWorldValid descriptors (fixtureMemory width buffers) :=
  fixtureMemory_staticWorld width buffers descriptors descriptorsFit compatible.identities

/-- Constructs `FixtureCallable` in one step for any uniform fixture memory whose views lie inside
    `buffers` and whose static descriptors fit and are compatible. -/
theorem fixtureMemory_call (width : Nat) (buffers : List (List (BitVec 8)))
    (inputs outputs : List ArgumentView) (descriptors : List CIL.StaticDescriptor)
    (fits : width < nativeLimit := by decide +kernel)
    (inputsIn : ∀ view ∈ inputs,
      view.reference.allocation < buffers.length ∧ view.reference.offset + view.width ≤ width :=
      by first | decide +kernel | simp [fixtureView, fixtureRef])
    (outputsIn : ∀ view ∈ outputs,
      view.reference.allocation < buffers.length ∧ view.reference.offset + view.width ≤ width :=
      by first | decide +kernel | simp [fixtureView, fixtureRef])
    (descriptorsFit : ∀ descriptor ∈ descriptors,
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide +kernel)
    (compatible : StaticDescriptorsCompatible descriptors := by decide +kernel) :
    FixtureCallable (fixtureMemory width buffers) inputs outputs descriptors where
  wellFormed := fixtureMemory_wellFormed width buffers fits
  validCall := fixtureMemory_validCall width buffers inputs outputs fits inputsIn outputsIn
  staticWorld :=
    fixtureMemory_staticWorld_compatible width buffers descriptors descriptorsFit compatible

#print axioms sparseBytes_length
#print axioms sparseBytes_getElem
#print axioms sparseBytes_getD
#print axioms sparseBytes_nil
#print axioms mem_bufferViewsFrom_iff
#print axioms memoryOfAllocations_wellFormed
#print axioms validCall_of_check
#print axioms staticWorld_of_empty
#print axioms memoryOfAllocations_call
#print axioms bufferMemory_wellFormed
#print axioms bufferMemory_access
#print axioms bufferMemory_read
#print axioms bufferMemory_read_exact
#print axioms bufferMemory_validCall
#print axioms bufferMemory_call
#print axioms fixtureMemory_wellFormed
#print axioms fixtureMemory_access
#print axioms fixtureMemory_read
#print axioms fixtureMemory_read_exact
#print axioms fixtureMemory_validCall
#print axioms fixtureMemory_staticWorld
#print axioms fixtureMemory_staticWorld_compatible
#print axioms fixtureMemory_call

end CIL.Safety
