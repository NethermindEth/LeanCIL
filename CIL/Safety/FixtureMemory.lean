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

/-- Decidable check that every allocation is well formed and every view lies inside its
    allocation. -/
def allocationsViewsValid (allocations : List Allocation) (views : List View) : Bool :=
  allocations.all Allocation.valid && views.all (viewValid allocations)

/-- `memoryOfAllocations` is well formed whenever its allocations and views pass
    `allocationsViewsValid`. Independent of `cells`. -/
theorem memoryOfAllocations_wellFormed (allocations : List Allocation) (views : List View)
    (cells : AllocationId → Nat → Cell)
    (valid : allocationsViewsValid allocations views = true := by decide) :
    (memoryOfAllocations allocations views cells).WellFormed where
  allocations id allocation present := by
    simp only [allocationsViewsValid, Bool.and_eq_true, List.all_eq_true] at valid
    simp only [memoryOfAllocations] at present
    have ⟨inBounds, _⟩ := List.getElem?_eq_some_iff.mp present
    have member : allocation ∈ allocations := List.mem_of_getElem? present
    exact ⟨inBounds, (allocation_valid_iff allocation).mp (valid.1 allocation member)⟩
  slots _ _ _ held := nomatch held
  views view member := by
    simp only [allocationsViewsValid, Bool.and_eq_true, List.all_eq_true] at valid
    have checked := valid.2 view member
    simp only [viewValid] at checked
    cases atId : allocations[view.allocation]? with
    | none => simp [atId] at checked
    | some allocation =>
      simp only [atId, decide_eq_true_eq] at checked
      exact ⟨allocation, by simp [memoryOfAllocations, atId], checked⟩
  pools _ member := nomatch member

/-- Decidable check that every input view is readable and every output view is writable at
    alignment `1` in `memory`. -/
def validCallCheck (memory : Memory) (inputs outputs : List ArgumentView) : Bool :=
  inputs.all (fun input => (read memory input.reference input.width 1).isOk) &&
    outputs.all (fun output => (access memory output.reference output.width 1 true).isOk)

/-- Proves `ValidCall` for any well-formed `memory` passing `validCallCheck`. -/
theorem validCall_of_check (memory : Memory) (inputs outputs : List ArgumentView)
    (wellFormed : memory.WellFormed)
    (checked : validCallCheck memory inputs outputs = true := by decide) :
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
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide)
    (compatible : StaticDescriptorsCompatible descriptors := by decide) :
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
    (valid : allocationsViewsValid allocations views = true := by decide)
    (checked : validCallCheck (memoryOfAllocations allocations views cells) inputs outputs = true :=
      by decide)
    (descriptorsFit : ∀ descriptor ∈ descriptors,
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide)
    (compatible : StaticDescriptorsCompatible descriptors := by decide) :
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

/-- Caller memory containing one allocation and one view per entry of `buffers`, with per-buffer
    sizes, alignments, view offsets, permissions and optional initialization. -/
def bufferMemory (buffers : List FixtureBuffer) : Memory :=
  memoryOfAllocations
    (buffers.map FixtureBuffer.allocation)
    (buffers.mapIdx fun id buffer => buffer.view id)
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

/-- Discharges a `FixtureBuffer` metadata, access or read check by `decide` on closed buffers,
    falling back to `simp` when byte payloads are symbolic. -/
macro "cil_fixture_check" : tactic =>
  `(tactic| (first
    | decide
    | simp [FixtureBuffer.valid, FixtureBuffer.allocation, FixtureBuffer.argView,
        bufferReadCheck, bufferAccessCheck, validPosition, Allocation.valid, nativeLimit]))

/-- Every `bufferMemory` whose buffers pass `FixtureBuffer.valid` is well formed. -/
theorem bufferMemory_wellFormed (buffers : List FixtureBuffer)
    (valid : buffers.all FixtureBuffer.valid = true := by cil_fixture_check) :
    (bufferMemory buffers).WellFormed := by
  apply memoryOfAllocations_wellFormed
  simp only [List.all_eq_true, FixtureBuffer.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  simp only [allocationsViewsValid, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, ?_⟩
  · intro allocation member
    obtain ⟨buffer, bufferMember, rfl⟩ := List.mem_map.mp member
    exact (valid buffer bufferMember).1
  · intro view member
    obtain ⟨id, inBounds, rfl⟩ := List.mem_iff_getElem.mp member
    have lengthEq : id < buffers.length := by simpa using inBounds
    simp only [List.getElem_mapIdx, viewValid, FixtureBuffer.view, List.getElem?_map,
      List.getElem?_eq_getElem lengthEq, Option.map_some, decide_eq_true_eq]
    exact (valid buffers[id] (List.getElem_mem lengthEq)).2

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
    have inBounds : reference.allocation < buffers.length := (List.getElem?_eq_some_iff.mp atId).1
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
        have viewMem : buffer.view reference.allocation ∈ (bufferMemory buffers).views := by
          simp only [bufferMemory, memoryOfAllocations, List.mem_iff_getElem]
          refine ⟨reference.allocation, by simpa using inBounds, ?_⟩
          have bufferEq : buffers[reference.allocation] = buffer :=
            (List.getElem?_eq_some_iff.mp atId).2
          simp [List.getElem_mapIdx, bufferEq]
        simp only [permitted, List.any_eq_true]
        refine ⟨buffer.view reference.allocation, viewMem, ?_⟩
        simp only [FixtureBuffer.view, viewContains, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨trivial, by omega, by omega⟩, permOk⟩
    simp only [access, formAt, liveAt, Bind.bind, Except.bind, Pure.pure, Except.pure,
      FixtureBuffer.allocation, List.any_nil, Bool.false_eq_true, ite_false, withinSize,
      ite_true, alignPos, allocAligned, offAligned, beq_self_eq_true, decide_true, Bool.and_self,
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
    (outputsOk : outputs.all (bufferAccessCheck buffers 1 true) = true := by cil_fixture_check) :
    ValidCall (bufferMemory buffers) inputs outputs where
  wellFormed := bufferMemory_wellFormed buffers valid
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
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide)
    (compatible : StaticDescriptorsCompatible descriptors := by decide) :
    FixtureCallable (bufferMemory buffers) inputs outputs descriptors where
  wellFormed := bufferMemory_wellFormed buffers valid
  validCall := bufferMemory_validCall buffers inputs outputs valid inputsOk outputsOk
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

/-- Any slice inside one of `buffers` has both read and write access at alignment `1`. -/
theorem fixtureMemory_access (width : Nat) (buffers : List (List (BitVec 8)))
    (reference : Reference) (viewWidth : Nat) (writing : Bool)
    (fits : width < nativeLimit := by decide)
    (inBounds : reference.allocation < buffers.length := by decide)
    (within : reference.offset + viewWidth ≤ width := by decide) :
    access (fixtureMemory width buffers) reference viewWidth 1 writing = .ok () := by
  have offsetFits : reference.offset < nativeLimit := Nat.lt_of_le_of_lt (by omega) fits
  have positionValid :
      validPosition ⟨.callerStack, ⟨width, 1, []⟩, true, [width]⟩ reference.offset = true := by
    simp only [validPosition, offsetFits, decide_true, Bool.true_and, Bool.or_eq_true,
      decide_eq_true_eq, Bool.and_eq_true, List.contains_eq_mem, List.mem_singleton]
    by_cases strictlyInside : reference.offset < width
    · exact Or.inl strictlyInside
    · exact Or.inr ⟨by omega, by omega⟩
  have allPermitted :
      (List.range viewWidth).all (fun index =>
        permitted (fixtureMemory width buffers) writing
          { reference with offset := reference.offset + index }) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro index indexBound
    simp only [permitted, fixtureMemory, List.any_eq_true, List.mem_map, List.mem_range]
    refine ⟨⟨reference.allocation, 0, width, true, true⟩,
      ⟨reference.allocation, inBounds, rfl⟩, ?_⟩
    cases writing <;> simp [viewContains] <;> omega
  have allocAt : (fixtureMemory width buffers).allocations reference.allocation =
      some ⟨.callerStack, ⟨width, 1, []⟩, true, [width]⟩ := by
    simp [fixtureMemory, inBounds]
  simp only [access, form, liveAllocation, allocAt, positionValid, within, allPermitted,
    Bind.bind, Except.bind, Pure.pure, Except.pure, List.any_nil, Bool.false_eq_true, ite_false,
    ite_true, Nat.zero_lt_one, Nat.mod_one, beq_self_eq_true, Bool.and_self, decide_true]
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
    (fits : width < nativeLimit := by decide)
    (inputsIn : ∀ view ∈ inputs,
      view.reference.allocation < buffers.length ∧ view.reference.offset + view.width ≤ width :=
      by decide)
    (outputsIn : ∀ view ∈ outputs,
      view.reference.allocation < buffers.length ∧ view.reference.offset + view.width ≤ width :=
      by decide) :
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
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide)
    (identities : ∀ left ∈ descriptors, ∀ right ∈ descriptors,
      left.identity = right.identity → left = right) :
    StaticWorldValid descriptors (fixtureMemory width buffers) :=
  empty_static_world_valid descriptors (fixtureMemory width buffers) descriptorsFit identities rfl

/-- Decidable-compatibility form of `fixtureMemory_staticWorld`, using
    `StaticDescriptorsCompatible`. -/
theorem fixtureMemory_staticWorld_compatible (width : Nat) (buffers : List (List (BitVec 8)))
    (descriptors : List CIL.StaticDescriptor)
    (descriptorsFit : ∀ descriptor ∈ descriptors,
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide)
    (compatible : StaticDescriptorsCompatible descriptors := by decide) :
    StaticWorldValid descriptors (fixtureMemory width buffers) :=
  fixtureMemory_staticWorld width buffers descriptors descriptorsFit compatible.identities

/-- Constructs `FixtureCallable` in one step for any uniform fixture memory whose views lie inside
    `buffers` and whose static descriptors fit and are compatible. -/
theorem fixtureMemory_call (width : Nat) (buffers : List (List (BitVec 8)))
    (inputs outputs : List ArgumentView) (descriptors : List CIL.StaticDescriptor)
    (fits : width < nativeLimit := by decide)
    (inputsIn : ∀ view ∈ inputs,
      view.reference.allocation < buffers.length ∧ view.reference.offset + view.width ≤ width :=
      by decide)
    (outputsIn : ∀ view ∈ outputs,
      view.reference.allocation < buffers.length ∧ view.reference.offset + view.width ≤ width :=
      by decide)
    (descriptorsFit : ∀ descriptor ∈ descriptors,
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide)
    (compatible : StaticDescriptorsCompatible descriptors := by decide) :
    FixtureCallable (fixtureMemory width buffers) inputs outputs descriptors where
  wellFormed := fixtureMemory_wellFormed width buffers fits
  validCall := fixtureMemory_validCall width buffers inputs outputs fits inputsIn outputsIn
  staticWorld :=
    fixtureMemory_staticWorld_compatible width buffers descriptors descriptorsFit compatible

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
