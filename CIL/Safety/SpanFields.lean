import CIL.Safety.InstructionMemory

/-!
# Span fields of byref-like structs

A `Span<T>` or `ReadOnlySpan<T>` field of a byref-like struct occupies 16 bytes of the struct's
home: the CLR's managed reference followed by a 32-bit length. The home reserves those bytes, so
byte loads, stores and copies of them fault. The field's reference lives in the managed slot
table at the field's offset and its length in four cells after the reference. The home records
the field's element width and access in model cells of the reserved bytes when it is created, so
a span operation given the field's address rebuilds the view the field's type describes. A
zeroed field holds the default view, null and empty.

The home belongs to the frame that owns it, and every frame entered later, its callees among
them, carries a larger label. An assignment accepts a frame-owned buffer only when its frame's
label is at most the label of the frame that owns the field's home: the buffer belongs to that
frame or a frame that called it, and outlives the field. A load revalidates the view only, since
a stored view's buffer lives at least as long as its field.
-/

namespace CIL.Safety

/-- The bytes a span field occupies: a managed reference and a 32-bit length, padded to 16. -/
def spanFieldSize : Nat := 16

/-- The model cells at the start of a span field that record its element width. -/
def spanFieldWidthBytes : Nat := 8

/-- The offset of a span field's length within the field, after its reference. -/
def spanFieldLengthOffset : Nat := 8

/-- The bytes of a span field's length. -/
def spanFieldLengthBytes : Nat := 4

/-- The offset of the model cell recording whether a span field is writable. -/
def spanFieldAccessOffset : Nat := 12

/-- The reserved byte interval of a span field of its struct. -/
def _root_.CIL.SpanField.slot (field : SpanField) : Nat × Nat := (field.offset, spanFieldSize)

/-- The model cells, by offset in the struct, that record the element width and access of
    `field`. -/
def _root_.CIL.SpanField.descriptor (field : SpanField) : List (Nat × BitVec 8) :=
  ((List.range spanFieldWidthBytes).zip (numberBytes field.width spanFieldWidthBytes)).map
      (fun (index, bits) => (field.offset + index, bits)) ++
    [(field.offset + spanFieldAccessOffset, if field.writable then 1 else 0)]

/-- The bytes of a fresh struct home of `size` bytes holding `spans`: each span field's element
    width and access in its model cells, and every other byte zero when `zero` holds, as
    `InitLocals` does. A zeroed span field holds the default view. -/
def initStructHome (memory : Memory) (home : Reference) (size : Nat) (spans : List SpanField)
    (zero : Bool) : Memory :=
  { memory with cells := fun id offset =>
      if id = home.allocation ∧ home.offset ≤ offset ∧ offset < home.offset + size then
        match (spans.flatMap SpanField.descriptor).lookup (offset - home.offset) with
        | some bits => ⟨bits, true⟩
        | none => if zero then ⟨0, true⟩ else memory.cells id offset
      else memory.cells id offset }

/-- Creating a struct home's bytes changes only the bytes of its own allocation. -/
theorem initStructHome_memory_below {memory : Memory} {home : Reference} {size watermark : Nat}
    {spans : List SpanField} {zero : Bool} (above : watermark ≤ home.allocation) :
    MemoryBelow watermark memory (initStructHome memory home size spans zero) := by
  refine ⟨fun _ _ => rfl, fun id below offset => ?_, fun _ _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl⟩
  simp only [initStructHome]
  split
  · rename_i hit
    obtain ⟨rfl, -, -⟩ := hit
    omega
  · rfl
#print axioms initStructHome_memory_below

/-- Creating a struct home's bytes keeps every allocation. -/
theorem initStructHome_extension (memory : Memory) (home : Reference) (size : Nat)
    (spans : List SpanField) (zero : Bool) :
    AllocationExtension memory (initStructHome memory home size spans zero) :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩
#print axioms initStructHome_extension

/-- Creating a struct home's bytes keeps memory well formed, which no byte affects. -/
theorem initStructHome_wellFormed {memory : Memory} {home : Reference} {size : Nat}
    {spans : List SpanField} {zero : Bool} (formed : memory.WellFormed) :
    (initStructHome memory home size spans zero).WellFormed :=
  ⟨formed.allocations, formed.slots, formed.views, formed.pools,
    formed.collections, formed.frameLabels⟩
#print axioms initStructHome_wellFormed

/-- The live struct storage of the span field at `field`; any other address is unsupported. -/
def spanFieldStorage (memory : Memory) (field : Reference) : Checked Allocation := do
  let _ ← form memory field
  let storage ← liveAllocation memory field.allocation
  if storage.layout.referenceSlots.contains (field.offset, spanFieldSize) then return storage
  else .error .unsupportedLayout

/-- Every byte of the span field at `field` grants the requested authority. -/
def spanFieldPermitted (memory : Memory) (write : Bool) (field : Reference) : Bool :=
  (List.range spanFieldSize).all fun index =>
    permitted memory write { field with offset := field.offset + index }

/-- The element width and access the home recorded for the span field at `field`. -/
def spanFieldType (memory : Memory) (field : Reference) : Checked (Nat × Bool) := do
  let widthCells := (List.range spanFieldWidthBytes).map fun index =>
    memory.cells field.allocation (field.offset + index)
  let access := memory.cells field.allocation (field.offset + spanFieldAccessOffset)
  unless widthCells.all (·.initialized) && access.initialized do throw .uninitialized
  return (byteNumber (widthCells.map (·.bits)), access.bits == 1)

/-- A view the span field at `field` in `storage` may hold. A buffer owned by a frame must
    belong to the frame that owns the field or an earlier frame; storage outside every
    frame outlives every frame buffer and holds none. -/
def spanFieldLifetime (storage : Allocation) (memory : Memory)
    (view : SpanView) : Checked Unit := do
  view.validate memory
  let .address reference := view.reference | return ()
  let backing ← liveAllocation memory reference.allocation
  match backing.kind, storage.kind with
  | .frame source, .frame owner =>
    if source ≤ owner then return () else .error .expiredLifetime
  | .frame _, _ => .error .expiredLifetime
  | _, _ => return ()

/-- The length cells of the span field at `field`. -/
def spanFieldLengthCells (memory : Memory) (field : Reference) : List Cell :=
  (List.range spanFieldLengthBytes).map fun index =>
    memory.cells field.allocation (field.offset + spanFieldLengthOffset + index)

/-- The view the span field at `field` holds, revalidated against its backing buffer. -/
def loadSpanField (memory : Memory) (field : Reference) : Checked SpanView := do
  let _ ← spanFieldStorage memory field
  unless spanFieldPermitted memory false field do throw .unreadable
  let (width, writable) ← spanFieldType memory field
  let cells := spanFieldLengthCells memory field
  unless cells.all (·.initialized) do throw .uninitialized
  let view : SpanView :=
    ⟨memory.slots field.allocation field.offset, byteNumber (cells.map (·.bits)), width,
      writable⟩
  view.validate memory
  return view

/-- Whether `view` may be assigned to the span field at `field`: the field is writable mutable
    storage, the view has the field's element width and access, and it outlives the field. -/
def spanFieldAssignable (memory : Memory) (field : Reference) (view : SpanView) :
    Checked Unit := do
  let storage ← spanFieldStorage memory field
  if storage.kind = .immutableStatic then throw .unwritable
  unless spanFieldPermitted memory true field do throw .unwritable
  let (width, writable) ← spanFieldType memory field
  if view.width != width || view.writable != writable then throw .unsupportedLayout
  spanFieldLifetime storage memory view

/-- The memory once the span field at `field` holds `view`: its reference in the slot table, its
    length in the length cells, and read authority over the field, as a write grants. -/
def spanFieldWrite (memory : Memory) (field : Reference) (view : SpanView) : Memory :=
  let saved := setSlot memory field view.reference
  let length := numberBytes view.length spanFieldLengthBytes
  let start := field.offset + spanFieldLengthOffset
  { saved with
    views := writeViews saved field spanFieldSize
    cells := fun id offset =>
      if id = field.allocation ∧ start ≤ offset ∧ offset < start + spanFieldLengthBytes then
        match length[offset - start]? with
        | some bits => ⟨bits, true⟩
        | none => saved.cells id offset
      else saved.cells id offset }

/-- Assign a view of the field's own element width and access to the span field at `field`. -/
def storeSpanField (memory : Memory) (field : Reference) (view : SpanView) : Checked Memory := do
  spanFieldAssignable memory field view
  return spanFieldWrite memory field view

/-- The address of the field at byte `offset` of the struct `receiver` addresses. -/
def spanFieldAddress (memory : Memory) (receiver : Reference) (offset : Nat) :
    ExecutionResult Reference :=
  checkedAt (.address receiver) 0 (add memory receiver 1 (BitVec.ofNat 64 offset))

/-- `ldfld` of a span field at `offset` with element width `width`: the view it holds, through
    a reference to its struct. A struct value holds no span field, since byte copies of one
    fault. -/
def loadSpanFieldValue (offset width : Nat) (writable : Bool) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) := do
  match stack with
  | .reference (.address receiver) :: rest | .readOnlyReference (.address receiver) :: rest =>
    let field ← spanFieldAddress memory receiver offset
    let view ← checkedAt (.address field) spanFieldSize (loadSpanField memory field)
    if view.width != width || view.writable != writable then .error .invalidState else
      return (memory, .bufferSpan view :: rest)
  | .reference .null :: _ | .readOnlyReference .null :: _ =>
    .error (.memory .nullDereference .null 0)
  | _ => .error (.unsupported "Span field outside a struct home")

/-- `stfld` of a span field at `offset` with element width `width`: assign a view of the field's
    type through a writable reference to its struct. -/
def storeSpanFieldValue (offset width : Nat) (writable : Bool) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) := do
  match stack with
  | .bufferSpan view :: .reference (.address receiver) :: rest =>
    if view.width != width || view.writable != writable then .error .invalidState else
      let field ← spanFieldAddress memory receiver offset
      return (← checkedAt (.address field) spanFieldSize (storeSpanField memory field view), rest)
  | .span reference length :: .reference (.address receiver) :: rest =>
    if writable then .error .invalidState else
      let field ← spanFieldAddress memory receiver offset
      let view : SpanView := ⟨reference, length, width, false⟩
      return (← checkedAt (.address field) spanFieldSize (storeSpanField memory field view), rest)
  | _ :: .readOnlyReference reference :: _ =>
    .error (.memory .unwritable reference spanFieldSize)
  | _ :: .reference .null :: _ => .error (.memory .nullDereference .null 0)
  | _ => .error (.unsupported "Span field outside a struct home")

/-- Whether the span field at `field` was created with element width `width` and access
    `writable`, the type an address formed at the field's declaration names. -/
def spanFieldTyped (memory : Memory) (field : Reference) (width : Nat) (writable : Bool) :
    Checked Unit := do
  let _ ← spanFieldStorage memory field
  if (← spanFieldType memory field) != (width, writable) then throw .unsupportedLayout

/-- `ldflda` of a span field at `offset` declared with element width `width` and access
    `writable`: its address, read-only through a read-only reference, once the home records that
    type. A span operation given the address reads the view the field holds at that width, so a
    struct reinterpreted as one with another span type faults here. -/
def spanFieldReference (offset width : Nat) (writable : Bool) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) := do
  match stack with
  | .reference (.address receiver) :: rest =>
    let field ← spanFieldAddress memory receiver offset
    checkedAt (.address field) spanFieldSize (spanFieldTyped memory field width writable)
    return (memory, .reference (.address field) :: rest)
  | .readOnlyReference (.address receiver) :: rest =>
    let field ← spanFieldAddress memory receiver offset
    checkedAt (.address field) spanFieldSize (spanFieldTyped memory field width writable)
    return (memory, .readOnlyReference (.address field) :: rest)
  | .reference .null :: _ | .readOnlyReference .null :: _ =>
    .error (.memory .nullDereference .null 0)
  | _ => .error (.unsupported "Span field outside a struct home")

/-- A span operand given as the address of a span field: the view the field holds when the
    operation runs. Every other operand is unchanged. -/
def spanFieldOperand (memory : Memory) (value : Value) : ExecutionResult Value :=
  match value with
  | .reference (.address field) | .readOnlyReference (.address field) =>
    match spanFieldStorage memory field with
    | .ok _ => return .bufferSpan (← checkedAt (.address field) spanFieldSize
        (loadSpanField memory field))
    | .error _ => pure value
  | _ => pure value

/-- The stack with each of its top `count` entries read as `spanFieldOperand` reads it. -/
def spanFieldOperands (memory : Memory) : Nat → List Value → ExecutionResult (List Value)
  | 0, stack => pure stack
  | _ + 1, [] => pure []
  | count + 1, value :: rest => do
    return (← spanFieldOperand memory value) :: (← spanFieldOperands memory count rest)

/-- How many operands of `operation` `spanFieldOperands` reads: all of an operation whose
    operands are spans and numbers, and none of one that reads a reference or an array, whose
    address operand a span field's address must not replace. The match has no default, so each
    new operation is classified. -/
def spanFieldOperandCount (operation : CIL.MemoryOp) : Nat :=
  match operation with
  | .observeView _ | .spanReinterpret .. | .spanCopy .. | .spanEqual _ | .spanFill .. | .spanItem _
  | .spanIndexOfAnyExcept _ | .spanReverse | .spanLength | .spanSlice .. | .spanReadOnly
  | .spanReference =>
    operation.argumentCount
  | .arrayFill .. | .spanCreate | .createSpan _ | .spanEmpty .. | .spanFromReference ..
  | .spanSingleReference .. | .arraySpan .. | .binaryRead .. | .binaryWrite .. | .marshalRead ..
  | .marshalWrite .. | .pointerTransfer .. | .vectorUnsafe .. | .bigMul64 _ | .divRemOut _
  | .asRef | .add .. | .byteOffset | .bitcastByteBool | .bitcastValue .. | .nullRef | .isNullRef
  | .throwIfNull | .zeroGuard .. | .comparisonGuard .. | .primitiveCompare .. | .nullable ..
  | .copyBlock _ | .initBlock _
  | .load128 | .load256 | .load512 | .store128 | .store256 | .store512 => 0

/-- A span operand is passed unchanged or as the view a span field holds. -/
theorem spanFieldOperand_ok {memory : Memory} {value result : Value}
    (converted : spanFieldOperand memory value = .ok result) :
    result = value ∨ ∃ view, result = .bufferSpan view := by
  unfold spanFieldOperand at converted
  split at converted <;> (try split at converted) <;> first
    | (cases converted; exact .inl rfl)
    | (simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at converted
       split at converted
       · cases converted
       · cases converted; exact .inr ⟨_, rfl⟩)
#print axioms spanFieldOperand_ok

/-- A holder load copies ordinary cells without observing uninitialized bytes.
    Its field must have the declared width and access and live backing storage. -/
def loadHolder (memory : Memory) (home : Reference) (size : Nat) (field : SpanField) :
    ExecutionResult Value := do
  let stop := field.offset + spanFieldSize
  if size < stop then .error .invalidState else
    let front ← checkedAt (.address home) field.offset (readSnapshot memory home field.offset 1)
    let address := { home with offset := home.offset + field.offset }
    let view ← checkedAt (.address address) spanFieldSize (loadSpanField memory address)
    if view.width != field.width || view.writable != field.writable then .error .invalidState
    else
      let tail := { home with offset := home.offset + stop }
      let back ← checkedAt (.address tail) (size - stop) (readSnapshot memory tail (size - stop) 1)
      return .holder (front, back) view

/-- A holder store preserves the initialization flags on both sides of the span.
    The reserved slot checks the same type and lifetime as a direct field store. -/
def storeHolder (memory : Memory) (home : Reference) (size : Nat) (field : SpanField)
    (bytes : HolderBytes) (view : SpanView) : ExecutionResult Memory := do
  let stop := field.offset + spanFieldSize
  if bytes.1.length != field.offset || stop + bytes.2.length != size ||
      view.width != field.width || view.writable != field.writable then
    .error .invalidState
  else
    let first ← checkedAt (.address home) field.offset (writeSnapshot memory home bytes.1 1)
    let tail := { home with offset := home.offset + stop }
    let second ← checkedAt (.address tail) bytes.2.length (writeSnapshot first tail bytes.2 1)
    let address := { home with offset := home.offset + field.offset }
    checkedAt (.address address) spanFieldSize (storeSpanField second address view)

/-- A typed holder load through either a writable or read-only reference. -/
def transferHolder (size : Nat) (field : SpanField) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) :=
  match stack with
  | .reference (.address home) :: rest | .readOnlyReference (.address home) :: rest => do
    return (memory, (← loadHolder memory home size field) :: rest)
  | .reference .null :: _ | .readOnlyReference .null :: _ =>
    .error (.memory .nullDereference .null 0)
  | _ => .error .invalidState

/-- Loads or stores a typed primitive, struct or vector using its checked storage shape.
    A span load accepts only a span value, which stays in place (`step` has already read a home
    as its slot's view); a null reference faults as a null dereference and any other operand is
    invalid. -/
def transferObject (shape : ValueShape) (store : Bool) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) :=
  match shape, store with
  | .primitive width signed, false => observedTransfer (.scalar width signed) false stack memory
  | .primitive width _, true => observedTransfer (.scalar width false) true stack memory
  | .aggregate size, store => observedTransfer (.snapshot (.aggregate size)) store stack memory
  | .vector 16, false => memoryInstruction .load128 stack memory
  | .vector 32, false => memoryInstruction .load256 stack memory
  | .vector 64, false => memoryInstruction .load512 stack memory
  | .vector 16, true => memoryInstruction .store128 stack memory
  | .vector 32, true => memoryInstruction .store256 stack memory
  | .vector 64, true => memoryInstruction .store512 stack memory
  | .holder size field, false => transferHolder size field stack memory
  | .span, false => match stack with
    | .bufferSpan _ :: _ | .span .. :: _ => .ok (memory, stack)
    | .reference .null :: _ | .readOnlyReference .null :: _ =>
      .error (.memory .nullDereference .null 0)
    | _ => .error .invalidState
  | .unsupported reason, _ => .error (.unsupported reason)
  | _, _ => .error (.unsupported "Object transfer shape")

end CIL.Safety
