import CIL.Safety.InstructionMemory

/-!
# Readonly statics in the checked interpreter

`staticReference` resolves an extracted readonly static field to immutable storage, creating
it on first use and revalidating a cached binding on every later use. An opaque field's value
is not extracted, so it must already be bound by the caller and is never created. `staticLoad`
and `staticAddress` run `ldsfld`, `ldsflda` and a field `ldtoken` through the descriptor
bound to their pc; `staticArrayLoad` gives an array field's load. `staticInstruction` hands
every memory instruction, static spans included, to `memoryInstruction`.
-/

namespace CIL.Safety

/-- Decode a readonly field using its storage width and narrow signedness. -/
def staticLoadedValue (descriptor : CIL.StaticDescriptor) : Option CIL.Value :=
  match descriptor.scalar with
  | none => some (.aggregate descriptor.bytes)
  | some signed =>
    let number := byteNumber descriptor.bytes
    match descriptor.bytes.length with
    | 1 => some (.i32 (if signed then (BitVec.ofNat 8 number).signExtend 32
        else BitVec.ofNat 32 number))
    | 2 => some (.i32 (if signed then (BitVec.ofNat 16 number).signExtend 32
        else BitVec.ofNat 32 number))
    | 4 => some (.i32 (BitVec.ofNat 32 number))
    | 8 => some (.i64 (BitVec.ofNat 64 number))
    | _ => none

/-- Static initialization occurs before exposing the readonly view. Existing
    bindings are checked against the freshly extracted field bytes, lifetime
    and layout; cached contents are never trusted just because names match.
    An opaque binding may hold any bytes of the field's width, and without one the
    lookup faults: nothing supplies an opaque value except the caller's memory. -/
def staticReference (descriptor : CIL.StaticDescriptor) (m : Memory) :
    ExecutionResult (Memory × Reference) := do
  match m.staticBindings.find? (fun binding => binding.1 == descriptor.identity) with
  | some (_, reference) =>
    let allocation ← checkedAt (.address reference) descriptor.bytes.length
      (liveAllocation m reference.allocation)
    if allocation.kind == .immutableStatic && reference.offset == 0 &&
        allocation.layout.size == descriptor.bytes.length &&
        allocation.layout.alignment == descriptor.alignment then pure () else .error .invalidState
    let bytes ← checkedAt (.address reference) descriptor.bytes.length
      (read m reference descriptor.bytes.length 1)
    if descriptor.opaqueValue || bytes == descriptor.bytes then return (m, reference)
    else .error .invalidState
  | none =>
    if descriptor.opaqueValue then
      .error (.unsupported "Opaque static field value is not bound by the caller")
    let (id, memory) ← checkedAt .null descriptor.bytes.length (allocate m {
      kind := .immutableStatic
      layout := ⟨descriptor.bytes.length, descriptor.alignment, []⟩
      sentinels := [descriptor.bytes.length] })
    let reference : Reference := ⟨id, 0⟩
    return ({ memory with
      cells := fun other offset => if other == id then
        match descriptor.bytes[offset]? with
        | some byte => ⟨byte, true⟩
        | none => ⟨0, false⟩
        else memory.cells other offset
      views := ⟨id, 0, descriptor.bytes.length, true, false⟩ :: memory.views
      staticBindings := (descriptor.identity, reference) :: memory.staticBindings }, reference)

/-- `ldsfld` of an array field: a view of the field's read-only storage, which holds the elements
    its static constructor stored. Element writes through the view fault. -/
def staticArrayLoad (descriptor : CIL.StaticDescriptor) (element : CIL.ArrayElement)
    (memory : Memory) : ExecutionResult (Memory × Value) := do
  let (memory, reference) ← staticReference descriptor memory
  let view : ArrayView := ⟨.address reference, descriptor.bytes.length / element.width, element⟩
  let _ ← checkedAt view.reference 0 (view.validate memory)
  return (memory, .array view)

/-- A private slot for a local generic class closed over one local value type.
    The extractor checks the owner's field flags and the exact constructor store. -/
def singletonSlot (descriptor : CIL.StaticDescriptor) : Bool :=
  match descriptor.field.owner, descriptor.field.type with
  | .object owner _, .apply (.objectConstructor scope _) (.atom argument _ .valueType) =>
    owner == scope && argument == scope && descriptor.opaqueValue &&
      descriptor.scalar.isNone && descriptor.array.isNone && descriptor.alignment == 1 &&
      descriptor.bytes.length == objectFieldSlot && descriptor.bytes.all (· == 0) &&
      descriptor.initializer.isNone && descriptor.arrayInitializer.isNone
  | _, _ => false

/-- A singleton has its exact runtime class and shares its object with no other static field.
    All bindings of the same identity must agree. `loadSlot` checks liveness and position. -/
def singletonMatches (descriptor : CIL.StaticDescriptor) (memory : Memory)
    (slot : Reference) : Bool :=
  match memory.slots slot.allocation slot.offset with
  | .null => false
  | .address object =>
    (memory.allocations object.allocation).any (fun allocation =>
      allocation.kind == .object ⟨descriptor.field.type, []⟩ && allocation.layout.size == 0) &&
    memory.staticBindings.all fun (identity, other) =>
      (identity == descriptor.identity) ==
        (memory.slots other.allocation other.offset == .address object)

/-- `ldsfld` at `pc`: an opaque value read from the caller's binding, the value an initializer
    was checked to produce, or a view of an array field. RVA data has no extracted value to load. -/
def staticLoad (body : CIL.Method) (pc : Nat) (memory : Memory) :
    ExecutionResult (Memory × Value) := do
  let some descriptor := body.staticAt pc |
    .error (.unsupported "Missing extracted static field identity")
  if descriptor.opaqueValue then
    let (memory, reference) ← staticReference descriptor memory
    if let some element := descriptor.array then
      return (memory, ← loadArraySlot memory reference element)
    if descriptor.field.type.objectApplication then
      if singletonSlot descriptor && singletonMatches descriptor memory reference then
        return (memory, ← loadSlot memory reference)
      else .error .invalidState
    else
      let loaded ← checkedAt (.address reference) descriptor.bytes.length
        (read memory reference descriptor.bytes.length 1)
      let some value := staticLoadedValue { descriptor with bytes := loaded }
        | .error .invalidState
      return (memory, .scalar value)
  -- The translation certificate checks each initializer's result against these bytes.
  else if descriptor.initializer.isSome then
    let some value := staticLoadedValue descriptor | .error .invalidState
    return (memory, .scalar value)
  else match descriptor.array with
    | some element => staticArrayLoad descriptor element memory
    | none => .error (.unsupported "Static field value is not extracted")

/-- `ldsflda` or a field `ldtoken` at `pc`: the reference to the read-only storage of the
    descriptor bound there. -/
def staticAddress (body : CIL.Method) (pc : Nat) (memory : Memory) :
    ExecutionResult (Memory × Value) := do
  let some descriptor := body.staticAt pc |
    .error (.unsupported "Missing extracted static field identity")
  let (memory, reference) ← staticReference descriptor memory
  return (memory, .reference (.address reference))

/-- Runs a memory instruction, reading neither the method nor the pc. -/
def staticInstruction (_body : CIL.Method) (_pc : Nat) (operation : CIL.MemoryOp)
    (stack : List Value) (m : Memory) : ExecutionResult (Memory × List Value) :=
  memoryInstruction operation stack m

end CIL.Safety
