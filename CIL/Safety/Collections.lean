import CIL.Safety.HeapObjects
import CIL.RuntimeModel

/-!
# Checked List operations

A `List<T>` instance is an object allocation with no field bytes, and the memory's collection
table holds its elements. Construction allocates the instance and starts it empty; `Count`, `Add`,
the indexer and `Clear` read or replace the contents of a live instance. A null receiver throws
`NullReferenceException`, as the virtual call does, and an index outside the contents throws
`ArgumentOutOfRangeException`, as .NET 11's indexer does.
-/

namespace CIL.Safety

/-- The number an element of `element` keeps for a stack value: the low bytes of an `i32` for an
    element up to four bytes wide, the whole `i64` for an eight-byte one. -/
def listNumber (element : CIL.ArrayElement) : CIL.Value → Option Nat
  | .i32 word =>
    if element.width ≤ 4 then some (word.toNat % 2 ^ (8 * element.width)) else none
  | .i64 word => if element.width = 8 then some word.toNat else none
  | _ => none

/-- The stack value of a kept element, extended to the stack width as a load of `element` is. -/
def listValue (element : CIL.ArrayElement) (number : Nat) : CIL.Value :=
  match element.width with
  | 1 => .i32 (if element.signed then (BitVec.ofNat 8 number).signExtend 32
      else (BitVec.ofNat 8 number).zeroExtend 32)
  | 2 => .i32 (if element.signed then (BitVec.ofNat 16 number).signExtend 32
      else (BitVec.ofNat 16 number).zeroExtend 32)
  | 8 => .i64 (BitVec.ofNat 64 number)
  | _ => .i32 (BitVec.ofNat 32 number)

/-- The identity and contents of the list `receiver` names. A null receiver throws; any other
    must be a live instance whose contents are a list of `element`. -/
def listItems (memory : Memory) (element : CIL.ArrayElement) (receiver : ManagedReference) :
    ExecutionResult (AllocationId × ListContents) := do
  match receiver with
  | .null => .error (.thrown .nullReference)
  | .address reference =>
    let _ ← formObject memory receiver
    match memory.collections reference.allocation with
    | some (.list held items) =>
      if held = element then return (reference.allocation, items) else .error .invalidState
    | none => .error .invalidState

/-- A fresh instance of the closed class `owner` with no elements. The instance has no field
    bytes, and its contents are not charged to the heap budget. -/
def createList (owner : CIL.Extraction.TypeExpr) (element : CIL.ArrayElement) (memory : Memory) :
    ExecutionResult (Reference × Memory) := do
  let (object, memory) ← allocateObject memory ⟨owner, []⟩ 0
  return (object, setCollection memory object.allocation (.list element .empty))

/-- Runs one `List<T>` member of the class `owner` over `element`s. The stack holds the receiver
    beneath the arguments; construction pushes the new instance. -/
def listInstruction (operation : CIL.ListOperation) (owner : CIL.Extraction.TypeExpr)
    (element : CIL.ArrayElement) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  match operation, stack with
  | .create false, rest =>
    let (object, memory) ← createList owner element memory
    return (memory, .object (.address object) :: rest)
  | .create true, .scalar (.i32 capacity) :: rest =>
    if capacity.toInt < 0 then .error (.thrown .argumentOutOfRange) else pure ()
    if capacity.toNat > maxArrayLength then .error (.thrown .outOfMemory) else pure ()
    let (object, memory) ← createList owner element memory
    return (memory, .object (.address object) :: rest)
  | .count, .object receiver :: rest =>
    let (_, items) ← listItems memory element receiver
    if items.length > maxArrayLength then .error .invalidState else pure ()
    return (memory, .scalar (.i32 (BitVec.ofNat 32 items.length)) :: rest)
  | .add, .scalar value :: .object receiver :: rest =>
    let (identity, items) ← listItems memory element receiver
    let some number := listNumber element value | .error .invalidState
    if items.length ≥ maxArrayLength then .error (.thrown .outOfMemory) else pure ()
    return (setCollection memory identity (.list element (items.push number)), rest)
  | .get, .scalar (.i32 index) :: .object receiver :: rest =>
    let (_, items) ← listItems memory element receiver
    let some number := items.entries.find? index.toNat | .error (.thrown .argumentOutOfRange)
    return (memory, .scalar (listValue element number) :: rest)
  | .set, .scalar value :: .scalar (.i32 index) :: .object receiver :: rest =>
    let (identity, items) ← listItems memory element receiver
    if index.toNat ≥ items.length then .error (.thrown .argumentOutOfRange) else pure ()
    let some number := listNumber element value | .error .invalidState
    return (setCollection memory identity (.list element (items.set index.toNat number)), rest)
  | .clear, .object receiver :: rest =>
    let (identity, _) ← listItems memory element receiver
    return (setCollection memory identity (.list element .empty), rest)
  | _, _ => .error .invalidState

end CIL.Safety
