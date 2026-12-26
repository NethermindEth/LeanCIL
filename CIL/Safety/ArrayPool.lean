import CIL.Safety.ArrayAllocation
import CIL.Safety.HeapObjects
import CIL.RuntimeModel

/-!
# Checked array-pool operations

Rent consumes an explicit runtime outcome and grants a fresh rental's byte authority.
Return consumes its ownership obligation and revokes every byte view of that rental.
The allocation stays live, so returning storage never masquerades as freeing a CLR object.
A stack probe likewise consumes the next answer the caller supplies in the pool state.
-/

namespace CIL.Safety

/-- Pool protocol violations are model failures, not promised CLR exceptions. -/
def poolViolation (reason : String) : ExecutionFault := .unsupported s!"ArrayPool: {reason}"

/-- The non-null shared-pool object bound to this element type by the runtime environment. -/
def sharedPool (memory : Memory) (element : CIL.ArrayElement) :
    ExecutionResult ManagedReference := do
  let some identity := memory.pools.shared.lookup element
    | .error (poolViolation "shared pool is not bound")
  let reference := ManagedReference.address ⟨identity, 0⟩
  let _ ← formObject memory reference
  return reference

/-- A receiver must be the bound shared pool of the exact closed element type. -/
def poolReceiver (memory : Memory) (element : CIL.ArrayElement)
    (receiver : ManagedReference) : ExecutionResult Nat := do
  if receiver == .null then .error (.thrown .nullReference) else pure ()
  let expected ← sharedPool memory element
  if receiver != expected then .error (poolViolation "receiver is not the bound shared pool")
    else pure ()
  match receiver with
  | .address reference => return reference.allocation
  | .null => .error (.thrown .nullReference)

/-- .NET 11 may skip zeroing a fresh pool array for primitive elements other than Boolean. -/
private def poolAllocationBytes (element : CIL.ArrayElement) (unspecified : Nat → BitVec 8) :
    Nat → BitVec 8 :=
  match element with
  | .boolean | .enumeration .. | .aggregate .. | .vector .. => fun _ => 0
  | .signed8 | .unsigned8 | .signed16 | .unsigned16 | .signed32 | .unsigned32
  | .signed64 | .unsigned64 | .nativeInt | .nativeUInt | .character => unspecified

/-- A rental starts with the bytes of its fresh allocation, supplied buffer or retained rental. -/
def poolContents (memory : Memory) (element : CIL.ArrayElement) (choice : PoolRentChoice) :
    ExecutionResult (Nat → Cell) := do
  match choice.contents with
  | .allocated bytes => return fun offset => ⟨poolAllocationBytes element bytes offset, true⟩
  | .supplied bytes => return fun offset => ⟨bytes offset, true⟩
  | .reused number =>
    let some lease := memory.pools.leases.find? (·.number == number)
      | .error (poolViolation "reuse names an unknown rental")
    if lease.pool != choice.pool || lease.element != element || lease.length != choice.length ||
        !lease.returned || !lease.retainOnReturn || lease.reused then
      .error (poolViolation "reuse requires returned storage retained by the same pool")
    else pure ()
    let allocation ← checkedAt (.address ⟨lease.identity, 0⟩) 0
      (liveAllocation memory lease.identity)
    if allocation.kind != .managedHeap ||
        allocation.layout.size != choice.length * element.width then
      .error (poolViolation "reused storage has the wrong allocation shape")
    else pure ()
    return memory.cells lease.identity

/-- Reusing returned storage does not reactivate any alias of its former rental. -/
def consumePoolStorage (contents : PoolContents) (leases : List PoolLease) : List PoolLease :=
  match contents with
  | .allocated _ | .supplied _ => leases
  | .reused number => leases.map fun lease =>
    if lease.number == number then { lease with reused := true } else lease

/-- The fresh rental keeps arbitrary initialized bytes, its complete view and its obligation. -/
def rentedMemory (memory allocated : Memory) (view : ArrayView) (identity : Nat)
    (choice : PoolRentChoice) (remaining : List PoolRentChoice) (cells : Nat → Cell) : Memory :=
  { allocated with
    cells := fun other offset =>
      if other == identity then cells offset else allocated.cells other offset
    pools := { memory.pools with
      choices := remaining
      leases := ⟨memory.pools.nextNumber, identity, choice.pool, view.elementType,
          view.length, choice.retainOnReturn,
          false, false⟩ ::
        consumePoolStorage choice.contents memory.pools.leases } }

/-- Rent may yield excess capacity and arbitrary old data; neither is fixed by the API contract.
    A zero minimum yields an empty array, as .NET 11's shared pool returns its empty singleton. -/
def rentArray (memory : Memory) (element : CIL.ArrayElement) (receiver : ManagedReference)
    (minimumLength : BitVec 32) : ExecutionResult (ArrayView × Memory) := do
  let pool ← poolReceiver memory element receiver
  if minimumLength.toInt < 0 then .error (.thrown .argumentOutOfRange) else pure ()
  if minimumLength.toNat > maxArrayLength then .error (.thrown .outOfMemory) else pure ()
  if memory.pools.leases.any (·.identity == memory.nextIdentity) then
    .error (poolViolation "rental identity is already recorded")
  else pure ()
  let choice :: remaining := memory.pools.choices
    | .error (poolViolation "rent outcome is not supplied")
  if choice.pool != pool || choice.length < minimumLength.toNat ||
      minimumLength == 0 && choice.length != 0 then
    .error (poolViolation "rent outcome does not fit the requested pool and length")
  else pure ()
  if choice.length > maxArrayLength then
    .error (poolViolation "rent outcome exceeds the maximum array length")
  else pure ()
  let bytes ← poolContents memory element choice
  let (view, allocated) ← allocateArray memory element choice.length
  return (view, rentedMemory memory allocated view memory.nextIdentity choice remaining bytes)

/-- Returning retained storage clears its full capacity only when clearing was requested. -/
def returnedMemory (memory : Memory) (lease : PoolLease) (clear : Bool) : Memory :=
  { memory with
    cells := fun identity offset =>
      if clear && lease.retainOnReturn && identity == lease.identity &&
          offset < lease.length * lease.element.width then ⟨0, true⟩
      else memory.cells identity offset
    views := memory.views.filter (fun view => view.allocation != lease.identity)
    pools := { memory.pools with
      leases := memory.pools.leases.map fun entry =>
        if entry.identity == lease.identity then { entry with returned := true } else entry } }

/-- `memory` once a stack probe has consumed its supplied answer: `remaining` answers are left. -/
def probedMemory (memory : Memory) (remaining : List Bool) : Memory :=
  { memory with pools := { memory.pools with stackProbes := remaining } }

/-- Return accepts exactly one outstanding rental of this pool and revokes all its byte views. -/
def returnArray (memory : Memory) (element : CIL.ArrayElement) (receiver : ManagedReference)
    (view : ArrayView) (clear : Bool) : ExecutionResult Memory := do
  let pool ← poolReceiver memory element receiver
  let .address reference := view.reference | .error (.thrown .argumentNull)
  let some lease := memory.pools.leases.find? (·.identity == reference.allocation)
    | .error (poolViolation "array has no rental obligation")
  if lease.returned then .error (poolViolation "rental has already been returned") else pure ()
  if lease.pool != pool || lease.element != element || view.elementType != element ||
      view.length != lease.length || reference.offset != 0 then
    .error (poolViolation "array does not belong to this pool and rental")
  else pure ()
  let allocation ← checkedAt view.reference 0 (liveAllocation memory reference.allocation)
  if allocation.kind != .managedHeap || allocation.layout.size != view.length * element.width then
    .error (poolViolation "rental storage has the wrong allocation shape")
  else pure ()
  if clear && lease.retainOnReturn then
    let _ ← checkedAt view.reference allocation.layout.size
      (access memory reference allocation.layout.size 1 true)
    pure ()
  else pure ()
  return returnedMemory memory lease clear

/-- No rental obligation was added or lost across a method boundary. -/
def PoolBalanced (before after : Memory) : Prop :=
  before.pools.obligations.Perm after.pools.obligations

/-- The checked stack effects of shared-pool operations preserve unrelated stack values. -/
def arrayPoolInstruction (operation : CIL.ArrayPoolOperation) (element : CIL.ArrayElement)
    (stack : List Value) (memory : Memory) : ExecutionResult (Memory × List Value) := do
  match operation, stack with
  | .shared, rest => return (memory, .object (← sharedPool memory element) :: rest)
  | .rent, .scalar (.i32 minimumLength) :: .object receiver :: rest =>
    let (view, memory) ← rentArray memory element receiver minimumLength
    return (memory, .array view :: rest)
  | .release, .scalar (.i32 clear) :: .array view :: .object receiver :: rest =>
    return (← returnArray memory element receiver view (clear.setWidth 8 != 0), rest)
  | .release, .scalar (.i32 clear) :: .object .null :: .object receiver :: rest =>
    return (← returnArray memory element receiver ⟨.null, 0, element⟩ (clear.setWidth 8 != 0), rest)
  | _, _ => .error .invalidState

end CIL.Safety
