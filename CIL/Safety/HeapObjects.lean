import CIL.Safety.ArrayAllocation
import CIL.Extraction.MetadataNames

/-!
# Heap objects

Class instances on the checked heap. An object reference is null or offset 0 of a live
allocation whose kind records the object's runtime type (`formObject`). It carries no byte
position, so code can neither observe nor forge one, and since allocation identities are never
reused, reference equality compares identities alone. `CIL/Safety/Execution.lean` uses these
observations for `ceq`, `beq`, `bne.un`, `brtrue`, `brfalse` and `cgt.un` against null, and
`allocateObject` for `newobj`, which charges each instance to `Memory.heapBudget`. A struct-typed
field gets its own allocation (`allocateStructFields`), which its slot holds. The exceptions the
runtime makes for faulting instructions get an opaque object (`allocateFaultException`).
-/

namespace CIL.Safety

/-- Whether a formed object reference is non-null, as `brtrue` and `x != null` observe it. -/
def objectNonNull (memory : Memory) (reference : ManagedReference) : ExecutionResult Bool := do
  let _ ← formObject memory reference
  return reference != .null

/-- Reference equality of two formed object references: both null, or the same allocation. -/
def objectEqual (memory : Memory) (left right : ManagedReference) : ExecutionResult Bool := do
  let _ ← formObject memory left
  let _ ← formObject memory right
  return left == right

/-- `cgt.un` on object references: defined only against null, where it tests presence. -/
def objectAboveNull (memory : Memory) (left right : ManagedReference) :
    ExecutionResult Bool := do
  match right with
  | .null => objectNonNull memory left
  | .address _ => .error .invalidState

/-- The runtime type the allocation of the live object `receiver` records. A reference to
    anything but an object is ill-typed. -/
def runtimeTypeOf (memory : Memory) (receiver : Reference) : ExecutionResult RuntimeType := do
  let allocation ← checkedAt (.address receiver) 0 (liveAllocation memory receiver.allocation)
  match allocation.kind with
  | .object type => .ok type
  | _ => .error .invalidState

/-- `System.Exception` as CoreLib defines it and as a reference assembly names it. -/
def exceptionClasses : List CIL.Extraction.TypeExpr :=
  [.object CIL.Extraction.coreLibraryScope CIL.ExceptionType.baseException.ownerName,
    .atom CIL.Extraction.runtimeScope CIL.ExceptionType.baseException.ownerName .classType]

/-- `System.Object` as CoreLib defines it and as a reference assembly names it. -/
def objectClasses : List CIL.Extraction.TypeExpr :=
  [.object CIL.Extraction.coreLibraryScope "System.Object",
    .atom CIL.Extraction.runtimeScope "System.Object" .classType]

/-- The scope and full name of a class spelling. -/
private def classSpelling :
    CIL.Extraction.TypeExpr → Option (String × CIL.Extraction.ClassName)
  | .object scope name => some (scope, name)
  | .atom scope name .classType => some (scope, .ofText name)
  | _ => none

/-- Runtime identity of two class spellings: two full names are two classes, while one full name
    in two scopes may be one forwarded class. Other spellings defer to `sameRuntimeType`. -/
def sameClass (left right : CIL.Extraction.TypeExpr) : Option Bool :=
  match classSpelling left, classSpelling right with
  | some (scope, name), some (otherScope, otherName) =>
    if name != otherName then some false else if scope == otherScope then some true else none
  | _, _ => CIL.Extraction.sameRuntimeType left right

/-- The fault raised by `throw` at the top of the evaluation stack. A live object raises its
    exact runtime exception type, or `thrownClass` for another class whose lineage includes
    `System.Exception`. Any other class is inconclusive. -/
def throwFault (memory : Memory) : List Value → ExecutionFault
  | .object .null :: _ => .thrown .nullReference
  | .object (.address receiver) :: _ =>
    match runtimeTypeOf memory receiver with
    | .error fault => fault
    | .ok type =>
      if receiver.offset != 0 then .invalidState else
      match CIL.Extraction.runtimeException? type.identity with
      | some exception => .thrown exception
      | none =>
        if type.lineage.any fun base => exceptionClasses.any (sameClass base · == some true) then
          .thrownClass type.identity
        else .unsupported "Thrown object has an unmodelled runtime exception type"
  | _ => .invalidState

/-- A reference to the start of a live object of the named runtime exception class. -/
structure ExceptionObject (memory : Memory) (reference : Reference)
    (exception : CIL.ExceptionType) : Prop where
  start : reference.offset = 0
  classOf : ∃ type, runtimeTypeOf memory reference = .ok type ∧
    CIL.Extraction.runtimeException? type.identity = some exception

/-- A live exception object is a valid argument to a method taking an object reference. -/
theorem ExceptionObject.forms {memory reference exception}
    (object : ExceptionObject memory reference exception) :
    formObject memory (.address reference) = .ok (.object (.address reference)) := by
  obtain ⟨type, live, _⟩ := object.classOf
  unfold runtimeTypeOf at live
  unfold formObject
  cases checked : checkedAt (.address reference) 0
      (liveAllocation memory reference.allocation) with
  | error fault => simp [checked, bind, Except.bind] at live
  | ok allocation =>
    cases kind : allocation.kind <;> simp_all [bind, Except.bind, object.start]

#print axioms ExceptionObject.forms

/-- Throwing the object reports its exact exception class and discards the rest of the stack. -/
theorem ExceptionObject.thrown {memory reference exception}
    (object : ExceptionObject memory reference exception) (rest : List Value) :
    throwFault memory (.object (.address reference) :: rest) = .thrown exception := by
  obtain ⟨type, live, named⟩ := object.classOf
  simp [throwFault, live, object.start, named]

#print axioms ExceptionObject.thrown

/-- The model fault of a virtual call on an instance of a class its dispatch table omits: the
    class is outside the extraction's closed set, so the model selects no body for it. -/
def outsideDispatchTable : ExecutionFault :=
  .unsupported "Virtual call on an instance of a class outside its dispatch table"

/-- The body a virtual call enters for the live object `receiver`: the entry of `targets` for
    its exact runtime class, or `outsideDispatchTable`. -/
def virtualTarget (memory : Memory) (targets : List (CIL.Extraction.TypeExpr × Nat))
    (receiver : Reference) : ExecutionResult Nat := do
  let type ← runtimeTypeOf memory receiver
  match targets.lookup type.identity with
  | some callee => .ok callee
  | none => .error outsideDispatchTable

/-- A selected body is one the table lists. -/
theorem virtualTarget_mem {memory : Memory} {targets : List (CIL.Extraction.TypeExpr × Nat)}
    {receiver : Reference} {callee : Nat}
    (selected : virtualTarget memory targets receiver = .ok callee) :
    callee ∈ targets.map Prod.snd := by
  unfold virtualTarget at selected
  cases typed : runtimeTypeOf memory receiver with
  | error fault => simp [typed, Bind.bind, Except.bind] at selected
  | ok type =>
    simp only [typed, Bind.bind, Except.bind] at selected
    cases found : targets.lookup type.identity with
    | none => simp [found] at selected
    | some entry =>
      simp only [found, Except.ok.injEq] at selected
      subst selected
      induction targets with
      | nil => simp at found
      | cons head tail ih =>
        obtain ⟨identity, index⟩ := head
        simp only [List.lookup_cons] at found
        split at found
        · cases found; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih found)

#print axioms virtualTarget_mem

/-- `castclass` (`throwing`) or `isinst` of class `type` on a formed object reference: null and
    an object whose runtime lineage contains `type` pass unchanged; any other object becomes
    null, or throws `System.InvalidCastException` for `castclass` (ECMA-335 III.4.3, III.4.6). -/
def objectTest (memory : Memory) (type : CIL.Extraction.TypeExpr) (throwing : Bool)
    (reference : ManagedReference) : ExecutionResult ManagedReference := do
  let _ ← formObject memory reference
  match reference with
  | .null => pure .null
  | .address object =>
    let runtime ← runtimeTypeOf memory object
    if type ∈ runtime.lineage then pure reference
    else if throwing then .error (.thrown .invalidCast)
    else pure .null

/-- Whether a catch of class `type` takes an exception of class `runtime`: `type` is that class, a
    base its lineage lists, or `System.Object`. The lineage must include `System.Exception`, since
    the runtime wraps any other thrown object before a handler sees it, and a class identity
    metadata cannot settle (`sameClass`) is inconclusive. -/
def catchesClass (type : CIL.Extraction.TypeExpr) (runtime : RuntimeType) :
    ExecutionResult Bool :=
  let isException := runtime.lineage.any fun base =>
    exceptionClasses.any (sameClass base · == some true)
  if !isException then .error (.unsupported "Raised object outside System.Exception") else
  -- The lineage establishes the base class under either of its two platform spellings.
  if exceptionClasses.contains type then .ok true else
  let verdicts := (runtime.lineage ++ objectClasses).map (sameClass type)
  if verdicts.contains (some true) then .ok true
  else if verdicts.all (· == some false) then .ok false
  else .error (.unsupported "Catch type identity is not settled by metadata")

/-- Whether a catch of class `type` takes the live object `reference`, by its runtime class. -/
def catchesObject (memory : Memory) (type : CIL.Extraction.TypeExpr) (reference : Reference) :
    ExecutionResult Bool := do
  catchesClass type (← runtimeTypeOf memory reference)

/-- Object storage is aligned to the 8-byte field slots of the admitted 64-bit targets. -/
def objectAlignment : Nat := 8

/-- `memory` with a `size`-byte instance of `type` at its next identity: live, zeroed, fully
    readable and writable, and charged to the heap budget. -/
def objectMemory (memory : Memory) (type : RuntimeType) (size : Nat) : Memory :=
  { memory with
    allocations := fun identity => if identity = memory.nextIdentity then
      some ⟨.object type, ⟨size, objectAlignment, []⟩, true, [size]⟩
      else memory.allocations identity
    cells := fun identity offset =>
      if identity = memory.nextIdentity then ⟨0, true⟩ else memory.cells identity offset
    slots := fun identity offset =>
      if identity = memory.nextIdentity then .null else memory.slots identity offset
    views := ⟨memory.nextIdentity, 0, size, true, true⟩ :: memory.views
    nextIdentity := memory.nextIdentity + 1
    heapBudget := memory.heapBudget.map (· - size) }

/-- A fresh instance of `type` with `size` zeroed bytes and authority over all of them, or
    `allocationFailure` when `size` exceeds the heap budget, which it otherwise consumes. No
    frame owns the instance, so it lives as long as some reference to it can be observed. -/
def allocateObject (memory : Memory) (type : RuntimeType) (size : Nat) :
    ExecutionResult (Reference × Memory) := do
  if size > memory.heapBudget.getD size then
    .error (.allocationFailure size (memory.heapBudget.getD size)) else pure ()
  let (identity, allocated) ← checkedAt .null size
    (allocate memory ⟨.object type, ⟨size, objectAlignment, []⟩, true, [size]⟩)
  return (⟨identity, 0⟩,
    { arrayMemory allocated identity size with heapBudget := memory.heapBudget.map (· - size) })

/-- `memory` where code may access only `length` bytes from `start` of the allocation `identity`.
    That allocation's other bytes keep their contents but can be neither read nor written.
    Authority over every other allocation is unchanged. -/
def limitAuthority (memory : Memory) (identity : AllocationId) (start length : Nat) : Memory :=
  { memory with views := ⟨identity, start, length, true, true⟩ ::
      memory.views.filter (·.allocation != identity) }

/-- The range alone decides access to the limited allocation. Other permissions are unchanged. -/
theorem limitAuthority_permitted (memory : Memory) (identity : AllocationId)
    (start length : Nat) (writing : Bool) (reference : Reference) :
    permitted (limitAuthority memory identity start length) writing reference =
      if reference.allocation = identity then
        decide (start ≤ reference.offset ∧ reference.offset < start + length)
      else permitted memory writing reference := by
  unfold permitted limitAuthority
  simp only [List.any_cons, List.any_filter]
  by_cases same : reference.allocation = identity
  · subst same
    have removed : (memory.views.any fun view => (view.allocation != reference.allocation) &&
        (viewContains view reference && if writing then view.writable else view.readable)) =
          false := by
      rw [List.any_eq_false]
      intro view _
      by_cases held : view.allocation = reference.allocation <;> simp [viewContains, held]
    rw [removed]
    simp [viewContains]
  · have kept : (fun view : View => (view.allocation != identity) &&
        (viewContains view reference && if writing then view.writable else view.readable)) =
          fun view => viewContains view reference &&
            if writing then view.writable else view.readable := by
      funext view
      by_cases held : view.allocation = identity
      · have other : ¬ view.allocation = reference.allocation := fun equal =>
          same (equal.symm.trans held)
        simp [viewContains, other]
      · simp [held]
    rw [kept]
    simp [viewContains, same, Ne.symm same]

#print axioms limitAuthority_permitted

/-- An exception the runtime makes itself when an ordinary instruction faults. -/
inductive FaultException where
  /-- `System.OverflowException`, from checked integer arithmetic. -/
  | overflow
  /-- `System.DivideByZeroException`, from an integer division or remainder. -/
  | divideByZero
  /-- `System.NullReferenceException`, from an access through a null managed pointer. -/
  | nullReference
  deriving DecidableEq, Repr

/-- The modelled exception type a fault exception is an instance of. -/
def FaultException.exception : FaultException → CIL.ExceptionType
  | .overflow => .overflow
  | .divideByZero => .divideByZero
  | .nullReference => .nullReference

/-- The CoreLib classes a fault exception derives from, nearest first, up to `System.Exception`. -/
def FaultException.bases : FaultException → List CIL.ExceptionType
  | .overflow | .divideByZero => [.arithmetic, .systemException, .baseException]
  | .nullReference => [.systemException, .baseException]

/-- The runtime type of a fault exception, with every class as CoreLib defines it. -/
def FaultException.type (raised : FaultException) : RuntimeType :=
  let coreClass := fun exception : CIL.ExceptionType =>
    CIL.Extraction.TypeExpr.object CIL.Extraction.coreLibraryScope exception.ownerName
  ⟨coreClass raised.exception, raised.bases.map coreClass⟩

/-- The runtime type of a fault exception names the exception it stands for. -/
theorem FaultException.runtimeException?_type (raised : FaultException) :
    CIL.Extraction.runtimeException? raised.type.identity = some raised.exception :=
  CIL.Extraction.runtimeException?_definingClass raised.exception

#print axioms FaultException.runtimeException?_type

/-- Whether a catch of class `type` takes a fault exception. The name of a modelled exception settles
    it under either platform scope, since its CoreLib bases are known. Any other class is tested as
    `catchesClass` tests it. -/
def FaultException.caughtBy (type : CIL.Extraction.TypeExpr) (raised : FaultException) :
    ExecutionResult Bool :=
  match CIL.Extraction.runtimeException? type with
  | some named => .ok (decide (named ∈ raised.exception :: raised.bases))
  | none => catchesClass type raised.type

/-- The model size of a fault exception: one slot for each of the fourteen instance fields of
    `System.Exception`. The derived classes declare none. -/
def faultExceptionSize : Nat := 14 * objectFieldSlot

/-- A fresh object for a fault exception, charged to the heap budget. The runtime fills its fields,
    so the model grants no access to them: a field read or write faults. -/
def allocateFaultException (memory : Memory) (raised : FaultException) :
    ExecutionResult (Reference × Memory) := do
  let (object, allocated) ← allocateObject memory raised.type faultExceptionSize
  return (object, limitAuthority allocated object.allocation 0 0)

/-- A fresh `size`-byte heap allocation for a struct-typed class field: live, zeroed, fully
    readable and writable, and charged to the heap budget like the instance that holds it. -/
def allocateFieldStorage (memory : Memory) (size : Nat) :
    ExecutionResult (Reference × Memory) := do
  if size > memory.heapBudget.getD size then
    .error (.allocationFailure size (memory.heapBudget.getD size)) else pure ()
  let (identity, allocated) ← checkedAt .null size
    (allocate memory ⟨.managedHeap, ⟨size, objectAlignment, []⟩, true, [size]⟩)
  return (⟨identity, 0⟩,
    { arrayMemory allocated identity size with heapBudget := memory.heapBudget.map (· - size) })

/-- Gives each struct-typed field of the instance `object`, listed by field index and struct
    size, a fresh allocation of its own, which the field's slot then holds. -/
def allocateStructFields (object : Reference) : List (Nat × Nat) → Memory → ExecutionResult Memory
  | [], memory => .ok memory
  | (index, size) :: rest, memory => do
    let (storage, memory) ← allocateFieldStorage memory size
    allocateStructFields object rest
      (setSlot memory ⟨object.allocation, objectFieldOffset index⟩ (.address storage))

/-- The runtime type of an array of `element` references. System.Array and System.Object are
    left out of its bases, as System.Object is left out of a class's. -/
def referenceArrayType (element : CIL.Extraction.TypeExpr) : RuntimeType :=
  ⟨.array element, []⟩

/-- `newarr` of a class: a fresh array of `length` null references, one 8-byte slot each, charged
    to the heap budget like an instance of that size. A negative CLI length throws
    `OverflowException`. Counts above the CoreCLR ceiling raise the same exception as `newArray`. -/
def newReferenceArray (memory : Memory) (element : CIL.Extraction.TypeExpr)
    (value : CIL.Value) : ExecutionResult (Reference × Memory) := do
  let length ← match value with
    | .i32 bits => pure bits.toInt
    | .i64 bits => pure bits.toInt
    | _ => .error .invalidState
  if length < 0 then .error (.thrown .overflow) else
  if length.toNat > maxArrayLength then
    .error (.thrown (oversizedArrayException length.toNat)) else
  allocateObject memory (referenceArrayType element) (objectFieldSlot * length.toNat)

end CIL.Safety
