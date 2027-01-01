import CIL.Safety.SnapshotMemory
import CIL.Safety.SpanViews
import CIL.Safety.ArrayViews
import CIL.Safety.NativeMethodTables
import CIL.Semantics
import CIL.Resolution

/-!
# Checked memory instructions

The values, faults and memory instructions of the checked interpreter
(`CIL/Safety/Execution.lean`). A `Value` keeps managed references and spans apart from
integers, and every failure is an `ExecutionFault`. `instruction` and `memoryInstruction`
give loads, stores, typed copies, fields, lanes, blocks and spans their meaning over the
allocation-aware `Memory`, so every byte moved passes its form and access checks.
Multi-byte numbers are little-endian.
-/

namespace CIL.Safety

/-- The cells before and after a reserved span field retain their initialization flags. -/
abbrev HolderBytes := List (BitVec 8 × Bool) × List (BitVec 8 × Bool)

/-- A value on the checked evaluation stack: a scalar, a managed reference, or a span (a
    reference and its element count). References are not integers, so code cannot turn a
    number into an address. -/
inductive Value where
  | scalar (value : CIL.Value)
  | reference (value : ManagedReference)
  | span (reference : ManagedReference) (length : Nat)
  /-- A typed primitive buffer view, including whether writes through it are permitted. -/
  | bufferSpan (view : SpanView)
  /-- A single span travels separately from the snapshots of the surrounding bytes. -/
  | holder (bytes : HolderBytes) (view : SpanView)
  /-- A supplied primitive array; its length is immutable and does not grant byte authority. -/
  | array (view : ArrayView)
  /-- A reference obtained through a readonly view. Loads and field reads go through it, field
      addresses keep the restriction, and stores through it fail. -/
  | readOnlyReference (reference : ManagedReference)
  /-- Callable identities cannot be forged by arithmetic or byte reinterpretation. -/
  | methodPointer (pointer : CIL.MethodPointer)
  /-- An immutable supplied table retains the provenance of every entry. -/
  | methodTable (table : CIL.MethodTable)
  /-- A class instance reference: null or offset 0 of an object allocation. It has no byte
      position, so arithmetic, byte loads and byref operations never accept it. -/
  | object (reference : ManagedReference)
  /-- The runtime handle loaded by `ldtoken` with a type operand. -/
  | typeHandle (type : CIL.Extraction.TypeExpr)
  /-- A `System.Type` obtained from a checked metadata type handle. -/
  | runtimeType (type : CIL.Extraction.TypeExpr)
  /-- The address of span local `slot` of the running frame, as `ldloca` or `ldarga` takes it.
      Only a call reads the slot through it, when it passes the home; it never leaves the frame. -/
  | spanHome (slot : Nat)
  deriving DecidableEq, Repr

/-- Why the checked interpreter stopped. -/
inductive ExecutionFault where
  /-- Checked arithmetic failed, for example by dividing by zero or overflowing. -/
  | arithmetic (fault : CIL.ArithmeticFault)
  /-- An access of `width` bytes through `reference` broke the memory rule `rule`. -/
  | memory (rule : Fault) (reference : ManagedReference) (width : Nat)
  /-- An ill-typed stack, a missing argument, local or method, or another malformed state. -/
  | invalidState
  /-- An operation the model rejects rather than gives a meaning, such as observing
      unspecified vector bits or an overlapping block copy. -/
  | unsupported (description : String)
  /-- The method raised the CLR exception named `exception`. -/
  | thrown (exception : ExceptionType)
  /-- The method raised an object of class `identity`, outside `ExceptionType`, whose lineage
      includes `System.Exception`, such as an exception class an extracted assembly declares. -/
  | thrownClass (identity : CIL.Extraction.TypeExpr)
  /-- `run` ran out of fuel before the method returned. -/
  | fuelExhausted
  /-- Dynamic stack demand exceeded the caller-supplied per-activation quota.
      This model resource failure is not an automatically established CLR exception. -/
  | stackAllocationFailure (requested available : Nat)
  /-- An object of `requested` bytes exceeded the `available` caller-supplied heap budget.
      Like stack exhaustion, this model resource failure is not a CLR exception. -/
  | allocationFailure (requested available : Nat)
  deriving DecidableEq, Repr

/-- The exact exception named by an outcome contract, either a known runtime exception or
    the scoped runtime class of a user-defined exception. -/
inductive ExceptionIdentity where
  | runtime (exception : ExceptionType)
  | declared (identity : CIL.Extraction.TypeExpr)
  deriving DecidableEq, Repr

/-- The fault that witnesses an explicit throw of a contract's exception. -/
def ExceptionIdentity.fault : ExceptionIdentity → ExecutionFault
  | .runtime exception => .thrown exception
  | .declared identity => .thrownClass identity

/-- A known runtime exception witnesses a throw of its runtime type. -/
@[simp] theorem ExceptionIdentity.fault_runtime (exception : ExceptionType) :
    (ExceptionIdentity.runtime exception).fault = .thrown exception := rfl
#print axioms ExceptionIdentity.fault_runtime

/-- A declared exception witnesses a throw of its scoped class. -/
@[simp] theorem ExceptionIdentity.fault_declared (identity : CIL.Extraction.TypeExpr) :
    (ExceptionIdentity.declared identity).fault = .thrownClass identity := rfl
#print axioms ExceptionIdentity.fault_declared

/-- Exhausting the interpreter's fuel never witnesses a raise. -/
@[simp] theorem ExceptionIdentity.fault_ne_fuelExhausted (exception : ExceptionIdentity) :
    exception.fault ≠ .fuelExhausted := by
  cases exception <;> simp
#print axioms ExceptionIdentity.fault_ne_fuelExhausted

/-- An invalid state never witnesses a raise, even when the caller chose the exception. -/
@[simp] theorem ExecutionFault.invalidState_ne_raise (exception : ExceptionIdentity) :
    ExecutionFault.invalidState ≠ exception.fault := by
  cases exception <;> simp
#print axioms ExecutionFault.invalidState_ne_raise

/-- An operation outside the model never witnesses a raise. -/
@[simp] theorem ExecutionFault.unsupported_ne_raise (description : String)
    (exception : ExceptionIdentity) :
    ExecutionFault.unsupported description ≠ exception.fault := by
  cases exception <;> simp
#print axioms ExecutionFault.unsupported_ne_raise

/-- A checked result: a value, or the fault that stopped execution. -/
abbrev ExecutionResult := Except ExecutionFault

/-- A checked memory operation transforms the evaluation stack and memory together. -/
abbrev MemoryStep := List Value -> Memory -> ExecutionResult (Prod Memory (List Value))

/-- Whether a stack value has bits that must not be observed; only a scalar can. -/
def Value.hasUnspecified : Value → Bool
  | .scalar value => value.hasUnspecified
  | _ => false

/-- Whether a stack value is a span local's home, which names a slot of the running frame. -/
def Value.isHome : Value → Bool
  | .spanHome _ => true
  | _ => false

/-- Whether any of the top `count` stack entries has unspecified bits. -/
def unspecifiedOperands (count : Nat) (stack : List Value) : Bool :=
  (stack.take count).any Value.hasUnspecified

/-- Operands an op observes or exposes across a method boundary; `step` rejects the op when
    any of them has unspecified bits. A call counts none, since the arm of its link checks. -/
def observerCount : CIL.Instruction → Nat
  -- Arithmetic and comparisons
  | .div | .div_un | .rem | .rem_un | .add_ovf | .add_ovf_un | .sub_ovf
  | .sub_ovf_un | .mul_ovf | .mul_ovf_un => 2
  | .conv_ovf _ | .conv_ovf_un _ | .neg | .not | .conv_i1 | .conv_i2 | .conv_u2
  | .conv_i8 | .conv_i4 | .conv_u1 | .conv_u4 | .conv_u8 | .conv_u | .conv_i | .localloc
  | .newarr _ => 1
  | .add | .sub | .mul | .and | .or | .xor | .shl | .shr | .shr_un
  | .clt | .clt_un | .cgt | .cgt_un | .ceq | .bgt _ | .ble _ | .ble_un _
  | .blt_un _ | .bge_un _ | .bgt_un _ | .bge _ | .blt _ | .beq _ | .bne_un _ => 2
  | .brfalse _ | .brtrue _ | .switch _ | .castclass _ | .isinst _ => 1
  | .ldfld _ | .ldflda _ => 1
  | .stfld _ => 2
  -- Memory and fields
  | .ldind _ | .initobj _ => 1
  | .ldobj type => if Extraction.spanLocal type then 0 else 1
  | .stind _ | .cpobj _ | .stobj _ => 2
  | .ldlen => 1
  | .ldelem _ | .ldelem_ref | .ldelem_any _ | .ldelema .. => 2
  | .stelem _ | .stelem_ref | .stelem_any _ | .cpblk _ | .initblk _ => 3
  | .ldsfld _ | .ldsflda _ | .ldtoken _ => 0
  | .sizeof _ => 0
  | .stsfld _ => 1
  -- Method boundaries
  | .ret => 1
  | .callvirt method => method.argumentCount
  | .newobj constructor => constructor.parameters.length
  | .calli signature _ => signature.parameters.length + 1
  | .ldftn .. => 0
  -- Internal forwarders preserve unspecified bits; stores and intrinsic consumers guard them.
  | .nop | .ldarg _ | .starg _ | .ldarga _ | .ldloc .. | .ldloca _ | .stloc .. | .ldc_i4 _
  | .ldc_i8 _ | .ldnull | .ldstr _ | .newString | .dup | .pop | .br _
  | .throw _ | .leave _ | .endfinally | .unadmitted _ => 0
  -- A linked call checks its method's arguments, and a call's model the operands it observes.
  | .call .. => 0

/-- A memory check as an execution result; a fault is attributed to `reference` and `width`. -/
def checkedAt (reference : ManagedReference) (width : Nat) (result : Checked α) :
    ExecutionResult α :=
  result.mapError fun rule => .memory rule reference width

theorem checkedAt_ok {reference : ManagedReference} {width : Nat} {result : Checked α} {value : α}
    (h : checkedAt reference width result = .ok value) : result = .ok value := by
  cases result <;> simp_all [checkedAt, Except.mapError]

/-- The address behind a managed reference; `null` faults as a null dereference. -/
def referenceAt : ManagedReference → ExecutionResult Reference
  | .null => .error (.memory .nullDereference .null 0)
  | .address reference => .ok reference

-- Constructor equations, so stepping keeps a symbolic `referenceAt` for the caller's fact.
theorem referenceAt_null : referenceAt .null = .error (.memory .nullDereference .null 0) := rfl
theorem referenceAt_address (reference : Reference) :
    referenceAt (.address reference) = .ok reference := rfl

#print axioms referenceAt_null
#print axioms referenceAt_address

/-- The number `bytes` encode, least significant byte first. -/
def byteNumber (bytes : List (BitVec 8)) : Nat :=
  bytes.foldr (fun byte high => byte.toNat + 256 * high) 0

/-- The value a byte snapshot of `shape` denotes: a plain aggregate or vector when every byte
    is initialized, otherwise the snapshot itself. -/
def snapshotValue (shape : CIL.SnapshotShape) (bytes : List (BitVec 8 × Bool)) : CIL.Value :=
  if bytes.all Prod.snd then
    let data := bytes.map Prod.fst
    match shape with
    | .aggregate _ => .aggregate data
    | .vector128 => .v128 (BitVec.ofNat 128 (byteNumber data))
    | .vector256 => .v256 (BitVec.ofNat 256 (byteNumber data))
    | .vector512 => .v512 (BitVec.ofNat 512 (byteNumber data))
  else .snapshot shape bytes

/-- The bytes of `value` as a snapshot of `shape`, all initialized unless `value` is itself a
    snapshot; `none` when the value does not have that shape and width. -/
def valueSnapshot (shape : CIL.SnapshotShape) : CIL.Value → Option (List (BitVec 8 × Bool))
  | .snapshot actual bytes =>
    if actual = shape ∧ bytes.length = shape.width then some bytes else none
  | .aggregate bytes => match shape with
    | .aggregate width => if bytes.length = width then some (bytes.map fun b => (b, true)) else none
    | _ => none
  | .v128 bits =>
    if shape = .vector128 then some ((numberBytes bits.toNat 16).map fun b => (b, true)) else none
  | .v256 bits =>
    if shape = .vector256 then some ((numberBytes bits.toNat 32).map fun b => (b, true)) else none
  | .v512 bits =>
    if shape = .vector512 then some ((numberBytes bits.toNat 64).map fun b => (b, true)) else none
  | _ => none

/-- Reinterprets `value`, which must have shape `source`, as a value of shape `target` with
    the same bytes. Unspecified bits and unequal widths are rejected. -/
def bitcastValue (source target : CIL.SnapshotShape) (value : CIL.Value) :
    ExecutionResult CIL.Value := do
  if value.hasUnspecified then .error (.unsupported "Bitcast observes unspecified vector bits") else
  if source.width != target.width then .error .invalidState else
    let some bytes := valueSnapshot source value | .error .invalidState
    return snapshotValue target bytes

theorem valueSnapshot_length {shape : CIL.SnapshotShape} {value : CIL.Value}
    {bytes : List (BitVec 8 × Bool)} (h : valueSnapshot shape value = some bytes) :
    bytes.length = shape.width := by
  cases value with
  | snapshot actual data =>
    simp only [valueSnapshot] at h
    split at h
    · rename_i condition
      have same := Option.some.inj h
      rw [← same]
      exact condition.2
    · cases h
  | _ =>
    cases shape <;> simp_all [valueSnapshot, numberBytes, CIL.SnapshotShape.width]
    all_goals first
      | (rcases h with ⟨length, rfl⟩; simp [length])
      | (rw [← h]; simp)

/-- Reads `shape.width` bytes through `reference` with their initialization flags, as the value they
    denote; uninitialized bytes stay in a snapshot instead of faulting. -/
def loadSnapshot (memory : Memory) (reference : ManagedReference) (shape : CIL.SnapshotShape) :
    ExecutionResult CIL.Value := do
  let address ← referenceAt reference
  let bytes ← checkedAt reference shape.width (readSnapshot memory address shape.width 1)
  return snapshotValue shape bytes

/-- The alignment of ordinary reference-free accesses: byte offsets are allowed, as in the
    modelled CoreCLR x64/ARM64 normal-memory convention. This is not the portable CLI
    natural-alignment rule; aligned APIs, volatile or atomic operations and device memory are
    outside it, as `docs/SOUNDNESS.md` records. -/
abbrev ordinaryAccessAlignment : Nat := 1

/-- Loads a `width`-byte scalar or vector through `reference`, extending a 1- or 2-byte load
    to i32 with sign when `signed`. A 16-, 32- or 64-byte load of uninitialized bytes yields a
    vector snapshot instead of faulting. -/
def loadValue (memory : Memory) (reference : ManagedReference) (width : Nat)
    (signed : Bool := false) : ExecutionResult CIL.Value := do
  if width = 16 || width = 32 || width = 64 then
    if let .error .uninitialized := dereference memory reference width ordinaryAccessAlignment then
      return ← loadSnapshot memory reference
        (if width = 16 then .vector128 else if width = 32 then .vector256 else .vector512)
  let bytes ← checkedAt reference width
    (dereference memory reference width ordinaryAccessAlignment)
  let number := byteNumber bytes
  match width with
  | 1 =>
    return .i32 (if signed then (BitVec.ofNat 8 number).signExtend 32 else BitVec.ofNat 32 number)
  | 2 =>
    return .i32 (if signed then (BitVec.ofNat 16 number).signExtend 32 else BitVec.ofNat 32 number)
  | 4 => return .i32 (BitVec.ofNat 32 number)
  | 8 => return .i64 (BitVec.ofNat 64 number)
  | 16 => return .v128 (BitVec.ofNat 128 number)
  | 32 => return .v256 (BitVec.ofNat 256 number)
  | 64 => return .v512 (BitVec.ofNat 512 number)
  | _ => .error (.unsupported "Memory value width")

/-- What an unsigned `loadValue` of `width` bytes returns for the decoded `number`; meaningful
    only at a `ScalarWidth`. -/
def numericOfWidth (width number : Nat) : CIL.Value :=
  match width with
  | 1 | 2 | 4 => .i32 (BitVec.ofNat 32 number)
  | 8 => .i64 (BitVec.ofNat 64 number)
  | 16 => .v128 (BitVec.ofNat 128 number)
  | 32 => .v256 (BitVec.ofNat 256 number)
  | _ => .v512 (BitVec.ofNat 512 number)

/-- The widths `loadValue` decodes as one scalar or vector. -/
abbrev ScalarWidth (width : Nat) : Prop :=
  width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 ∨ width = 16 ∨ width = 32 ∨ width = 64

/-- An initialized read at any scalar width decodes its bytes; the vector widths never fall
    back to snapshots. -/
theorem loadValue_of_read {memory : Memory} {reference : Reference} {width : Nat}
    {bytes : List (BitVec 8)}
    (scalar : ScalarWidth width) (loaded : read memory reference width 1 = .ok bytes) :
    loadValue memory (.address reference) width =
      .ok (numericOfWidth width (byteNumber bytes)) := by
  rcases scalar with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [loadValue, dereference, loaded, checkedAt, Except.mapError, numericOfWidth,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

#print axioms loadValue_of_read

/-- What a signed `loadValue` of `width` bytes returns for the decoded `number`: a 1- or 2-byte
    load sign extends to i32, and a wider one loads as unsigned. -/
def signedOfWidth (width number : Nat) : CIL.Value :=
  match width with
  | 1 => .i32 ((BitVec.ofNat 8 number).signExtend 32)
  | 2 => .i32 ((BitVec.ofNat 16 number).signExtend 32)
  | _ => numericOfWidth width number

/-- An initialized signed read at any scalar width decodes its bytes, sign extending at 1 and 2
    bytes. -/
theorem loadValue_signed_of_read {memory : Memory} {reference : Reference} {width : Nat}
    {bytes : List (BitVec 8)}
    (scalar : ScalarWidth width) (loaded : read memory reference width 1 = .ok bytes) :
    loadValue memory (.address reference) width true =
      .ok (signedOfWidth width (byteNumber bytes)) := by
  rcases scalar with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [loadValue, dereference, loaded, checkedAt, Except.mapError, signedOfWidth,
      numericOfWidth, Bind.bind, Except.bind, Pure.pure, Except.pure]

#print axioms loadValue_signed_of_read

/-- Stores an i64 or vector value through `reference`; a vector snapshot of its full width
    keeps its initialization flags. Unspecified bits are unsupported; any other value is
    `invalidState`. -/
def storeValue (memory : Memory) (reference : ManagedReference) (value : CIL.Value) :
    ExecutionResult Memory := do
  if value.hasUnspecified then .error (.unsupported "Store observes unspecified vector bytes") else
  if let .snapshot shape bytes := value then
    if (shape = .vector128 || shape = .vector256 || shape = .vector512) &&
        bytes.length == shape.width then
      let address ← referenceAt reference
      return ← checkedAt reference shape.width
        (writeSnapshot memory address bytes ordinaryAccessAlignment)
    else .error .invalidState
  let (width, number) ← match value with
    | .i64 bits => .ok (8, bits.toNat)
    | .v128 bits => .ok (16, bits.toNat)
    | .v256 bits => .ok (32, bits.toNat)
    | .v512 bits => .ok (64, bits.toNat)
    | _ => .error .invalidState
  let address ← referenceAt reference
  checkedAt reference width
    (write memory address (numberBytes number width) ordinaryAccessAlignment)

/-- A successful byte write is the checked store of its encoded 64-bit word. -/
theorem storeValue_word64_of_write {memory after : Memory} {reference : Reference}
    {word : CIL.W64} (written :
      write memory reference (numberBytes word.toNat 8) 1 = .ok after) :
    storeValue memory (.address reference) (.i64 word) = .ok after := by
  simp only [storeValue, CIL.Value.hasUnspecified, Bool.false_eq_true, ite_false, referenceAt,
    checkedAt, written, Except.mapError, Bind.bind, Except.bind]
#print axioms storeValue_word64_of_write

/-- A successful byte write initializes the complete 128-bit vector value. -/
theorem storeValue_vector128_of_write {memory after : Memory} {reference : Reference}
    {bits : BitVec 128} (written :
      write memory reference (numberBytes bits.toNat 16) 1 = .ok after) :
    storeValue memory (.address reference) (.v128 bits) = .ok after := by
  simp only [storeValue, CIL.Value.hasUnspecified, Bool.false_eq_true, ite_false, referenceAt,
    checkedAt, written, Except.mapError, Bind.bind, Except.bind]
#print axioms storeValue_vector128_of_write

/-- A successful byte write initializes the complete 256-bit vector value. -/
theorem storeValue_vector256_of_write {memory after : Memory} {reference : Reference}
    {bits : BitVec 256} (written :
      write memory reference (numberBytes bits.toNat 32) 1 = .ok after) :
    storeValue memory (.address reference) (.v256 bits) = .ok after := by
  simp only [storeValue, CIL.Value.hasUnspecified, Bool.false_eq_true, ite_false, referenceAt,
    checkedAt, written, Except.mapError, Bind.bind, Except.bind]
#print axioms storeValue_vector256_of_write

/-- A successful byte write initializes the complete 512-bit vector value. -/
theorem storeValue_vector512_of_write {memory after : Memory} {reference : Reference}
    {bits : BitVec 512} (written :
      write memory reference (numberBytes bits.toNat 64) 1 = .ok after) :
    storeValue memory (.address reference) (.v512 bits) = .ok after := by
  simp only [storeValue, CIL.Value.hasUnspecified, Bool.false_eq_true, ite_false, referenceAt,
    checkedAt, written, Except.mapError, Bind.bind, Except.bind]
#print axioms storeValue_vector512_of_write

/-- Read a reference-free value while retaining the initialization mask of snapshots. -/
def loadTransfer (memory : Memory) (reference : ManagedReference) (kind : CIL.TransferKind) :
    ExecutionResult CIL.Value :=
  match kind with
  | .scalar width signed =>
    if width ∈ [1, 2, 4, 8] then loadValue memory reference width signed
    else .error (.unsupported "Scalar transfer width")
  | .snapshot shape => loadSnapshot memory reference shape

/-- Store one typed value through checked authority; shape mismatches are invalid states. -/
def storeTransfer (memory : Memory) (reference : ManagedReference) (kind : CIL.TransferKind)
    (value : CIL.Value) : ExecutionResult Memory := do
  let address ← referenceAt reference
  match kind with
  | .scalar width _ =>
    let bits ← match width, value with
      | 1, .i32 bits | 2, .i32 bits | 4, .i32 bits => .ok bits.toNat
      | 8, .i64 bits => .ok bits.toNat
      | _, _ => .error .invalidState
    checkedAt reference width (write memory address (numberBytes bits width) 1)
  | .snapshot shape =>
    let some bytes := valueSnapshot shape value | .error .invalidState
    checkedAt reference shape.width (writeSnapshot memory address bytes 1)

/-- A failed try-read initializes every byte of its output to zero. -/
def defaultTransfer : CIL.TransferKind → CIL.Value
  | .scalar width _ => if width == 8 then .i64 0 else .i32 0
  | .snapshot shape => snapshotValue shape (List.replicate shape.width (0, true))

/-- `reference` as a stack value, once it forms (a live allocation, a valid offset); `null`
    always forms. -/
def formValue (memory : Memory) (reference : ManagedReference) : ExecutionResult Value := do
  match reference with
  | .null => return .reference .null
  | .address r =>
    let result ← checkedAt reference 0 (form memory r)
    return .reference (.address result)

/-- Checks that an object reference may be held: null, or offset 0 of a live allocation of
    object kind. Any other reference is an ill-typed state, not a runtime exception. -/
def formObject (memory : Memory) (reference : ManagedReference) : ExecutionResult Value :=
  match reference with
  | .null => .ok (.object .null)
  | .address address => do
    let allocation ← checkedAt reference 0 (liveAllocation memory address.allocation)
    match allocation.kind with
    | .object _ => if address.offset = 0 then .ok (.object reference) else .error .invalidState
    | _ => .error .invalidState

/-- The field at `offset` of the object `reference` names, which must be a live object of class
    `owner` or of a class derived from it. A null receiver throws `NullReferenceException`, as
    `ldfld` and `stfld` do. -/
def objectFieldAddress (memory : Memory) (reference : ManagedReference)
    (owner : CIL.Extraction.TypeExpr) (offset : Nat) : ExecutionResult Reference :=
  match reference with
  | .null => .error (.thrown .nullReference)
  | .address address => do
    let allocation ← checkedAt reference 0 (liveAllocation memory address.allocation)
    match allocation.kind with
    | .object type =>
      if address.offset ≠ 0 then .error .invalidState
      else if owner ∉ type.lineage then
        .error (.unsupported "Field owner is not the object's class or a base of it")
      else checkedAt reference 0 (add memory address 1 (BitVec.ofNat 64 offset))
    | _ => .error .invalidState

/-- Two non-null, live references to one allocation, checked without byte access authority. -/
def referencePositions (memory : Memory) (left right : ManagedReference) :
    ExecutionResult (Nat × Nat) := do
  let first ← referenceAt left
  let second ← referenceAt right
  let _ ← checkedAt left 0 (form memory first)
  let _ ← checkedAt right 0 (form memory second)
  if first.allocation != second.allocation then
    .error (.unsupported "Cross-allocation pointer arithmetic")
  else return (first.offset, second.offset)

/-- Pointer differences return the native-width signed byte displacement, with modular bits. -/
def referenceDifference (memory : Memory) (left right : ManagedReference) :
    ExecutionResult CIL.W64 := do
  let (first, second) ← referencePositions memory left right
  return BitVec.ofNat 64 first - BitVec.ofNat 64 second

/-- Array indices use unsigned bounds checks, so negative int32/native values are out of range. -/
def arrayIndex : CIL.Value → Option Nat
  | .i32 bits => some bits.toNat
  | .i64 bits => some bits.toNat
  | _ => none

/-- Array access distinguishes actual CLR null/bounds exceptions from malformed model states. -/
def arrayElement (memory : Memory) (view : ArrayView) (index width : Nat) :
    ExecutionResult Reference := do
  if width != view.elementType.width then .error .invalidState else pure ()
  let _ ← checkedAt view.reference 0 (view.validate memory)
  if view.reference == .null then .error (.thrown .nullReference) else pure ()
  if index < view.length then pure () else .error (.thrown .indexOutOfRange)
  checkedAt view.reference width (view.element memory index)
/-- Span copying snapshots every source byte before writing, including for overlapping views.
    A short destination returns false or throws without reading or modifying either range. -/
def spanCopyInstruction (width : Nat) (tryCopy : Bool) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  let .bufferSpan destination :: .bufferSpan source :: rest := stack | .error .invalidState
  let _ ← checkedAt source.reference 0 (source.validate memory)
  let _ ← checkedAt destination.reference 0 (destination.validate memory)
  if source.width != width || destination.width != width then .error .invalidState else
  if !destination.writable then .error .invalidState else
  if source.length > destination.length then
    if tryCopy then return (memory, .scalar (.i32 0) :: rest)
    else .error (.thrown .argument)
  else
  let values := if tryCopy then .scalar (.i32 1) :: rest else rest
  if source.length == 0 then return (memory, values) else
  let .address sourceAddress := source.reference | .error .invalidState
  let .address target := destination.reference | .error .invalidState
  let count := source.length * width
  let bytes ← checkedAt source.reference count (read memory sourceAddress count 1)
  let result ← checkedAt destination.reference count (writeIndexed memory target bytes 1)
  return (result, values)

/-- Primitive views compare equal when their lengths match and their bytes do, the elements'
    bitwise equality. Unequal lengths return false without reading either range. -/
def spanEqualInstruction (width : Nat) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  let .bufferSpan right :: .bufferSpan left :: rest := stack | .error .invalidState
  let _ ← checkedAt left.reference 0 (left.validate memory)
  let _ ← checkedAt right.reference 0 (right.validate memory)
  if left.width != width || right.width != width then .error .invalidState else
  if left.length != right.length then return (memory, .scalar (.i32 0) :: rest) else
  if left.length == 0 then return (memory, .scalar (.i32 1) :: rest) else
  let .address first := left.reference | .error .invalidState
  let .address second := right.reference | .error .invalidState
  let count := left.length * width
  let leftBytes ← checkedAt left.reference count (read memory first count 1)
  let rightBytes ← checkedAt right.reference count (read memory second count 1)
  return (memory, .scalar (.i32 (if leftBytes == rightBytes then 1 else 0)) :: rest)

/-- The index of the first element other than `value`, or -1 when every element equals it.
    This is the result of `MemoryExtensions.IndexOfAnyExcept`. -/
def indexOfAnyExcept [BEq α] (elements : List α) (value : α) : CIL.W32 :=
  match elements.findIdx? (· != value) with
  | some index => BitVec.ofNat 32 index
  | none => -1

/-- The first `count` elements of `width` bytes each that `bytes` holds, in order. -/
def byteElements (width : Nat) : Nat → List (BitVec 8) → List (List (BitVec 8))
  | 0, _ => []
  | count + 1, bytes => bytes.take width :: byteElements width count (bytes.drop width)

/-- The bytes a span element of `width` bytes holds for the integer operand `value`.
    An element of at most four bytes takes an int32 operand, and one of eight bytes an int64. -/
def searchElement (width : Nat) (value : CIL.Value) : ExecutionResult (List (BitVec 8)) :=
  match width, value with
  | 1, .i32 bits | 2, .i32 bits | 4, .i32 bits => .ok (numberBytes bits.toNat width)
  | 8, .i64 bits => .ok (numberBytes bits.toNat 8)
  | _, _ => .error .invalidState

/-- An operand that gives no element bytes is an invalid state, whatever the memory. -/
theorem searchElement_error {width : Nat} {value : CIL.Value} {fault : ExecutionFault}
    (failed : searchElement width value = .error fault) : fault = .invalidState := by
  unfold searchElement at failed
  split at failed <;> simp_all

#print axioms searchElement_error

/-- `IndexOfAnyExcept` on a span of `width`-byte integers reads every byte with read authority.
    It reads past the first mismatch too. Each element is compared with the operand's low bytes. -/
def spanIndexOfAnyExceptInstruction (width : Nat) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  let .scalar value :: .bufferSpan view :: rest := stack | .error .invalidState
  let _ ← checkedAt view.reference 0 (view.validate memory)
  if view.width != width then .error .invalidState else
  let element ← searchElement width value
  let bytes ← checkedAt view.reference (view.length * width) (view.bytes memory)
  return (memory,
    .scalar (.i32 (indexOfAnyExcept (byteElements width view.length bytes) element)) :: rest)

/-- `Reverse` on a writable byte span leaves a span of at most one byte untouched.
    A longer span is snapshotted whole and written back in reverse order. -/
def spanReverseInstruction (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  let .bufferSpan view :: rest := stack | .error .invalidState
  let _ ← checkedAt view.reference 0 (view.validate memory)
  if view.width != 1 || !view.writable then .error .invalidState else
  if view.length ≤ 1 then return (memory, rest) else
  let .address target := view.reference | .error .invalidState
  let bytes ← checkedAt view.reference view.length (read memory target view.length 1)
  let result ← checkedAt view.reference view.length (writeIndexed memory target bytes.reverse 1)
  return (result, rest)

/-- Aggregate and vector fill operands retain their exact byte width and initialization mask. -/
def fillSnapshot (width : Nat) (value : CIL.Value) : Option (List (BitVec 8 × Bool)) := do
  let shape ← match value with
    | .aggregate _ => some (.aggregate width)
    | .snapshot shape _ => some shape
    | .v128 _ => some .vector128
    | .v256 _ => some .vector256
    | .v512 _ => some .vector512
    | _ => none
  if shape.width != width then none else valueSnapshot shape value

/-- Fill repeats a captured value without observing or initializing its unknown bytes. -/
def SpanView.fillSnapshot (view : SpanView) (memory : Memory)
    (element : List (BitVec 8 × Bool)) : Checked Memory :=
  view.fillWith memory element (fun reference bytes => writeSnapshot memory reference bytes 1)

/-- Whole-span fill and clear retain checked write authority and exact operand shapes. -/
def spanFillInstruction (width : Nat) (clear : Bool) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  match clear, stack with
  | true, .bufferSpan view :: rest =>
    if view.width != width then .error .invalidState else
    return (← checkedAt view.reference (view.length * width)
      (view.fill memory (List.replicate width 0)), rest)
  | false, .scalar value :: .bufferSpan view :: rest =>
    if view.width != width then .error .invalidState else
    let number := match width, value with
      | 1, .i32 bits | 2, .i32 bits | 4, .i32 bits => some bits.toNat
      | 8, .i64 bits => some bits.toNat
      | _, _ => none
    if let some number := number then
      return (← checkedAt view.reference (view.length * width)
        (view.fill memory (numberBytes number width)), rest)
    else
      let some bytes := fillSnapshot width value | .error .invalidState
      return (← checkedAt view.reference (view.length * width)
        (view.fillSnapshot memory bytes), rest)
  | _, _ => .error .invalidState

/-- Array fill delegates to checked span slicing and writes after preserving null semantics. -/
def arrayFillInstruction (element : CIL.ArrayElement) (counted : Bool)
    (stack : List Value) (memory : Memory) : ExecutionResult (Memory × List Value) := do
  let (value, input, rest, range) ← match counted, stack with
    | false, .scalar value :: input :: rest => pure (value, input, rest, none)
    | true, .scalar (.i32 count) :: .scalar (.i32 start) :: .scalar value :: input :: rest =>
      pure (value, input, rest, some (start.toNat, count.toNat))
    | _, _ => .error .invalidState
  match input with
  | .array view =>
    if view.elementType != element then .error .invalidState else do
      let _ ← checkedAt view.reference 0 (view.validate memory)
      if view.reference == .null then .error (.thrown .argumentNull) else do
        let storage ← match range with
          | none => pure view.storage
          | some (start, count) => do
            if start ≤ view.length && count ≤ view.length - start then pure ()
              else .error (.thrown .argumentOutOfRange)
            checkedAt view.reference 0 (view.storage.slice memory start count)
        spanFillInstruction element.width false
          (.scalar value :: .bufferSpan storage :: rest) memory
  | .object .null => .error (.thrown .argumentNull)
  | _ => .error .invalidState

/-- A fixed-width integer in the requested byte order, with the required narrow extension. -/
def endianValue (width : Nat) (signed bigEndian : Bool) (value : CIL.Value) :
    ExecutionResult CIL.Value := do
  match width, value with
  | 2, .i32 bits =>
    let narrow := bits.setWidth 16
    let ordered := if bigEndian then CIL.reverseBytes narrow else narrow
    return .i32 (if signed then ordered.signExtend 32 else ordered.zeroExtend 32)
  | 4, .i32 bits => return .i32 (if bigEndian then CIL.reverseBytes bits else bits)
  | 8, .i64 bits => return .i64 (if bigEndian then CIL.reverseBytes bits else bits)
  | _, _ => .error .invalidState

/-- Fixed-width endian transfers share checked storage and preserve short-buffer behavior. -/
def binaryTransferInstruction (width : Nat) (signed bigEndian read trying : Bool)
    (stack : List Value) (memory : Memory) : ExecutionResult (Memory × List Value) := do
  match read, trying, stack with
  -- Endian transfers share checked byte access and only reorder the fixed-width integer.
  | true, false, .bufferSpan view :: rest =>
    let _ ← checkedAt view.reference 0 (view.validate memory)
    if view.width != 1 then .error .invalidState else
    if view.length < width then .error (.thrown .argumentOutOfRange) else
    let value ← loadTransfer memory view.reference (.scalar width false)
    return (memory, .scalar (← endianValue width signed bigEndian value) :: rest)
  | true, true, .reference destination :: .bufferSpan view :: rest =>
    let _ ← checkedAt view.reference 0 (view.validate memory)
    if view.width != 1 then .error .invalidState else
    let fits := width ≤ view.length
    let value ← if fits then loadTransfer memory view.reference (.scalar width false)
      else .ok (defaultTransfer (.scalar width false))
    let ordered ← endianValue width signed bigEndian value
    let result ← storeTransfer memory destination (.scalar width signed) ordered
    return (result, .scalar (.i32 (if fits then 1 else 0)) :: rest)
  | false, trying, .scalar value :: .bufferSpan view :: rest =>
    let _ ← checkedAt view.reference 0 (view.validate memory)
    if view.width != 1 then .error .invalidState else
    if !view.writable then .error (.memory .unwritable view.reference width) else
    if view.length < width then
      if trying then return (memory, .scalar (.i32 0) :: rest)
      else .error (.thrown .argumentOutOfRange)
    else
      let ordered ← endianValue width false bigEndian value
      let result ← storeTransfer memory view.reference (.scalar width false) ordered
      if trying then return (result, .scalar (.i32 1) :: rest) else return (result, rest)
  | _, _, _ => .error .invalidState

/-- View observations preserve memory and do not inspect stored element bytes. -/
def viewObservationInstruction (observation : CIL.ViewObservation) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) := do
  match observation, stack with
  | .spanEmpty, .bufferSpan view :: rest =>
    let _ ← checkedAt view.reference 0 (view.validate memory)
    return (memory, .scalar (.i32 (if view.length == 0 then 1 else 0)) :: rest)
  | .spanPinnable, .bufferSpan view :: rest =>
    let _ ← checkedAt view.reference 0 (view.validate memory)
    let reference := if view.length == 0 then .null else view.reference
    let formed ← formValue memory reference
    return (memory, (if view.writable then formed
      else .readOnlyReference reference) :: rest)
  | .arrayData, .array view :: rest =>
    let _ ← checkedAt view.reference 0 (view.validate memory)
    if view.reference == .null then .error (.thrown .nullReference) else
    return (memory, (← formValue memory view.reference) :: rest)
  | .arrayData, .object .null :: _ =>
    .error (.thrown .nullReference)
  | _, _ => .error .invalidState

/-- Typed array transfers share the checked snapshot reads and writes used by byref transfers. -/
def arrayTransferInstruction (element : CIL.ArrayElement) (store : Bool)
  (stack : List Value) (memory : Memory) : ExecutionResult (Memory × List Value) := do
  let (value, input) ← if store then match stack with
    | .scalar value :: tail => pure (some value, tail)
    | _ => .error .invalidState
    else pure (none, stack)
  let .scalar index :: array :: rest := input | .error .invalidState
  let some index := arrayIndex index | .error .invalidState
  let view ← match array with
    | .array view => pure view
    | .object .null => .error (.thrown .nullReference)
    | _ => .error .invalidState
  if view.elementType != element then .error .invalidState else pure ()
  let shape ← match element with
    | .aggregate _ size => pure (CIL.SnapshotShape.aggregate size)
    | .vector _ 16 => pure .vector128
    | .vector _ 32 => pure .vector256
    | .vector _ 64 => pure .vector512
    | _ => .error .invalidState
  let reference ← arrayElement memory view index element.width
  match value with
  | none => return (memory, .scalar (← loadTransfer memory (.address reference)
      (.snapshot shape)) :: rest)
  | some value => return (← storeTransfer memory (.address reference) (.snapshot shape) value, rest)

/-- Aligned pointer transfers check alignment without rescanning byte authority. -/
def pointerTransferInstruction (kind : CIL.TransferKind) (alignment : Nat) (store : Bool)
    (stack : List Value) (memory : Memory) : ExecutionResult (Memory × List Value) := do
  match store, stack with
  | false, .reference reference :: rest
  | false, .readOnlyReference reference :: rest =>
    let address ← referenceAt reference
    let _ ← checkedAt reference kind.width (access memory address 0 alignment false)
    return (memory, .scalar (← loadTransfer memory reference kind) :: rest)
  | true, .scalar value :: .reference reference :: rest =>
    let address ← referenceAt reference
    let _ ← checkedAt reference kind.width (access memory address 0 alignment true)
    return (← storeTransfer memory reference kind value, rest)
  | true, _ :: .readOnlyReference reference :: _ =>
    .error (.memory .unwritable reference kind.width)
  | _, _ => .error .invalidState

/-- Displaces a checked reference by `displacement` elements of `size` bytes within its
    allocation; the result passes the lifetime and bounds check but grants no access. -/
def displaceReference (memory : Memory) (reference : ManagedReference) (size : Nat)
    (displacement : Int) : ExecutionResult ManagedReference := do
  let address ← referenceAt reference
  let result ← checkedAt reference 0 (add memory address size (BitVec.ofInt 64 displacement))
  return .address result

/-- Unsafe vector transfers retain allocation, access and lifetime checks.
    Element offsets wrap at native width; readonly stores and mismatched vector widths fail. -/
def vectorUnsafeInstruction (width : CIL.UnsafeVectorWidth) (elementSize : Nat)
    (store offset : Bool) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  match width, store, offset, stack with
  | _, false, false, .reference reference :: rest
  | _, false, false, .readOnlyReference reference :: rest =>
    return (memory, .scalar (← loadValue memory reference width.bytes) :: rest)
  | _, false, true, .scalar (.i64 elements) :: .reference reference :: rest
  | _, false, true, .scalar (.i64 elements) :: .readOnlyReference reference :: rest =>
    let moved ← displaceReference memory reference elementSize (elements.toNat : Int)
    return (memory, .scalar (← loadValue memory moved width.bytes) :: rest)
  | .vector128, true, false, .reference reference :: .scalar (.v128 bits) :: rest =>
    return (← storeValue memory reference (.v128 bits), rest)
  | .vector256, true, false, .reference reference :: .scalar (.v256 bits) :: rest =>
    return (← storeValue memory reference (.v256 bits), rest)
  | .vector64, true, false, .reference reference :: .scalar (.i64 bits) :: rest =>
    return (← storeValue memory reference (.i64 bits), rest)
  | .vector128, true, false, .reference reference ::
      .scalar (.snapshot .vector128 snapshot) :: rest =>
    return (← storeValue memory reference (.snapshot .vector128 snapshot), rest)
  | .vector256, true, false, .reference reference ::
      .scalar (.snapshot .vector256 snapshot) :: rest =>
    return (← storeValue memory reference (.snapshot .vector256 snapshot), rest)
  | .vector128, true, true, .scalar (.i64 elements) ::
      .reference reference :: .scalar (.v128 bits) :: rest =>
    let moved ← displaceReference memory reference elementSize (elements.toNat : Int)
    return (← storeValue memory moved (.v128 bits), rest)
  | .vector256, true, true, .scalar (.i64 elements) ::
      .reference reference :: .scalar (.v256 bits) :: rest =>
    let moved ← displaceReference memory reference elementSize (elements.toNat : Int)
    return (← storeValue memory moved (.v256 bits), rest)
  | .vector64, true, true, .scalar (.i64 elements) ::
      .reference reference :: .scalar (.i64 bits) :: rest =>
    let moved ← displaceReference memory reference elementSize (elements.toNat : Int)
    return (← storeValue memory moved (.i64 bits), rest)
  | .vector128, true, true, .scalar (.i64 elements) :: .reference reference ::
      .scalar (.snapshot .vector128 snapshot) :: rest =>
    let moved ← displaceReference memory reference elementSize (elements.toNat : Int)
    return (← storeValue memory moved (.snapshot .vector128 snapshot), rest)
  | .vector256, true, true, .scalar (.i64 elements) :: .reference reference ::
      .scalar (.snapshot .vector256 snapshot) :: rest =>
    let moved ← displaceReference memory reference elementSize (elements.toNat : Int)
    return (← storeValue memory moved (.snapshot .vector256 snapshot), rest)
  | _, true, false, .readOnlyReference reference :: _ =>
    .error (.memory .unwritable reference width.bytes)
  | _, true, true, .scalar (.i64 elements) :: .readOnlyReference reference :: _ =>
    let moved ← displaceReference memory reference elementSize (elements.toNat : Int)
    .error (.memory .unwritable moved width.bytes)
  | _, _, _, _ => .error .invalidState

/-- Adds a scalar offset to a checked reference while preserving its allocation identity and
    its write capability: a readonly reference yields a readonly result. -/
def referenceAddInstruction (size : Nat) (signed : Bool) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  match stack with
  | .scalar value :: .reference reference :: rest
  | .reference reference :: .scalar value :: rest =>
    let some offset := CIL.offsetValue signed value | .error .invalidState
    return (memory, .reference (← displaceReference memory reference size offset) :: rest)
  | .scalar value :: .readOnlyReference reference :: rest
  | .readOnlyReference reference :: .scalar value :: rest =>
    let some offset := CIL.offsetValue signed value | .error .invalidState
    return (memory, .readOnlyReference (← displaceReference memory reference size offset) :: rest)
  | _ => .error .invalidState

/-- `Math.BigMul` and `Math.DivRem` with an out reference: each pushes its arithmetic result
    and stores one word through the checked reference. A division fault precedes the store. -/
def wideArithmeticInstruction (operation : CIL.MemoryOp) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  match operation, stack with
  | .bigMul64 false, .reference low :: .scalar (.i64 right) :: .scalar (.i64 left) :: rest =>
    return (← storeValue memory low (.i64 (left * right)),
      .scalar (.i64 (CIL.WideMultiply.high64 left right)) :: rest)
  | .bigMul64 true, .reference low :: .scalar (.i64 right) :: .scalar (.i64 left) :: rest =>
    return (← storeValue memory low (.i64 (left * right)),
      .scalar (.i64 (CIL.WideMultiply.signedHigh64 left right)) :: rest)
  | .divRemOut 32,
      .reference destination :: .scalar (.i32 right) :: .scalar (.i32 left) :: rest =>
    match CIL.divRemBits true left right with
    | .error fault => .error (.arithmetic fault)
    | .ok (quotient, remainder) =>
      let address ← referenceAt destination
      return (← checkedAt destination 4
        (write memory address (numberBytes remainder.toNat 4) ordinaryAccessAlignment),
        .scalar (.i32 quotient) :: rest)
  | .divRemOut 64,
      .reference destination :: .scalar (.i64 right) :: .scalar (.i64 left) :: rest =>
    match CIL.divRemBits true left right with
    | .error fault => .error (.arithmetic fault)
    | .ok (quotient, remainder) =>
      let address ← referenceAt destination
      return (← checkedAt destination 8
        (write memory address (numberBytes remainder.toNat 8) ordinaryAccessAlignment),
        .scalar (.i64 quotient) :: rest)
  | _, _ => .error .invalidState

/-- `ldelem` of a numeric value-array element of `width` bytes, extended as `signed` says; a null
    array throws `NullReferenceException` once the index is well formed. -/
def arrayLoad (width : Nat) (signed : Bool) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  match stack with
  | .scalar index :: .array view :: rest =>
    let some index := arrayIndex index | .error .invalidState
    let reference ← arrayElement memory view index width
    let value ← loadValue memory (.address reference) width signed
    return (memory, .scalar value :: rest)
  | .scalar index :: .object .null :: _ =>
    let some _ := arrayIndex index | .error .invalidState
    .error (.thrown .nullReference)
  | _ => .error .invalidState

/-- `stelem` of a numeric value-array element of `width` bytes; a null array throws
    `NullReferenceException` once the index is well formed. -/
def arrayStore (width : Nat) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  match stack with
  | .scalar value :: .scalar index :: .array view :: rest =>
    let some index := arrayIndex index | .error .invalidState
    let reference ← arrayElement memory view index width
    let number ← match width, value with
      | 1, .i32 bits | 2, .i32 bits | 4, .i32 bits => .ok bits.toNat
      | 8, .i64 bits => .ok bits.toNat
      | _, _ => .error .invalidState
    let updated ← checkedAt (.address reference) width
      (write memory reference (numberBytes number width) 1)
    return (updated, rest)
  | .scalar _ :: .scalar index :: .object .null :: _ =>
    let some _ := arrayIndex index | .error .invalidState
    .error (.thrown .nullReference)
  | _ => .error .invalidState

/-- `ldelema` of a value-array element of type `element`: a writable or read-only reference to
    it; a null array throws `NullReferenceException` once the index is well formed. -/
def arrayAddress (element : CIL.ArrayElement) (writable : Bool) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) := do
  match stack with
  | .scalar index :: .array view :: rest =>
    if view.elementType != element then .error .invalidState else pure ()
    let some index := arrayIndex index | .error .invalidState
    let reference ← arrayElement memory view index element.width
    return (memory, (if writable then .reference (.address reference)
      else .readOnlyReference (.address reference)) :: rest)
  | .scalar index :: .object .null :: _ =>
    let some _ := arrayIndex index | .error .invalidState
    .error (.thrown .nullReference)
  | _ => .error .invalidState

/-- Copies from a readable source to a writable, non-overlapping destination at the admitted
    alignment. A zero count touches no memory. -/
def copyBlockBytes (alignment : Nat) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  match stack with
  | .scalar (.i32 count) :: .reference source :: .reference destination :: rest
  | .scalar (.i32 count) :: .readOnlyReference source :: .reference destination :: rest =>
    let width := count.toNat
    if width = 0 then return (memory, rest) else
      let src ← referenceAt source
      let dst ← referenceAt destination
      if src.allocation = dst.allocation && src.offset < dst.offset + width &&
          dst.offset < src.offset + width then
        .error (.unsupported "Overlapping block copy")
      else
        let bytes ← checkedAt source width (read memory src width alignment)
        return (← checkedAt destination width (write memory dst bytes alignment), rest)
  | _ => .error .invalidState

/-- Fills the destination with the low byte of the value. A zero count touches no memory. -/
def initBlockBytes (alignment : Nat) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  match stack with
  | .scalar (.i32 count) :: .scalar (.i32 value) :: .reference destination :: rest =>
    let width := count.toNat
    if width = 0 then return (memory, rest) else
      let dst ← referenceAt destination
      let _ ← checkedAt destination width (access memory dst width alignment true)
      return (← checkedAt destination width
        (write memory dst (List.replicate width (value.setWidth 8)) alignment), rest)
  | _ => .error .invalidState

/-- Reinterprets a span as complete target elements without changing its write permission. -/
def reinterpretSpan (view : SpanView) (targetWidth : Nat) (rest : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  if 0 < targetWidth ∧ targetWidth < 2^64 then pure () else .error .invalidState
  let _ ← checkedAt view.reference 0 (view.validate memory)
  let length := view.length * view.width / targetWidth
  if length < 2^31 then pure () else .error (.thrown .overflow)
  let result : SpanView := { view with width := targetWidth, length }
  let _ ← checkedAt result.reference 0 (result.validate memory)
  return (memory, .bufferSpan result :: rest)

/-- Only the pointer constructor throws. A negative MemoryMarshal length cannot describe
    a checked span extent, so it supplies no evidence about the caller's behavior. -/
def negativeSpanLength : CIL.SpanSource → ExecutionFault
  | .pointer => .thrown .argumentOutOfRange
  | .memoryMarshal => .unsupported "Negative MemoryMarshal span length"

/-- Executes the remaining memory operations after the shared operand guard. -/
def otherMemoryInstruction (operation : CIL.MemoryOp) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  match operation, stack with
  -- Byte-span transfers retain the span extent and the typed value representation.
  | .marshalRead kind false, .bufferSpan view :: rest =>
    let _ ← checkedAt view.reference 0 (view.validate memory)
    if view.width != 1 then .error .invalidState else
    if view.length < kind.width then .error (.thrown .argumentOutOfRange) else
    return (memory, .scalar (← loadTransfer memory view.reference kind) :: rest)
  | .marshalRead kind true, .reference destination :: .bufferSpan view :: rest =>
    let _ ← checkedAt view.reference 0 (view.validate memory)
    if view.width != 1 then .error .invalidState else
    let fits := kind.width ≤ view.length
    let value ← if fits then loadTransfer memory view.reference kind else .ok (defaultTransfer kind)
    let result ← storeTransfer memory destination kind value
    return (result, .scalar (.i32 (if fits then 1 else 0)) :: rest)
  | .marshalWrite kind trying, .reference source :: .bufferSpan view :: rest
  | .marshalWrite kind trying, .readOnlyReference source :: .bufferSpan view :: rest =>
    let _ ← checkedAt view.reference 0 (view.validate memory)
    if view.width != 1 then .error .invalidState else
    if !view.writable then .error (.memory .unwritable view.reference kind.width) else
    if view.length < kind.width then
      if trying then return (memory, .scalar (.i32 0) :: rest)
      else .error (.thrown .argumentOutOfRange)
    else
      let value ← loadTransfer memory source kind
      let result ← storeTransfer memory view.reference kind value
      if trying then return (result, .scalar (.i32 1) :: rest) else return (result, rest)
  | .copyBlock alignment, values => copyBlockBytes alignment values memory
  | .initBlock alignment, values => initBlockBytes alignment values memory
  -- Vector loads and stores
  | .load128, .reference r :: rest | .load128, .readOnlyReference r :: rest =>
    return (memory, .scalar (← loadValue memory r 16) :: rest)
  | .load256, .reference r :: rest | .load256, .readOnlyReference r :: rest =>
    return (memory, .scalar (← loadValue memory r 32) :: rest)
  | .load512, .reference r :: rest | .load512, .readOnlyReference r :: rest =>
    return (memory, .scalar (← loadValue memory r 64) :: rest)
  | .store512, .scalar (.v512 bits) :: .reference r :: rest =>
    return (← storeValue memory r (.v512 bits), rest)
  | .store512, .scalar (.snapshot .vector512 bytes) :: .reference r :: rest =>
    return (← storeValue memory r (.snapshot .vector512 bytes), rest)
  | .store128, .scalar (.v128 bits) :: .reference r :: rest =>
    return (← storeValue memory r (.v128 bits), rest)
  | .store256, .scalar (.v256 bits) :: .reference r :: rest =>
    return (← storeValue memory r (.v256 bits), rest)
  | .store128, .scalar (.snapshot .vector128 bytes) :: .reference r :: rest =>
    return (← storeValue memory r (.snapshot .vector128 bytes), rest)
  | .store256, .scalar (.snapshot .vector256 bytes) :: .reference r :: rest =>
    return (← storeValue memory r (.snapshot .vector256 bytes), rest)
  -- References, pointer arithmetic and bit casts
  | .byteOffset, .reference target :: .reference origin :: rest
  | .byteOffset, .readOnlyReference target :: .reference origin :: rest
  | .byteOffset, .reference target :: .readOnlyReference origin :: rest
  | .byteOffset, .readOnlyReference target :: .readOnlyReference origin :: rest => do
    let offset ← referenceDifference memory target origin
    return (memory, .scalar (.i64 offset) :: rest)
  | .asRef, .reference r :: rest => return (memory, (← formValue memory r) :: rest)
  | .asRef, .readOnlyReference r :: rest => do
    let _ ← formValue memory r
    return (memory, .readOnlyReference r :: rest)
  | .bitcastValue source target, .scalar value :: rest =>
    return (memory, .scalar (← bitcastValue source target value) :: rest)
  | .bitcastByteBool, .scalar (.i32 bits) :: rest =>
    if bits.toNat ≤ 1 then return (memory, .scalar (.i32 bits) :: rest)
    else .error (.unsupported "Noncanonical Boolean representation")
  | .bitcastByteBool, .scalar (.i8 bits) :: rest =>
    if bits.toNat ≤ 1 then return (memory, .scalar (.i32 (bits.zeroExtend 32)) :: rest)
    else .error (.unsupported "Noncanonical Boolean representation")
  -- Arrays retain the supplied length; reads and writes use checked element storage.
  | .arraySpan element writable .whole, .array array :: rest =>
    if array.elementType != element then .error .invalidState else pure ()
    let view : SpanView := ⟨array.reference, array.length, element.width, writable⟩
    let _ ← checkedAt view.reference 0 (view.validate memory)
    return (memory, .bufferSpan view :: rest)
  | .arraySpan element writable .fromStart,
      .scalar (.i32 start) :: .array array :: rest =>
    if array.elementType != element then .error .invalidState else pure ()
    let view : SpanView := ⟨array.reference, array.length, element.width, writable⟩
    let _ ← checkedAt view.reference 0 (view.validate memory)
    if start.toNat ≤ view.length then pure ()
      else .error (.thrown .argumentOutOfRange)
    let sliced ← checkedAt view.reference 0 (view.slice memory start.toNat
      (view.length - start.toNat))
    return (memory, .bufferSpan sliced :: rest)
  | .arraySpan element writable .counted,
      .scalar (.i32 length) :: .scalar (.i32 start) :: .array array :: rest =>
    if array.elementType != element then .error .invalidState else pure ()
    let view : SpanView := ⟨array.reference, array.length, element.width, writable⟩
    let _ ← checkedAt view.reference 0 (view.validate memory)
    if start.toNat ≤ view.length && length.toNat ≤ view.length - start.toNat then pure ()
      else .error (.thrown .argumentOutOfRange)
    let sliced ← checkedAt view.reference 0 (view.slice memory start.toNat length.toNat)
    return (memory, .bufferSpan sliced :: rest)
  | .arraySpan element writable .whole, .object .null :: rest =>
    let view : SpanView := ⟨.null, 0, element.width, writable⟩
    let _ ← checkedAt view.reference 0 (view.validate memory)
    return (memory, .bufferSpan view :: rest)
  | .arraySpan element writable .fromStart, .scalar (.i32 start) :: .object .null :: rest =>
    if start == 0 then pure () else .error (.thrown .argumentOutOfRange)
    let view : SpanView := ⟨.null, 0, element.width, writable⟩
    let _ ← checkedAt view.reference 0 (view.validate memory)
    return (memory, .bufferSpan view :: rest)
  | .arraySpan element writable .counted,
      .scalar (.i32 length) :: .scalar (.i32 start) :: .object .null :: rest =>
    if start == 0 && length == 0 then pure ()
      else .error (.thrown .argumentOutOfRange)
    let view : SpanView := ⟨.null, 0, element.width, writable⟩
    let _ ← checkedAt view.reference 0 (view.validate memory)
    return (memory, .bufferSpan view :: rest)
  -- Spans
  | .spanEmpty width writable, rest =>
    let view : SpanView := ⟨.null, 0, width, writable⟩
    let _ ← checkedAt .null 0 (view.validate memory)
    return (memory, .bufferSpan view :: rest)
  | .spanReinterpret sourceWidth targetWidth writable, .bufferSpan view :: rest =>
    if view.width != sourceWidth || view.writable != writable then .error .invalidState
    else reinterpretSpan view targetWidth rest memory
  | .spanReinterpret sourceWidth targetWidth false, .span reference length :: rest =>
    reinterpretSpan ⟨reference, length, sourceWidth, false⟩ targetWidth rest memory
  | .spanFromReference source width writable,
      .scalar (.i32 length) :: .reference reference :: rest =>
    if length.toInt < 0 then .error (negativeSpanLength source) else pure ()
    let view : SpanView := ⟨reference, length.toNat, width, writable⟩
    let _ ← checkedAt reference (length.toNat * width) (view.validate memory)
    return (memory, .bufferSpan view :: rest)
  | .spanFromReference source width false,
      .scalar (.i32 length) :: .readOnlyReference reference :: rest =>
    if length.toInt < 0 then .error (negativeSpanLength source) else pure ()
    let view : SpanView := ⟨reference, length.toNat, width, false⟩
    let _ ← checkedAt reference (length.toNat * width) (view.validate memory)
    return (memory, .bufferSpan view :: rest)
  | .spanReadOnly, .bufferSpan view :: rest =>
    let _ ← checkedAt view.reference 0 (view.validate memory)
    return (memory, .bufferSpan view.asReadOnly :: rest)
  | .spanSlice width writable true,
      .scalar (.i32 length) :: .scalar (.i32 start) :: .bufferSpan view :: rest =>
    if view.width == width && view.writable == writable then pure () else .error .invalidState
    if start.toNat ≤ view.length && length.toNat ≤ view.length - start.toNat then pure ()
      else .error (.thrown .argumentOutOfRange)
    let sliced ← checkedAt view.reference 0 (view.slice memory start.toNat length.toNat)
    return (memory, .bufferSpan sliced :: rest)
  | .spanSlice width writable false, .scalar (.i32 start) :: .bufferSpan view :: rest =>
    if view.width == width && view.writable == writable then pure () else .error .invalidState
    if start.toNat ≤ view.length then pure ()
      else .error (.thrown .argumentOutOfRange)
    let sliced ← checkedAt view.reference 0 (view.slice memory start.toNat (view.length - start.toNat))
    return (memory, .bufferSpan sliced :: rest)
  | .spanItem width, .scalar (.i32 index) :: .bufferSpan view :: rest =>
    if width == view.width then pure () else .error .invalidState
    if index.toNat < view.length then pure ()
      else .error (.thrown .indexOutOfRange)
    let reference ← checkedAt view.reference width (view.element memory index.toNat)
    return (memory, (if view.writable then .reference (.address reference)
      else .readOnlyReference (.address reference)) :: rest)
  | .spanLength, .bufferSpan view :: rest =>
    let _ ← checkedAt view.reference 0 (view.validate memory)
    return (memory, .scalar (.i32 (BitVec.ofNat 32 view.length)) :: rest)
  | .spanReference, .span r _ :: rest =>
    return (memory, (← formValue memory r) :: rest)
  -- Unlike `GetPinnableReference`, an empty view still yields its own reference, never null.
  -- A readonly view grants only a readonly reference, though .NET types the result `ref T`.
  | .spanReference, .bufferSpan view :: rest =>
    let _ ← checkedAt view.reference 0 (view.validate memory)
    let formed ← formValue memory view.reference
    return (memory, (if view.writable then formed
      else .readOnlyReference view.reference) :: rest)
  -- Unsigned comparison: a negative index is out of range, as in `ReadOnlySpan<T>.this[int]`.
  | .spanItem width, .scalar (.i32 index) :: .span r length :: rest =>
    if index.toNat < length then
      let address ← referenceAt r
      let result ← checkedAt r 0 (add memory address width (BitVec.ofNat 64 index.toNat))
      return (memory, .reference (.address result) :: rest)
    else .error (.thrown .indexOutOfRange)
  | .spanLength, .span _ length :: rest =>
    return (memory, .scalar (.i32 (BitVec.ofNat 32 length)) :: rest)
  -- Null references
  | .nullRef, _ => return (memory, .reference .null :: stack)
  -- A pure comparison: no access, so a live, expired or end reference all answer false.
  | .isNullRef, .reference r :: rest | .isNullRef, .readOnlyReference r :: rest =>
    return (memory, .scalar (.i32 (match r with | .null => 1 | .address _ => 0)) :: rest)
  | _, _ => .error .invalidState

/-- Constructs a one-element view over checked existing storage without reading its bytes. -/
def singleSpanInstruction (width : Nat) (writable : Bool) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) := do
  match writable, stack with
  | _, .reference reference :: rest =>
    let view : SpanView := ⟨reference, 1, width, writable⟩
    let _ ← checkedAt reference width (view.validate memory)
    return (memory, .bufferSpan view :: rest)
  | false, .readOnlyReference reference :: rest =>
    let view : SpanView := ⟨reference, 1, width, false⟩
    let _ ← checkedAt reference width (view.validate memory)
    return (memory, .bufferSpan view :: rest)
  | _, _ => .error .invalidState

/-- The object reference the reference field at `field` holds. The field's slot must be
    readable, and the reference must still form, so a load never pushes a dangling one. -/
def loadSlot (memory : Memory) (field : Reference) : ExecutionResult Value := do
  let _ ← checkedAt (.address field) objectFieldSlot
    (access memory field objectFieldSlot ordinaryAccessAlignment false)
  formObject memory (memory.slots field.allocation field.offset)

/-- Stores `value` into the reference field at `field`. The field's slot must be writable and
    `value` must form, so a field only ever holds null or a live object. -/
def storeSlot (memory : Memory) (field : Reference) (value : ManagedReference) :
    ExecutionResult Memory := do
  let _ ← checkedAt (.address field) objectFieldSlot
    (access memory field objectFieldSlot ordinaryAccessAlignment true)
  let _ ← formObject memory value
  return setSlot memory field value

/-- The array of class references `array` names: its origin, element class and length, one
    element per slot. A null array throws `NullReferenceException`, as `ldlen`, `ldelem.ref` and
    `stelem.ref` do; a reference to anything but such an array is an ill-typed state. -/
def referenceArrayOf (memory : Memory) (array : ManagedReference) :
    ExecutionResult (Reference × CIL.Extraction.TypeExpr × Nat) :=
  match array with
  | .null => .error (.thrown .nullReference)
  | .address address => do
    let allocation ← checkedAt array 0 (liveAllocation memory address.allocation)
    match allocation.kind with
    | .object ⟨.array element, []⟩ =>
      if address.offset = 0 then
        .ok (address, element, allocation.layout.size / objectFieldSlot)
      else .error .invalidState
    | _ => .error .invalidState

/-- The slot of element `index` of `array` and the array's element class. An index at or past
    the length throws `IndexOutOfRangeException`, after the null check. -/
def referenceArraySlot (memory : Memory) (array : ManagedReference) (index : Nat) :
    ExecutionResult (Reference × CIL.Extraction.TypeExpr) := do
  let (origin, element, length) ← referenceArrayOf memory array
  if index < length then return (⟨origin.allocation, objectFieldSlot * index⟩, element)
  else .error (.thrown .indexOutOfRange)

/-- The covariance check of `stelem.ref` storing `value` into an array of class `element`. Null
    is always storable; an instance of an admitted class is storable exactly when `element` is in
    its lineage, which lists every base up to `System.Object`, and otherwise the store throws
    `ArrayTypeMismatchException`. Any other value is outside the model, never an exception. -/
def storableIn (memory : Memory) (element : CIL.Extraction.TypeExpr) (value : ManagedReference) :
    ExecutionResult Unit :=
  match value with
  | .null => .ok ()
  | .address address => do
    let allocation ← checkedAt value 0 (liveAllocation memory address.allocation)
    match allocation.kind with
    | .object type =>
      match type.identity, element with
      | .object .., .object .. =>
        if element ∈ type.lineage then .ok ()
        else .error (.thrown .arrayTypeMismatch)
      | _, _ => .error (.unsupported "Array store outside the admitted classes")
    | _ => .error .invalidState

/-- The value array a value-array field holds, from the reference `held` in its slot: null, or
    the whole live array of `element` starting at offset 0 of the allocation `held` names, its
    length the allocation's size over the element width. A slot holding anything else is an
    ill-typed state. -/
def arrayOfSlot (memory : Memory) (held : ManagedReference) (element : CIL.ArrayElement) :
    ExecutionResult Value :=
  match held with
  | .null => do
    let view : ArrayView := ⟨.null, 0, element⟩
    let _ ← checkedAt held 0 (view.validate memory)
    return .array view
  | .address address => do
    let allocation ← checkedAt held 0 (liveAllocation memory address.allocation)
    if allocation.kind = .managedHeap ∧ address.offset = 0 ∧ 0 < element.width ∧
        allocation.layout.size % element.width = 0 then
      let view : ArrayView := ⟨held, allocation.layout.size / element.width, element⟩
      let _ ← checkedAt held 0 (view.validate memory)
      return .array view
    else .error .invalidState

/-- Loads the value array the value-array field at `field` holds. -/
def loadArraySlot (memory : Memory) (field : Reference) (element : CIL.ArrayElement) :
    ExecutionResult Value := do
  let _ ← checkedAt (.address field) objectFieldSlot
    (access memory field objectFieldSlot ordinaryAccessAlignment false)
  arrayOfSlot memory (memory.slots field.allocation field.offset) element

/-- The reference a value-array field keeps for the array `view`: null for a null array, and
    otherwise its origin, which must start a whole live array of `element`. A view of anything
    else is an ill-typed state. -/
def arraySlotValue (memory : Memory) (view : ArrayView) (element : CIL.ArrayElement) :
    ExecutionResult ManagedReference :=
  match view.reference with
  | .null => .ok .null
  | .address address => do
    let allocation ← checkedAt view.reference 0 (liveAllocation memory address.allocation)
    if allocation.kind = .managedHeap ∧ address.offset = 0 ∧ view.elementType = element ∧
        view.length * element.width = allocation.layout.size then .ok (.address address)
    else .error .invalidState

/-- Stores the array `view` into the value-array field at `field`, whose slot must be writable;
    the slot keeps the array's origin. -/
def storeArraySlot (memory : Memory) (field : Reference) (view : ArrayView)
    (element : CIL.ArrayElement) : ExecutionResult Memory := do
  let _ ← checkedAt (.address field) objectFieldSlot
    (access memory field objectFieldSlot ordinaryAccessAlignment true)
  let held ← arraySlotValue memory view element
  return setSlot memory field held

/-- `ldlen` of a method table: its entry count; a table without entries throws
    `NullReferenceException`. -/
def methodTableLength (table : CIL.MethodTable) : ExecutionResult CIL.Value := do
  let some targets := table.targets | .error (.thrown .nullReference)
  if targets.size >= 2^31 then .error .invalidState else pure ()
  return .i64 (BitVec.ofNat 64 targets.size)

/-- `ldelem` of a method table: the pointer at `index`, read from the native backing when the
    table has one; a table without entries throws before an index outside them. -/
def methodTableElement (table : CIL.MethodTable) (index : CIL.Value) (memory : Memory) :
    ExecutionResult CIL.MethodPointer := do
  let some index := arrayIndex index | .error .invalidState
  let some targets := table.targets | .error (.thrown .nullReference)
  if targets.size >= 2^31 then .error .invalidState else pure ()
  let some target := targets[index]? | .error (.thrown .indexOutOfRange)
  match table.backing with
  | some backing =>
    let selected := { table with backing := some { backing with
      byteOffset := nativeMethodWidth * index } }
    checkedAt .null nativeMethodWidth (loadNativeTable selected memory)
  | none => return ⟨table.signature, some target⟩

/-- `ldlen`, `ldelem`, `stelem`, `ldelem.ref` and `stelem.ref` on a value array or an
    array of class references; `ldlen` and `ldelem.i` of a managed handler table read the
    table. A null array throws `NullReferenceException` after a well-formed index; any other
    operand is an ill-typed state. -/
def elementInstruction (op : CIL.Instruction) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) :=
  -- Arms of one opcode differ in a stack constructor, so a renamed stack selects the same arm.
  match op, stack with
  -- Lengths: a value array's view is validated before its null check.
  | .ldlen, .array view :: rest => do
    let _ ← checkedAt view.reference 0 (view.validate memory)
    if view.reference == .null then .error (.thrown .nullReference) else
      return (memory, .scalar (.i64 (BitVec.ofNat 64 view.length)) :: rest)
  | .ldlen, .object array :: rest => do
    let (_, _, length) ← referenceArrayOf memory array
    return (memory, .scalar (.i64 (BitVec.ofNat 64 length)) :: rest)
  | .ldlen, .methodTable table :: rest => do
    return (memory, .scalar (← methodTableLength table) :: rest)
  -- Numeric elements.
  | .ldelem .i, .scalar index :: .methodTable table :: rest => do
    return (memory, .methodPointer (← methodTableElement table index memory) :: rest)
  | .ldelem kind, .scalar _ :: .array _ :: _ | .ldelem kind, .scalar _ :: .object .null :: _ =>
    arrayLoad kind.width kind.signed stack memory
  | .stelem kind, .scalar _ :: .scalar _ :: .array _ :: _
  | .stelem kind, .scalar _ :: .scalar _ :: .object .null :: _ =>
    arrayStore kind.width stack memory
  -- Class reference elements: the index, then the null array, then the bounds are checked.
  | .ldelem_ref, .scalar index :: .object array :: rest => do
    let some index := arrayIndex index | .error .invalidState
    let (slot, _) ← referenceArraySlot memory array index
    return (memory, (← loadSlot memory slot) :: rest)
  | .stelem_ref, .object value :: .scalar index :: .object array :: rest => do
    let some index := arrayIndex index | .error .invalidState
    let (slot, element) ← referenceArraySlot memory array index
    let _ ← storableIn memory element value
    return (← storeSlot memory slot value, rest)
  | _, _ => .error .invalidState

/-- Typed `ldelem` (`store` false) or `stelem` (`store` true) of an element of `shape`: a
    struct or vector element by checked snapshot, any other value element by its width and sign,
    or with `ldelem` the entry of a managed handler table of the shape's signature, a null table
    throwing `NullReferenceException`. Class and unsupported shapes and table stores fault. -/
def typedElementInstruction (shape : ElementShape) (store : Bool) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) :=
  match shape, store, stack with
  | .value element, store, _ =>
    if element.composite then arrayTransferInstruction element store stack memory
    else if store then arrayStore element.width stack memory
    else arrayLoad element.width element.signed stack memory
  | .method signature, false, .scalar index :: .methodTable table :: rest => do
    if table.signature != signature then .error .invalidState else pure ()
    return (memory, .methodPointer (← methodTableElement table index memory) :: rest)
  | .method _, false, .scalar _ :: .object .null :: _ => .error (.thrown .nullReference)
  | .unsupported reason, _, _ => .error (.unsupported reason)
  | _, _, _ => .error .invalidState

/-- `ldelema` of an element of `shape`: the reference `arrayAddress` gives for a value
    element, read-only when `readOnly`. Class, method-table and unsupported shapes fault. -/
def elementAddressInstruction (shape : ElementShape) (readOnly : Bool) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) :=
  match shape with
  | .value element => arrayAddress element (!readOnly) stack memory
  | .unsupported reason => .error (.unsupported reason)
  | _ => .error .invalidState

/-- `ldfld` of a class instance field whose slot at model offset `offset` holds `slot`: the
    receiver gives way to the word, object reference or array reference the slot keeps. A null
    receiver throws `NullReferenceException` and a receiver of another class lineage faults. -/
def classFieldLoad (owner : CIL.Extraction.TypeExpr) (offset : Nat) (slot : CIL.ClassSlot)
    (stack : List Value) (memory : Memory) : ExecutionResult (Memory × List Value) := do
  match slot, stack with
  | .word width signed, .object reference :: rest =>
    if width ∉ [1, 2, 4, 8] then .error (.unsupported "Object field width") else
    let address ← objectFieldAddress memory reference owner offset
    return (memory, .scalar (← loadValue memory (.address address) width signed) :: rest)
  | .reference, .object reference :: rest =>
    let address ← objectFieldAddress memory reference owner offset
    return (memory, (← loadSlot memory address) :: rest)
  | .array element, .object reference :: rest =>
    let address ← objectFieldAddress memory reference owner offset
    return (memory, (← loadArraySlot memory address element) :: rest)
  | _, _ => .error .invalidState

/-- `stfld` of a class instance field whose slot at model offset `offset` holds `slot`: the
    value on top of the stack, an integer of the slot's width, an object or an array of the
    slot's element, replaces what the receiver below it keeps there. An `int32` into an 8-byte
    slot or an `int64` into a narrower one is an invalid state, which no admitted method reaches:
    the scalar check requires the field's stack kind for a stored integer. -/
def classFieldStore (owner : CIL.Extraction.TypeExpr) (offset : Nat) (slot : CIL.ClassSlot)
    (stack : List Value) (memory : Memory) : ExecutionResult (Memory × List Value) := do
  match slot, stack with
  | .word width _, .scalar value :: .object reference :: rest =>
    let address ← objectFieldAddress memory reference owner offset
    let number ← match width, value with
      | 1, .i32 bits | 2, .i32 bits | 4, .i32 bits => .ok bits.toNat
      | 8, .i64 bits => .ok bits.toNat
      | _, _ => .error .invalidState
    return (← checkedAt (.address address) width
      (write memory address (numberBytes number width) ordinaryAccessAlignment), rest)
  | .reference, .object value :: .object reference :: rest =>
    let address ← objectFieldAddress memory reference owner offset
    return (← storeSlot memory address value, rest)
  | .array element, .array view :: .object reference :: rest =>
    let address ← objectFieldAddress memory reference owner offset
    return (← storeArraySlot memory address view element, rest)
  | _, _ => .error .invalidState

/-- The object the caller bound to the literal `text`, which must be a live object. An unbound
    text is unsupported rather than null, since a literal is never null. -/
def literalObject (memory : Memory) (text : String) : ExecutionResult Value := do
  let some reference := memory.literals.lookup text |
    .error (.unsupported "String literal is not bound by the caller")
  formObject memory (.address reference)

/-- `ldstr text` pushes the literal's bound object and leaves memory unchanged. -/
def stringLiteralInstruction (text : String) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  return (memory, (← literalObject memory text) :: stack)

/-- `ArgumentNullException.ThrowIfNull(argument, paramName)`: a null argument throws
    `ArgumentNullException` and any other object passes, as in .NET 11. The parameter name on top
    of the stack is popped unread. Memory is unchanged. -/
def throwIfNullInstruction (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) :=
  match stack with
  | .object _ :: .object .null :: _ => .error (.thrown .argumentNull)
  | .object _ :: .object (.address _) :: rest => .ok (memory, rest)
  | _ => .error .invalidState

/-- An `ArgumentOutOfRangeException` guard of a `width`-bit value against zero: throws when
    `guard` holds of the value and otherwise pops it with the parameter name, which is never read.
    Memory is unchanged. -/
def zeroGuardInstruction (guard : ZeroGuard) (width : Nat) (signed : Bool)
    (stack : List Value) (memory : Memory) : ExecutionResult (Memory × List Value) :=
  match stack with
  | .object _ :: .scalar value :: rest =>
    match guardOperand width signed value with
    | some number =>
      match guard.throws number with
      | true => .error (.thrown .argumentOutOfRange)
      | false => .ok (memory, rest)
    | none => .error .invalidState
  | _ => .error .invalidState

/-- An `ArgumentOutOfRangeException` guard comparing a `width`-bit value with the bound above it
    on the stack: throws when `guard` holds and otherwise pops both with the parameter name, which
    is never read. Memory is unchanged. -/
def comparisonGuardInstruction (guard : ComparisonGuard) (width : Nat) (signed : Bool)
    (stack : List Value) (memory : Memory) : ExecutionResult (Memory × List Value) :=
  match stack with
  | .object _ :: .scalar other :: .scalar value :: rest =>
    match guardOperand width signed value, guardOperand width signed other with
    | some number, some bound =>
      match guard.throws number bound with
      | true => .error (.thrown .argumentOutOfRange)
      | false => .ok (memory, rest)
    | _, _ => .error .invalidState
  | _ => .error .invalidState

/-- `CompareTo` on the `width`-bit integer behind `receiver` with the argument `other`, as
    `compareToResult` states it. The receiver is read with the checks of `ldind`. -/
def primitiveCompareValue (width : Nat) (signed : Bool) (memory : Memory)
    (receiver : ManagedReference) (other : CIL.Value) : ExecutionResult CIL.W32 := do
  let value ← loadValue memory receiver (width / 8) signed
  match guardOperand width signed value, guardOperand width signed other with
  | some number, some bound => return BitVec.ofInt 32 (compareToResult width number bound)
  | _, _ => .error .invalidState

/-- `CompareTo` on a primitive integer pops its argument and the receiver reference and pushes
    the `int` result. Memory is unchanged. -/
def primitiveCompareInstruction (width : Nat) (signed : Bool) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) := do
  match stack with
  | .scalar other :: .reference receiver :: rest
  | .scalar other :: .readOnlyReference receiver :: rest =>
    let result ← primitiveCompareValue width signed memory receiver other
    return (memory, .scalar (.i32 result) :: rest)
  | _ => .error .invalidState

/-- The value of a `Nullable<T>` behind `receiver`: the `width`-byte field after `hasValue` and
    its padding, read with the checks of `ldind`. -/
def nullableField (width : Nat) (signed : Bool) (memory : Memory) (receiver : ManagedReference) :
    ExecutionResult CIL.Value := do
  let field ← displaceReference memory receiver width 1
  loadValue memory field width signed

/-- The bytes of a `Nullable<T>` constructed by `newobj`: `hasValue` set, `padding`, then the
    value. -/
def nullableBytes (width : Nat) (padding : List (BitVec 8)) (number : Nat) : List (BitVec 8) :=
  1#8 :: padding ++ numberBytes number width

/-- A `width`-byte `T` as the stack holds it once returned. -/
def nullableNumber (width : Nat) (number : Int) : CIL.Value :=
  if width = 8 then .i64 (BitVec.ofInt 64 number) else .i32 (BitVec.ofInt 32 number)

/-- A member of a `Nullable<T>` whose `T` is `width` bytes wide; see `CIL.NullableOperation`.
    Reads take the receiver by reference, as the compiler passes it. -/
def nullableInstruction (operation : CIL.NullableOperation) (width : Nat) (signed : Bool)
    (stack : List Value) (memory : Memory) : ExecutionResult (Memory × List Value) := do
  match operation, stack with
  | .hasValue, .reference receiver :: rest
  | .hasValue, .readOnlyReference receiver :: rest =>
    return (memory, .scalar (← loadValue memory receiver 1) :: rest)
  | .value, .reference receiver :: rest
  | .value, .readOnlyReference receiver :: rest =>
    let flag ← loadValue memory receiver 1
    if flag = .i32 0 then .error (.thrown .invalidOperation) else
      return (memory, .scalar (← nullableField width signed memory receiver) :: rest)
  | .valueOrDefault, .reference receiver :: rest
  | .valueOrDefault, .readOnlyReference receiver :: rest =>
    return (memory, .scalar (← nullableField width signed memory receiver) :: rest)
  | .valueOr, .scalar fallback :: .reference receiver :: rest
  | .valueOr, .scalar fallback :: .readOnlyReference receiver :: rest =>
    let some number := guardOperand (8 * width) signed fallback | .error .invalidState
    let flag ← loadValue memory receiver 1
    if flag = .i32 0 then return (memory, .scalar (nullableNumber width number) :: rest) else
      return (memory, .scalar (← nullableField width signed memory receiver) :: rest)
  -- The constructor writes both fields and keeps the padding between them, initialized or not.
  | .construct, .scalar argument :: .reference receiver :: rest =>
    let some number := guardOperand (8 * width) false argument | .error .invalidState
    let address ← referenceAt receiver
    let head ← checkedAt receiver width
      (readSnapshot memory address width ordinaryAccessAlignment)
    let bytes := (1#8, true) :: head.drop 1 ++
      (numberBytes number.toNat width).map fun byte => (byte, true)
    return (← checkedAt receiver bytes.length
      (writeSnapshot memory address bytes ordinaryAccessAlignment), rest)
  | .create, .scalar argument :: rest =>
    let some number := guardOperand (8 * width) false argument | .error .invalidState
    let bytes := nullableBytes width (List.replicate (width - 1) 0) number.toNat
    return (memory, .scalar (.aggregate bytes) :: rest)
  | _, _ => .error .invalidState

/-- CoreCLR's `CreateSpan<T>` throws unless the field data is aligned to `sizeof(T)`, so a typed
    span needs `width` to divide the allocation's guaranteed alignment. -/
def staticSpanAligned (allocation : Allocation) (width : Nat) : Bool :=
  0 < width && allocation.layout.alignment % width == 0

/-- Spans over extracted static data. A byte span from a pointer must lie in a live immutable
    static allocation, or be empty over null; a typed span covers a whole static field whose
    alignment its element width divides. Memory is never changed. -/
def staticSpanInstruction (operation : CIL.MemoryOp) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  match operation, stack with
  | .spanCreate, .scalar (.i32 length) :: .reference (.address reference) :: rest =>
    if length.toInt < 0 then .error .invalidState else pure ()
    let allocation ← checkedAt (.address reference) length.toNat
      (liveAllocation memory reference.allocation)
    if allocation.kind == .immutableStatic then pure () else
      .error (.unsupported "Span pointer constructor outside extracted static data")
    let _ ← formValue memory (.address reference)
    if reference.offset + length.toNat ≤ allocation.layout.size then pure () else
      .error (.memory .outsideAllocation (.address reference) length.toNat)
    return (memory, .span (.address reference) length.toNat :: rest)
  | .createSpan width, .reference (.address reference) :: rest =>
    let allocation ← checkedAt (.address reference) 0
      (liveAllocation memory reference.allocation)
    if allocation.kind == .immutableStatic && reference.offset == 0 && 0 < width &&
        allocation.layout.size % width == 0 then
      if staticSpanAligned allocation width then
        return (memory, .span (.address reference) (allocation.layout.size / width) :: rest)
      else .error (.unsupported "Typed span element width does not divide the field alignment")
    else .error (.unsupported "Typed span outside a whole extracted static field")
  | .spanCreate, .scalar (.i32 length) :: .reference .null :: rest =>
    if length == 0 then return (memory, .span .null 0 :: rest)
    else .error (.memory .nullDereference .null length.toNat)
  | _, _ => .error .invalidState

/-- Runs a `.memory` operation on the stack (top first), giving the new memory and stack.
    Operands with unspecified bits are rejected first. The span constructors over static storage
    run in `staticSpanInstruction`; any other operand shape is `invalidState`. -/
def memoryInstruction (operation : CIL.MemoryOp) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  if unspecifiedOperands operation.argumentCount stack then
    .error (.unsupported "Memory operation observes unspecified vector bits")
  else
  match operation with
  | .add size signed => referenceAddInstruction size signed stack memory
  | .pointerTransfer kind alignment store =>
    pointerTransferInstruction kind alignment store stack memory
  | .vectorUnsafe width elementSize store offset =>
    vectorUnsafeInstruction width elementSize store offset stack memory
  | .binaryRead width signed bigEndian trying =>
    binaryTransferInstruction width signed bigEndian true trying stack memory
  | .binaryWrite width bigEndian trying =>
    binaryTransferInstruction width false bigEndian false trying stack memory
  | .spanSingleReference width writable => singleSpanInstruction width writable stack memory
  | .observeView observation => viewObservationInstruction observation stack memory
  | .spanCopy width tryCopy => spanCopyInstruction width tryCopy stack memory
  | .spanEqual width => spanEqualInstruction width stack memory
  | .spanFill width clear => spanFillInstruction width clear stack memory
  | .spanIndexOfAnyExcept width => spanIndexOfAnyExceptInstruction width stack memory
  | .spanReverse => spanReverseInstruction stack memory
  | .arrayFill element counted => arrayFillInstruction element counted stack memory
  | .bigMul64 _ | .divRemOut _ => wideArithmeticInstruction operation stack memory
  | .spanCreate | .createSpan _ => staticSpanInstruction operation stack memory
  | .throwIfNull => throwIfNullInstruction stack memory
  | .zeroGuard guard width signed => zeroGuardInstruction guard width signed stack memory
  | .comparisonGuard guard width signed =>
    comparisonGuardInstruction guard width signed stack memory
  | .primitiveCompare width signed => primitiveCompareInstruction width signed stack memory
  | .nullable operation width signed => nullableInstruction operation width signed stack memory
  | _ => otherMemoryInstruction operation stack memory

/-- The external copy helper performs the same checked transfer as `cpblk`. -/
theorem blockInstruction_copy (alignment : Nat) (stack : List Value) (memory : Memory) :
    memoryInstruction (.copyBlock alignment) stack memory =
      (if unspecifiedOperands 3 stack then .error (.unsupported "Memory operation observes unspecified vector bits")
       else copyBlockBytes alignment stack memory) := by rfl
#print axioms blockInstruction_copy

/-- The external initialization helper performs the same checked transfer as `initblk`. -/
theorem blockInstruction_init (alignment : Nat) (stack : List Value) (memory : Memory) :
    memoryInstruction (.initBlock alignment) stack memory =
      (if unspecifiedOperands 3 stack then .error (.unsupported "Memory operation observes unspecified vector bits")
       else initBlockBytes alignment stack memory) := by rfl
#print axioms blockInstruction_init

/-- Copies initialized bytes between writable-reference stack operands without partial overlap. -/
def copyInitializedBytes (size : Nat) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  match stack with
  | .reference source :: .reference destination :: rest =>
    let src ← referenceAt source
    let dst ← referenceAt destination
    if src.allocation = dst.allocation && src.offset != dst.offset &&
        src.offset < dst.offset + size && dst.offset < src.offset + size then
      .error (.unsupported "Partially overlapping typed copy")
    else
      let bytes ← checkedAt source size (read memory src size ordinaryAccessAlignment)
      return (← checkedAt destination size (write memory dst bytes ordinaryAccessAlignment), rest)
  | _ => .error (.unsupported "Not a memory instruction")

/-- Writes initialized zeros through the reference on top of the stack. -/
def initializeBytes (size : Nat) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  match stack with
  | .reference r :: rest =>
    let address ← referenceAt r
    return (← checkedAt r size
      (write memory address (List.replicate size 0) ordinaryAccessAlignment), rest)
  | _ => .error (.unsupported "Not a memory instruction")

/-- Form a struct field address at its checked offset, preserving the receiver's writability.
    A null receiver faults before pointer arithmetic. -/
def structFieldAddress (offset : Nat) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  if unspecifiedOperands 1 stack then
    .error (.unsupported "Instruction observes unspecified vector bits") else
  match stack with
  | .reference (.address reference) :: rest =>
    let address ← checkedAt (.address reference) 0 (add memory reference 1 (BitVec.ofNat 64 offset))
    return (memory, .reference (.address address) :: rest)
  | .readOnlyReference (.address reference) :: rest =>
    let address ← checkedAt (.address reference) 0 (add memory reference 1 (BitVec.ofNat 64 offset))
    return (memory, .readOnlyReference (.address address) :: rest)
  | .reference .null :: _ | .readOnlyReference .null :: _ =>
    .error (.memory .nullDereference .null 0)
  | _ => .error (.unsupported "Not a memory instruction")

/-- Read the nested field of a struct value, snapshot or reference at the checked offset.
    A copy preserves the initialization flags of padding bytes. -/
def loadAggregateField (offset size : Nat) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  if unspecifiedOperands 1 stack then
    .error (.unsupported "Instruction observes unspecified vector bits") else
  match stack with
  | .scalar (.aggregate bytes) :: rest =>
    if offset + size > bytes.length then .error .invalidState else
      return (memory, .scalar (.aggregate ((bytes.drop offset).take size)) :: rest)
  | .scalar (.snapshot (.aggregate total) bytes) :: rest =>
    if bytes.length != total || offset + size > total then .error .invalidState else
      return (memory, .scalar (snapshotValue (.aggregate size) ((bytes.drop offset).take size)) :: rest)
  | .reference reference :: rest
  | .readOnlyReference reference :: rest =>
    let r ← referenceAt reference
    let address ← checkedAt (.address r) 0 (add memory r 1 (BitVec.ofNat 64 offset))
    -- The aggregate snapshot preserves the initialization flags of padding bytes.
    if let .error .uninitialized := read memory address size ordinaryAccessAlignment then
      return (memory, .scalar (← loadSnapshot memory (.address address) (.aggregate size)) :: rest)
    let bytes ← checkedAt (.address address) size (read memory address size ordinaryAccessAlignment)
    return (memory, .scalar (.aggregate bytes) :: rest)
  | _ => .error (.unsupported "Not a memory instruction")

/-- Write a nested struct or snapshot at the checked field displacement.
    The copied bytes retain their initialization flags and the receiver must be writable. -/
def storeAggregateField (offset size : Nat) (stack : List Value) (m : Memory) :
    ExecutionResult (Memory × List Value) := do
  if unspecifiedOperands 2 stack then
    .error (.unsupported "Instruction observes unspecified vector bits") else
  match stack with
  | .scalar (.aggregate bytes) :: .reference reference :: rest =>
    if bytes.length != size then .error .invalidState else
      let r ← referenceAt reference
      let address ← checkedAt (.address r) 0 (add m r 1 (BitVec.ofNat 64 offset))
      return (← checkedAt (.address address) size
        (write m address bytes ordinaryAccessAlignment), rest)
  | .scalar (.snapshot (.aggregate width) bytes) :: .reference reference :: rest =>
    if bytes.length != size || width != size then .error .invalidState else
      let r ← referenceAt reference
      let address ← checkedAt (.address r) 0 (add m r 1 (BitVec.ofNat 64 offset))
      return (← checkedAt (.address address) size
        (writeSnapshot m address bytes ordinaryAccessAlignment), rest)
  | _ :: .readOnlyReference r :: _ =>
    .error (.memory .unwritable r size)
  | _ => .error (.unsupported "Not a memory instruction")

/-- The start of the `size`-byte struct allocation the struct-typed class field at `field`
    holds. The slot must be readable and hold offset 0 of a live heap allocation of that size;
    a null slot is a field `newobj` gave no storage, which the model does not describe, and
    anything else is an ill-typed state. -/
def fieldStorage (memory : Memory) (field : Reference) (size : Nat) :
    ExecutionResult Reference := do
  let _ ← checkedAt (.address field) objectFieldSlot
    (access memory field objectFieldSlot ordinaryAccessAlignment false)
  let .address storage := memory.slots field.allocation field.offset
    | .error (.unsupported "Struct-typed class field without storage")
  let allocation ← checkedAt (.address storage) 0 (liveAllocation memory storage.allocation)
  if allocation.kind = .managedHeap ∧ storage.offset = 0 ∧ allocation.layout.size = size then
    checkedAt (.address storage) 0 (form memory storage)
  else .error .invalidState

/-- `ldfld` of a `size`-byte struct-typed class field at model offset `offset`: the receiver
    gives way to a copy of the field's own allocation. -/
def classStructLoad (owner : CIL.Extraction.TypeExpr) (offset size : Nat) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) := do
  let .object reference :: rest := stack | .error .invalidState
  let address ← objectFieldAddress memory reference owner offset
  let storage ← fieldStorage memory address size
  loadAggregateField 0 size (.reference (.address storage) :: rest) memory

/-- `stfld` of a `size`-byte struct-typed class field at model offset `offset`: the struct on
    top of the stack overwrites the field's own allocation. -/
def classStructStore (owner : CIL.Extraction.TypeExpr) (offset size : Nat) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) := do
  let value :: .object reference :: rest := stack | .error .invalidState
  let address ← objectFieldAddress memory reference owner offset
  let storage ← fieldStorage memory address size
  storeAggregateField 0 size (value :: .reference (.address storage) :: rest) memory

/-- `ldflda` of a `size`-byte struct-typed class field at model offset `offset`: a writable
    reference to the start of the field's own allocation, so its bounds are the field's. -/
def classStructAddress (owner : CIL.Extraction.TypeExpr) (offset size : Nat) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) := do
  let .object reference :: rest := stack | .error .invalidState
  let address ← objectFieldAddress memory reference owner offset
  let storage ← fieldStorage memory address size
  return (memory, .reference (.address storage) :: rest)

/-- Apply a scalar, aggregate or vector transfer to its evaluated stack operands. Callers
    check observation of unspecified operands before executing the transfer. -/
def transferValues (kind : TransferKind) (store : Bool) (stack : List Value) (m : Memory) :
    ExecutionResult (Memory × List Value) := do
  match kind, store, stack with
  | .scalar width signed, false, .reference r :: rest
  | .scalar width signed, false, .readOnlyReference r :: rest =>
    if width = 1 || width = 2 || width = 4 || width = 8 then
      return (m, .scalar (← loadValue m r width signed) :: rest)
    else .error (.unsupported "Scalar memory width")
  | .scalar width _, true, .scalar value :: .reference r :: rest =>
    let number ← match width, value with
      | 1, .i32 bits | 2, .i32 bits | 4, .i32 bits => .ok bits.toNat
      | 8, .i64 bits => .ok bits.toNat
      | _, _ => .error .invalidState
    let address ← referenceAt r
    return (← checkedAt r width
      (write m address (numberBytes number width) ordinaryAccessAlignment), rest)
  | .scalar width _, true, _ :: .readOnlyReference r :: _ =>
    .error (.memory .unwritable r width)
  | .snapshot (.aggregate size), false, .reference r :: rest | .snapshot (.aggregate size), false, .readOnlyReference r :: rest =>
    if let .error .uninitialized := dereference m r size ordinaryAccessAlignment then
      return (m, .scalar (← loadSnapshot m r (.aggregate size)) :: rest)
    let bytes ← checkedAt r size (dereference m r size ordinaryAccessAlignment)
    return (m, .scalar (.aggregate bytes) :: rest)
  | .snapshot (.aggregate size), true, .scalar (.aggregate bytes) :: .reference r :: rest =>
    if bytes.length != size then .error .invalidState else
      let address ← referenceAt r
      return (← checkedAt r size (write m address bytes ordinaryAccessAlignment), rest)
  | .snapshot (.aggregate size), true, .scalar (.snapshot (.aggregate width) bytes) :: .reference r :: rest =>
    if bytes.length != size || width != size then .error .invalidState else
      let address ← referenceAt r
      return (← checkedAt r size (writeSnapshot m address bytes ordinaryAccessAlignment), rest)
  | .snapshot .vector128, false, _ => memoryInstruction .load128 stack m
  | .snapshot .vector128, true, _ => memoryInstruction .store128 stack m
  | .snapshot .vector256, false, _ => memoryInstruction .load256 stack m
  | .snapshot .vector256, true, _ => memoryInstruction .store256 stack m
  | .snapshot .vector512, false, _ => memoryInstruction .load512 stack m
  | .snapshot .vector512, true, _ => memoryInstruction .store512 stack m
  | _, _, _ => .error (.unsupported "Not a memory instruction")

/-- A typed transfer observes the reference and, for a store, its value. -/
def observedTransfer (kind : TransferKind) (store : Bool) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) :=
  if unspecifiedOperands (if store then 2 else 1) stack then
    .error (.unsupported "Instruction observes unspecified vector bits")
  else transferValues kind store stack memory

/-- Reads a primitive or vector struct field at its checked offset from a value or reference. -/
def loadValueField (offset width : Nat) (signed : Bool) (stack : List Value) (m : Memory) :
    ExecutionResult (Memory × List Value) := do
  if unspecifiedOperands 1 stack then
    .error (.unsupported "Instruction observes unspecified vector bits") else
  match stack with
  | .scalar (.aggregate bytes) :: rest =>
    if offset + width > bytes.length then .error .invalidState else
      let number := byteNumber ((bytes.drop offset).take width)
      let value ← match width with
        | 1 => .ok (.i32 (if signed then (BitVec.ofNat 8 number).signExtend 32
            else BitVec.ofNat 32 number))
        | 2 => .ok (.i32 (if signed then (BitVec.ofNat 16 number).signExtend 32
            else BitVec.ofNat 32 number))
        | 4 => .ok (.i32 (BitVec.ofNat 32 number))
        | 8 => .ok (.i64 (BitVec.ofNat 64 number))
        | 16 => .ok (.v128 (BitVec.ofNat 128 number))
        | 32 => .ok (.v256 (BitVec.ofNat 256 number))
        | _ => .error (.unsupported "Aggregate field width")
      return (m, .scalar value :: rest)
  | .scalar (.snapshot (.aggregate size) bytes) :: rest =>
    if bytes.length != size || offset + width > size then .error .invalidState else
      if width = 16 || width = 32 then
        let value ← bitcastValue (.aggregate width) (if width = 16 then .vector128 else .vector256)
          (.snapshot (.aggregate width) ((bytes.drop offset).take width))
        return (m, .scalar value :: rest)
      -- A scalar field is read only when its own bytes are initialized; padding need not be.
      else if ((bytes.drop offset).take width).all Prod.snd then
        let number := byteNumber (((bytes.drop offset).take width).map Prod.fst)
        let value ← match width with
          | 1 => .ok (.i32 (if signed then (BitVec.ofNat 8 number).signExtend 32
              else BitVec.ofNat 32 number))
          | 2 => .ok (.i32 (if signed then (BitVec.ofNat 16 number).signExtend 32
              else BitVec.ofNat 32 number))
          | 4 => .ok (.i32 (BitVec.ofNat 32 number))
          | 8 => .ok (.i64 (BitVec.ofNat 64 number))
          | _ => .error (.unsupported "Snapshot field width")
        return (m, .scalar value :: rest)
      else .error (.unsupported "Uninitialized snapshot field")
  | .reference (.address r) :: rest
  | .readOnlyReference (.address r) :: rest =>
    let address ← checkedAt (.address r) 0 (add m r 1 (BitVec.ofNat 64 offset))
    return (m, .scalar (← loadValue m (.address address) width signed) :: rest)
  | .reference .null :: _ | .readOnlyReference .null :: _ =>
    .error (.memory .nullDereference .null 0)
  | _ => .error (.unsupported "Not a memory instruction")

/-- Writes a primitive or vector struct field at its checked offset through a writable reference. -/
def storeValueField (offset width : Nat) (stack : List Value) (m : Memory) :
    ExecutionResult (Memory × List Value) := do
  if unspecifiedOperands 2 stack then
    .error (.unsupported "Instruction observes unspecified vector bits") else
  match width, stack with
  | 16, .scalar value :: .reference (.address r) :: rest =>
    let some bytes := valueSnapshot .vector128 value | .error .invalidState
    let address ← checkedAt (.address r) 0 (add m r 1 (BitVec.ofNat 64 offset))
    return (← checkedAt (.address address) 16
      (writeSnapshot m address bytes ordinaryAccessAlignment), rest)
  | 32, .scalar value :: .reference (.address r) :: rest =>
    let some bytes := valueSnapshot .vector256 value | .error .invalidState
    let address ← checkedAt (.address r) 0 (add m r 1 (BitVec.ofNat 64 offset))
    return (← checkedAt (.address address) 32
      (writeSnapshot m address bytes ordinaryAccessAlignment), rest)
  | width, .scalar value :: .reference (.address r) :: rest =>
    let number ← match width, value with
      | 1, .i32 bits => .ok bits.toNat
      | 2, .i32 bits => .ok bits.toNat
      | 4, .i32 bits => .ok bits.toNat
      | 8, .i64 bits => .ok bits.toNat
      | _, _ => .error .invalidState
    let address ← checkedAt (.address r) 0 (add m r 1 (BitVec.ofNat 64 offset))
    return (← checkedAt (.address address) width
      (write m address (numberBytes number width) ordinaryAccessAlignment), rest)
  -- Field stores need write permission, however the backing allocation may be written.
  | width, _ :: .readOnlyReference r :: _ => .error (.memory .unwritable r width)
  | _, .scalar _ :: .reference .null :: _ => .error (.memory .nullDereference .null 0)
  | _, _ => .error (.unsupported "Not a memory instruction")

/-- Runs loads, stores, vector lanes, constants and stack shuffles on the stack and memory. `step` falls back to it for ops with
    neither their own arm nor a value-only meaning; a `.memory` op goes to `memoryInstruction`
    without static-field metadata, and any other op is unsupported here. -/
def instruction (op : CIL.Instruction) (stack : List Value) (m : Memory) :
    ExecutionResult (Memory × List Value) := do
  if unspecifiedOperands (observerCount op) stack then
    .error (.unsupported "Instruction observes unspecified vector bits") else
  match op, stack with
  -- Memory operations and constants
  | .ldc_i4 bits, _ => return (m, .scalar (.i32 bits) :: stack)
  | .ldc_i8 bits, _ => return (m, .scalar (.i64 bits) :: stack)
  | .ldnull, _ => return (m, .object .null :: stack)
  -- Indirect integer loads and stores; a native load from a method table reads its entry.
  | .ldind .i, .methodTable table :: rest =>
    let pointer ← checkedAt .null nativeMethodWidth (loadNativeTable table m)
    return (m, .methodPointer pointer :: rest)
  | .ldind kind, .reference r :: rest | .ldind kind, .readOnlyReference r :: rest =>
    return (m, .scalar (← loadValue m r kind.width kind.signed) :: rest)
  | .stind .i8, .scalar (.i64 bits) :: .reference r :: rest
  | .stind .i, .scalar (.i64 bits) :: .reference r :: rest =>
    return (← storeValue m r (.i64 bits), rest)
  -- An eight-byte store takes an i64, never the bytes of an i32.
  | .stind .i8, .scalar (.i32 _) :: .reference _ :: _
  | .stind .i, .scalar (.i32 _) :: .reference _ :: _ => .error .invalidState
  | .stind kind, .scalar (.i32 bits) :: .reference r :: rest =>
    let address ← referenceAt r
    return (← checkedAt r kind.width
      (write m address (numberBytes bits.toNat kind.width) ordinaryAccessAlignment), rest)
  | .stind kind, _ :: .readOnlyReference r :: _ => .error (.memory .unwritable r kind.width)
  -- Array lengths and elements, and the two reads of a managed handler table.
  | .ldlen, _ | .ldelem _, _ | .ldelem_ref, _ | .stelem _, _ | .stelem_ref, _ =>
    elementInstruction op stack m
  -- References and stack shuffles
  | .dup, value :: rest => return (m, value :: value :: rest)
  | .pop, _ :: rest => return (m, rest)
  | _, _ => .error (.unsupported "Not a memory instruction")

/-- Every instruction that `instruction` executes continues at the next pc. -/
theorem instruction_continues {op : CIL.Instruction} {stack : List Value} {memory : Memory}
    {result : Memory × List Value} (ran : instruction op stack memory = .ok result) :
    op.continues = true := by
  unfold instruction at ran
  split at ran
  · cases ran
  · split at ran <;> first | rfl | cases ran

#print axioms instruction_continues

/-- Runs `ops` in order with `instruction`, stopping at the first fault. For straight-line
    examples only: it has no branches, calls or frames, which `run` handles. -/
def instructions (ops : List CIL.Instruction) (stack : List Value) (m : Memory) :
    ExecutionResult (Memory × List Value) := do
  match ops with
  | [] => return (m, stack)
  | op :: rest =>
    let (memory, values) ← instruction op stack m
    instructions rest values memory

/-- An execution fault with the method index and pc where it happened. -/
structure LocatedFault where
  method : Nat
  instruction : Nat
  fault : ExecutionFault
  deriving DecidableEq, Repr

/-- `instruction`, with a fault located at `method` and `pc`. -/
def instructionAt (method pc : Nat) (op : CIL.Instruction) (stack : List Value) (memory : Memory) :
    Except LocatedFault (Memory × List Value) :=
  (instruction op stack memory).mapError fun fault => ⟨method, pc, fault⟩

end CIL.Safety
