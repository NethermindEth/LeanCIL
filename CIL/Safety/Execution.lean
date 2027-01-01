import CIL.Safety.Frames
import CIL.Safety.StackAllocation
import CIL.Safety.ArrayAllocation
import CIL.Safety.StaticMemory
import CIL.Safety.ReferenceObservations
import CIL.Safety.HeapObjects
import CIL.Safety.Strings
import CIL.Safety.ArrayPool
import CIL.Safety.Collections
import CIL.Safety.ArrayResults
import CIL.Safety.NativeMethodTables
import CIL.Safety.NullAccess
import CIL.Resolution
import CIL.RuntimeModel
import CIL.Extraction.RuntimeModels

/-!
# Checked interpreter

The interpreter that safety proofs reason about. It runs over allocation-aware memory and
checked values, and it reports why it stopped: every fault is an `ExecutionFault` located at a
method and pc instead of `none`. Value-only instructions are delegated to `CIL.step` through
`pureArity`, so the two interpreters cannot disagree on arithmetic. Locals have only the meaning
given here, through the kinds of their slots. `runModel` runs a runtime model through the same
named functions as the instructions emitted for its call.
-/

namespace CIL.Safety

/-- A successful bind succeeded at its first computation. -/
theorem except_bind_ok {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

#print axioms except_bind_ok

@[simp] theorem ok_bind_eq (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

/-- A failed bind failed either at its first computation or in its continuation. -/
theorem except_bind_error {x : Except ε α} {f : α → Except ε β} {e : ε}
    (h : (x >>= f) = .error e) : x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error _ => cases h; exact Or.inl rfl
  | ok a => exact Or.inr ⟨a, rfl, h⟩

#print axioms except_bind_error

@[simp] theorem error_bind_eq (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = .error e := rfl

/-- Whether a value has a well-formed numeric representation; a snapshot must hold
    exactly as many bytes as its shape. -/
def numericValue : CIL.Value → Bool
  | .snapshot shape bytes => bytes.length == shape.width
  | .aggregate _ | .i8 _ | .i32 _ | .i64 _ | .v128 _ | .v128Low64 _ | .v256 _ | .v512 _ => true
  | _ => false

theorem numericValue_snapshotValue (shape : CIL.SnapshotShape) (bytes : List (BitVec 8 × Bool))
    (length : bytes.length = shape.width) : numericValue (snapshotValue shape bytes) = true := by
  unfold snapshotValue
  split
  · cases shape <;> rfl
  · simp [numericValue, length]

/-- A slice of a snapshot's bytes that lies within them is a well-formed value of its width. -/
theorem numericValue_snapshotSlice {bytes : List (BitVec 8 × Bool)} {offset size total : Nat}
    (within : ¬(bytes.length != total || decide (offset + size > total)) = true) :
    numericValue (snapshotValue (.aggregate size) ((bytes.drop offset).take size)) = true := by
  apply numericValue_snapshotValue
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Decidable.not_not]
    at within
  simp only [List.length_take, List.length_drop, CIL.SnapshotShape.width]
  omega
#print axioms numericValue_snapshotSlice

theorem loadSnapshot_numeric {m : Memory} {r : ManagedReference} {shape : CIL.SnapshotShape}
    {value : CIL.Value} (h : loadSnapshot m r shape = .ok value) : numericValue value = true := by
  unfold loadSnapshot at h
  cases hr : referenceAt r <;> simp only [hr, Bind.bind, Except.bind] at h
  · cases h
  · rename_i address
    cases hb : checkedAt r shape.width (readSnapshot m address shape.width 1) <;>
      simp only [hb, Pure.pure, Except.pure] at h
    · cases h
    · cases h
      exact numericValue_snapshotValue _ _ (readSnapshot_length (checkedAt_ok hb))

theorem bitcastValue_numeric {source target : CIL.SnapshotShape} {input value : CIL.Value}
    (h : bitcastValue source target input = .ok value) : numericValue value = true := by
  unfold bitcastValue at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i sizes
      split at h
      · rename_i bytes found
        cases h
        apply numericValue_snapshotValue
        have length := valueSnapshot_length found
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at sizes
        exact length.trans sizes
      · cases h

/-- Checks that a value may be pushed: a reference or span base must form in memory and a
    scalar must be numeric. -/
def checkedValue (m : Memory) : Value → ExecutionResult Value
  | .methodPointer pointer => .ok (.methodPointer pointer)
  | .methodTable table => .ok (.methodTable table)
  | .typeHandle type => .ok (.typeHandle type)
  | .runtimeType type => .ok (.runtimeType type)
  | .object r => formObject m r
  | .reference r => formValue m r
  | .readOnlyReference r => do
    let _ ← formValue m r
    return .readOnlyReference r
  | .array view => do
    let _ ← checkedAt view.reference 0 (view.validate m)
    return .array view
  | .bufferSpan view => do
    let _ ← checkedAt view.reference 0 (view.validate m)
    return .bufferSpan view
  | .holder bytes view => do
    let _ ← checkedAt view.reference 0 (view.validate m)
    return .holder bytes view
  | .span r length => do
    let _ ← formValue m r
    return .span r length
  | .scalar value => if numericValue value then .ok (.scalar value) else .error .invalidState
  -- A home names a slot of one frame, so no value that crosses a frame boundary is one.
  | .spanHome _ => .error .invalidState

/-- Issuing an activation leaves the storage and type checks on a stack value unchanged. -/
@[simp] theorem checkedValue_enterActivation (memory : Memory) (value : Value) :
    checkedValue memory.enterActivation value = checkedValue memory value := by
  cases value <;> rfl
#print axioms checkedValue_enterActivation

/-- What a call passes for `value`: for a span home, the view its slot of `frame` holds when the
    call runs; every other value unchanged. A home whose slot holds no view faults. -/
def spanView (frame : Frame) (memory : Memory) : Value → ExecutionResult Value
  | .spanHome index => match frame.locals[index]? with
    | some (.span width writable view) => loadLocal memory (.span width writable view)
    | _ => .error .invalidState
  | .typeHandle type => pure (.typeHandle type)
  | .runtimeType type => pure (.runtimeType type)
  | .scalar value => pure (.scalar value)
  | .reference reference => pure (.reference reference)
  | .span reference length => pure (.span reference length)
  | .bufferSpan view => pure (.bufferSpan view)
  | .holder bytes view => pure (.holder bytes view)
  | .array view => pure (.array view)
  | .readOnlyReference reference => pure (.readOnlyReference reference)
  | .methodPointer pointer => pure (.methodPointer pointer)
  | .methodTable table => pure (.methodTable table)
  | .object reference => pure (.object reference)

/-- A call argument of `frame`: `value`, a home read as `spanView` reads it, checked as
    `checkedValue` checks a pushed value. -/
def callArgument (frame : Frame) (memory : Memory) (value : Value) : ExecutionResult Value := do
  checkedValue memory (← spanView frame memory value)

/-- How many operands of `operation` `viewOperands` reads: all of a span or view operation's,
    where a home stands for the view its slot holds, and none of any other. The match has no
    default, so each new operation is classified. -/
def viewOperandCount (operation : CIL.MemoryOp) : Nat :=
  match operation with
  | .observeView _ | .spanReinterpret .. | .spanCopy .. | .spanEqual _ | .spanFill .. | .arrayFill ..
  | .spanIndexOfAnyExcept _ | .spanReverse
  | .spanCreate | .spanReference | .createSpan _ | .spanItem _ | .spanLength | .spanEmpty ..
  | .spanFromReference .. | .spanSingleReference .. | .spanSlice .. | .spanReadOnly
  | .arraySpan .. => operation.argumentCount
  | .binaryRead .. | .binaryWrite .. | .marshalRead .. | .marshalWrite .. | .pointerTransfer ..
  | .vectorUnsafe .. | .bigMul64 _ | .divRemOut _
  | .asRef | .add .. | .byteOffset | .bitcastByteBool | .bitcastValue .. | .nullRef | .isNullRef
  | .throwIfNull | .zeroGuard .. | .comparisonGuard .. | .primitiveCompare .. | .nullable ..
  | .copyBlock _ | .initBlock _
  | .load128 | .load256 | .load512 | .store128 | .store256 | .store512 => 0

/-- A value `checkedValue` accepts is passed as that same checked value, since it is no home. -/
theorem callArgument_of_checked {frame : Frame} {memory : Memory} {value result : Value}
    (checked : checkedValue memory value = .ok result) :
    callArgument frame memory value = .ok result := by
  cases value <;> first | (cases checked; done) | exact checked | (cases checked; rfl)

#print axioms callArgument_of_checked

/-- Values `checkedValue` accepts one by one pass as call arguments unchanged. -/
theorem callArguments_of_checked {frame : Frame} {memory : Memory} :
    ∀ {values results : List Value}, values.mapM (checkedValue memory) = .ok results →
      values.mapM (callArgument frame memory) = .ok results
  | [], _, checked => checked
  | value :: rest, results, checked => by
    simp only [List.mapM_cons, Bind.bind, Except.bind] at checked ⊢
    cases head : checkedValue memory value with
    | error _ => simp [head] at checked
    | ok checkedHead =>
      rw [callArgument_of_checked head]
      cases tail : rest.mapM (checkedValue memory) with
      | error _ => simp [head, tail] at checked
      | ok others =>
        rw [callArguments_of_checked tail]
        simpa [head, tail] using checked

#print axioms callArguments_of_checked

/-- The stack with each of its top `count` entries read as `spanView` reads it: the operands a
    span operation consumes, a home among them standing for the view its slot holds. -/
def viewOperands (frame : Frame) (memory : Memory) :
    Nat → List Value → ExecutionResult (List Value)
  | 0, stack => pure stack
  | _ + 1, [] => pure []
  | count + 1, value :: rest => do
    return (← spanView frame memory value) :: (← viewOperands frame memory count rest)

/-- Only the value-only instruction whitelist may use the original pure
    arithmetic semantics. No memory/reference operation can enter this path. -/
def pureArity : CIL.Instruction → Option Nat
  | .conv_i1 | .conv_i2 | .conv_u2 => some 1
  | .nop => some 0
  | .neg => some 1
  | .cgt | .bgt _ | .ble _ | .ble_un _ => some 2
  | .conv_i8 | .conv_i4 | .conv_u1 | .conv_u4 | .conv_u8 | .conv_u | .conv_i | .not => some 1
  | .add | .sub | .mul | .and | .or | .xor | .shl | .shr | .shr_un
    | .clt | .clt_un | .cgt_un | .ceq => some 2
  | .brfalse _ | .brtrue _ | .switch _ => some 1
  | .blt_un _ | .bge_un _ | .bgt_un _ | .bge _ | .blt _ | .beq _ | .bne_un _ => some 2
  | .br _ => some 0
  -- Faulting arithmetic has its own arms in `step`; `CIL.step` would drop the fault.
  | .div | .div_un | .rem | .rem_un | .add_ovf | .add_ovf_un | .sub_ovf | .sub_ovf_un
    | .mul_ovf | .mul_ovf_un | .conv_ovf _ | .conv_ovf_un _ => none
  | _ => none

/-- The operands of a value-only instruction, all of which must be numeric scalars. -/
def scalars : List Value → ExecutionResult (List CIL.Value)
  | [] => .ok []
  | .scalar value :: rest => do
    if numericValue value then return value :: (← scalars rest) else .error .invalidState
  | _ => .error .invalidState

/-- What a checked step asks the driver to do next. A constructor carries the caller-owned
    temporary it builds into and that temporary's layout. -/
inductive FrameAction where
  | next (pc : Nat) (stack : List Value) (frame : Frame) (memory : Memory)
  | call (callee : Nat) (args rest : List Value) (memory : Memory)
  | tailCall (callee : Nat) (args : List Value) (memory : Memory)
  | construct (callee : Nat) (args rest : List Value) (frame : Frame)
      (temporary : Reference) (kind : CIL.LocalKind) (memory : Memory)
  | returned (result : List Value) (memory : Memory)
  /-- The exception that entered a finally handler, raised again from its `endfinally` as it was
      first raised: located at `location`, with the thrown `object` when there is one. -/
  | raise (location : LocatedFault) (object : Option Reference) (frame : Frame) (memory : Memory)

/-- How a call-family instruction faults when its method's link table gives its pc no target, or
    a target of another kind than the instruction enters. -/
def unlinkedCall : ExecutionFault := .unsupported "Call site has no program target"

/-- The catalog body an indirect call through `pointer` enters: the entry for the pointer's
    target, when the pointer has the call site's signature; `none` for any other pointer. A
    step proof rewrites this with a fact the kernel checks, so the elaborator never compares the
    identities, whose strings it compares with recursion as deep as they are long. -/
def indirectTarget (signature : CIL.ManagedSignature) (catalog : List CIL.ManagedTarget)
    (pointer : CIL.MethodPointer) : Option Nat :=
  if pointer.signature != signature then none
  else pointer.target.bind fun identity =>
    (catalog.find? (·.identity == identity)).map (·.method)

/-- A selected body is one the catalog lists. -/
theorem indirectTarget_mem {signature : CIL.ManagedSignature} {catalog : List CIL.ManagedTarget}
    {pointer : CIL.MethodPointer} {method : Nat}
    (selected : indirectTarget signature catalog pointer = some method) :
    method ∈ catalog.map CIL.ManagedTarget.method := by
  unfold indirectTarget at selected
  split at selected
  · cases selected
  · cases target : pointer.target with
    | none => simp [target] at selected
    | some identity =>
      simp only [target, Option.bind] at selected
      obtain ⟨entry, found, rfl⟩ := Option.map_eq_some_iff.mp selected
      exact List.mem_map.mpr ⟨entry, List.mem_of_find?_eq_some found, rfl⟩
#print axioms indirectTarget_mem

/-- Managed dispatch checks stable pointer identity and signature before selecting a body from
    the catalog `link`, the call site's entry in its method's link table. Tail calls use the same
    retirement action as direct tail calls. -/
def calliStep (signature : CIL.ManagedSignature) (tail : Bool) (link : Option CIL.Link) (frame : Frame)
    (stack : List Value) (memory : Memory) : ExecutionResult FrameAction := do
  match stack with
  | .methodPointer pointer :: values =>
    let some (.indirect catalog) := link | .error unlinkedCall
    let some method := indirectTarget signature catalog pointer | .error .invalidState
    let count := signature.parameters.length
    if (if tail then values.length != count else values.length < count) then
      .error .invalidState else pure ()
    let arguments ← (values.take count).reverse.mapM (callArgument frame memory)
    if tail then return .tailCall method arguments memory
    else return .call method arguments (values.drop count) memory
  | _ => .error .invalidState

/-- `String.Create(length, state, action)` as .NET 11 runs it, with the action's pointer on top.
    The catalog body the pointer names is the callback.
    It takes `callback` after a receiver that it never reads.
    A negative length throws `ArgumentOutOfRangeException`.
    Zero gives the interned empty literal without running the callback.
    A length above `maxStringLength` throws `OutOfMemoryException`.
    Any other length allocates a string of that many zero code units.
    The callback is then entered with a null receiver, a writable span of the string and the state.
    The string replaces the operands, and the caller resumes after the call with it on top. -/
def stringCreateStep (callback : CIL.ManagedSignature) (catalog : List CIL.ManagedTarget)
    (pc : Nat) (frame : Frame) (stack : List Value) (memory : Memory) :
    ExecutionResult FrameAction :=
  match stack with
  | .methodPointer pointer :: state :: .scalar (.i32 length) :: rest => do
    let some callee := indirectTarget callback catalog pointer | .error .invalidState
    if length.toInt < 0 then .error (.thrown .argumentOutOfRange)
    else if length = 0 then
      let (memory, values) ← stringLiteralInstruction "" rest memory
      return .next (pc + 1) values frame memory
    else if length.toNat > maxStringLength then .error (.thrown .outOfMemory)
    else
      let (string, memory) ← allocateString memory (List.replicate length.toNat 0)
      let argument ← callArgument frame memory state
      let characters : SpanView :=
        ⟨.address ⟨string.allocation, stringCharacterOffset⟩, length.toNat, 2, true⟩
      return .call callee [.object .null, .bufferSpan characters, argument]
        (.object (.address string) :: rest) memory
  | _ => .error .invalidState

/-- A `call` whose pc links a catalog.
    `String.Create` outside `tail.` enters its callback as `stringCreateStep` says.
    Any other method faults. -/
def callbackCall (method : CIL.Extraction.MethodRef) (catalog : List CIL.ManagedTarget)
    (tail : Bool) (pc : Nat) (frame : Frame) (stack : List Value) (memory : Memory) :
    ExecutionResult FrameAction :=
  match CIL.Extraction.stringCreateCallback? method with
  | some callback =>
    if tail then .error unlinkedCall else stringCreateStep callback catalog pc frame stack memory
  | none => .error unlinkedCall

/-- `String.Create` continues at the next pc in the same frame for a zero length.
    Otherwise it enters a body that its catalog lists and continues after that body returns. -/
theorem stringCreateStep_action {callback : CIL.ManagedSignature}
    {catalog : List CIL.ManagedTarget} {pc : Nat} {frame : Frame} {stack : List Value}
    {memory : Memory} {action : FrameAction}
    (executed : stringCreateStep callback catalog pc frame stack memory = .ok action) :
    (∃ values final, action = .next (pc + 1) values frame final) ∨
      ∃ callee arguments rest final, action = .call callee arguments rest final ∧
        callee ∈ catalog.map CIL.ManagedTarget.method := by
  unfold stringCreateStep at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | (cases executed; done)
    | (cases executed; exact .inl ⟨_, _, rfl⟩)
    | (cases executed; exact .inr ⟨_, _, _, _, rfl, indirectTarget_mem ‹_›⟩)
    | split at executed

#print axioms stringCreateStep_action

/-- A catalog call outside `tail.` continues at the next instruction or enters its callback. -/
theorem callbackCall_action {method : CIL.Extraction.MethodRef}
    {catalog : List CIL.ManagedTarget} {tail : Bool} {pc : Nat} {frame : Frame}
    {stack : List Value} {memory : Memory} {action : FrameAction}
    (executed : callbackCall method catalog tail pc frame stack memory = .ok action) :
    tail = false ∧ ((∃ values final, action = .next (pc + 1) values frame final) ∨
      ∃ callee arguments rest final, action = .call callee arguments rest final ∧
        callee ∈ catalog.map CIL.ManagedTarget.method) := by
  unfold callbackCall at executed
  split at executed
  · by_cases tailed : tail = true
    · simp only [tailed, ↓reduceIte] at executed
      cases executed
    · simp only [tailed, Bool.false_eq_true, ↓reduceIte] at executed
      exact ⟨by simpa using tailed, stringCreateStep_action executed⟩
  · cases executed

#print axioms callbackCall_action

/-- A call under a catalog link never returns from the caller's frame. -/
theorem callbackCall_not_returned {method : CIL.Extraction.MethodRef}
    {catalog : List CIL.ManagedTarget} {tail : Bool} {pc : Nat} {frame : Frame}
    {stack values : List Value} {memory final : Memory}
    (executed : callbackCall method catalog tail pc frame stack memory =
      .ok (.returned values final)) : False := by
  obtain ⟨-, ⟨_, _, same⟩ | ⟨_, _, _, _, same, _⟩⟩ := callbackCall_action executed <;> cases same

#print axioms callbackCall_not_returned

/-- A call under a catalog link enters a callback only as `String.Create`.
    The callback gets a null receiver, a span and an argument read from the state operand. -/
theorem callbackCall_arguments {method : CIL.Extraction.MethodRef}
    {catalog : List CIL.ManagedTarget} {tail : Bool} {pc callee : Nat} {frame : Frame}
    {stack arguments rest : List Value} {memory final : Memory}
    (executed : callbackCall method catalog tail pc frame stack memory =
      .ok (.call callee arguments rest final)) :
    ∃ callback, CIL.Extraction.stringCreateCallback? method = some callback ∧
    ∃ action state remaining view written argument, stack = action :: state :: remaining ∧
      callArgument frame written state = .ok argument ∧
      arguments = [.object .null, .bufferSpan view, argument] := by
  unfold callbackCall at executed
  split at executed
  · rename_i callback found
    refine ⟨callback, found, ?_⟩
    split at executed
    · cases executed
    unfold stringCreateStep at executed
    split at executed
    · rename_i pointer state length remaining
      refine ⟨.methodPointer pointer, state, .scalar (.i32 length) :: remaining, ?_⟩
      cases selected : indirectTarget callback catalog pointer with
      | none => simp [selected] at executed
      | some target =>
        simp only [selected] at executed
        by_cases negative : length.toInt < 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true negative)] at executed
          cases executed
        rw [ite_eq_right_of_eq_false _ _ (eq_false negative)] at executed
        by_cases empty : length = 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true empty)] at executed
          cases literal : stringLiteralInstruction "" remaining memory with
          | error => simp [literal, Bind.bind, Except.bind] at executed
          | ok loaded => simp [literal, Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
        rw [ite_eq_right_of_eq_false _ _ (eq_false empty)] at executed
        by_cases large : length.toNat > maxStringLength
        · rw [ite_eq_left_of_eq_true _ _ (eq_true large)] at executed
          cases executed
        rw [ite_eq_right_of_eq_false _ _ (eq_false large)] at executed
        cases allocated : allocateString memory (List.replicate length.toNat 0) with
        | error => simp [allocated, Bind.bind, Except.bind] at executed
        | ok created =>
          obtain ⟨string, written⟩ := created
          cases read : callArgument frame written state with
          | error => simp [allocated, read, Bind.bind, Except.bind] at executed
          | ok argument =>
            simp only [allocated, read, Bind.bind, Except.bind, Pure.pure, Except.pure,
              Except.ok.injEq, FrameAction.call.injEq] at executed
            exact ⟨_, written, argument, rfl, read, executed.2.1.symm⟩
    · cases executed
  · cases executed

#print axioms callbackCall_arguments

/-- The outcome of an `X86Base.X64.DivRem` that raises #DE. Optimized code drops that instruction
    when nothing reads its result, so the CLR can continue where unoptimized code throws. -/
def hardwareDivideError : ExecutionFault :=
  .unsupported "Hardware divide error, which optimized code can skip"

/-- Evaluates an intrinsic. Operands with unspecified bits are allowed only where the
    result does not observe them; arithmetic faults are reported, not swallowed. -/
def checkedIntrinsic (operation : CIL.Intrinsic) (operands : List CIL.Value) : ExecutionResult CIL.Value :=
  if operands.any CIL.Value.hasUnspecified then
    match CIL.evalUnspecifiedIntrinsic operation operands with
    | some value => .ok value
    | none => .error (.unsupported "Intrinsic observes unspecified vector bits")
  else match operation with
  | .scalar (.math kind width signed) =>
    (CIL.evalIntegerMath kind width signed operands).mapError ExecutionFault.arithmetic
  | .scalar (.divRem width signed) =>
    (CIL.evalDivRem width signed operands).mapError ExecutionFault.arithmetic
  | .x86Base .divRem64 => (CIL.X86.divRemValue operands).mapError fun _ => hardwareDivideError
  | _ => match CIL.evalIntrinsic operation operands with
    | some value => .ok value
    | none => .error .invalidState

/-- A narrowed return extends one i32 from a value-returning method; a plain return checks
    the declared arity and validates each returned value. Malformed stacks fault. -/
def returnFrom (narrow : Option CIL.NarrowKind) (returnsValue : Bool) (stack : List Value)
    (memory : Memory) : ExecutionResult FrameAction :=
  match narrow, stack with
  | some kind, [.scalar (.i32 bits)] =>
    if returnsValue then .ok (.returned [.scalar (.i32 (kind.extend bits))] memory)
    else .error .invalidState
  | some _, _ => .error .invalidState
  | none, _ =>
    if stack.length = (if returnsValue then 1 else 0) then do
      return .returned (← stack.mapM (checkedValue memory)) memory
    else .error .invalidState

/-- The value `ldarg index` pushes: a homed argument's frame slot, or the incoming argument
    narrowed as its declared type requires. An incoming value with unspecified vector bits is
    never narrowed. -/
def loadArgument (body : CIL.Method) (index : Nat) (args : List Value) (frame : Frame)
    (memory : Memory) : ExecutionResult Value :=
  match body.argumentAccess index with
  | .home slot => do
    let some home := frame.locals[slot]? | .error .invalidState
    loadLocal memory home
  | .value none => do
    let some value := args[index]? | .error .invalidState
    checkedValue memory value
  | .value (some kind) => do
    let some value := args[index]? | .error .invalidState
    if value.hasUnspecified then
      .error (.unsupported "Instruction observes unspecified vector bits") else
    let .scalar (.i32 bits) := value | .error .invalidState
    checkedValue memory (.scalar (.i32 (kind.extend bits)))

/-- The frame and memory after `starg index` stores `value`: a homed argument's frame slot is
    written as `stloc` of that slot writes it. An argument without a home has no slot to write. -/
def storeArgument (body : CIL.Method) (index : Nat) (value : Value) (frame : Frame)
    (memory : Memory) : ExecutionResult (Frame × Memory) :=
  match body.argumentAccess index with
  | .home slot => do
    let some home := frame.locals[slot]? | .error .invalidState
    let (home, memory) ← storeLocal memory home value
    return ({ frame with locals := frame.locals.set slot home }, memory)
  | .value _ => .error (.unsupported "Store to an argument without a home")

/-- The address `ldarga index` pushes: a homed argument's frame slot, as `ldloca` of that slot
    takes it. An argument without a home has no address. -/
def addressArgument (body : CIL.Method) (index : Nat) (frame : Frame) (memory : Memory) :
    ExecutionResult Value :=
  match body.argumentAccess index with
  | .home slot => do
    let some home := frame.locals[slot]? | .error .invalidState
    localAddress memory slot home
  | .value _ => .error (.unsupported "Address of an argument without a home")

/-- Runs `next` unless one of the top `count` operands has unspecified bits, which `step` rejects
    with the same fault before every instruction. -/
def observedCall (count : Nat) (stack : List Value) (next : Unit → ExecutionResult FrameAction) :
    ExecutionResult FrameAction :=
  if unspecifiedOperands count stack then
    .error (.unsupported "Instruction observes unspecified vector bits") else next ()

/-- An intrinsic must be available in `profile`; its `argc` operands are taken deepest first. -/
def intrinsicCall (profile : CIL.FeatureProfile) (operation : CIL.Intrinsic) (argc pc : Nat)
    (frame : Frame) (stack : List Value) (memory : Memory) : ExecutionResult FrameAction :=
  if !operation.available profile then
    .error (.unsupported "Intrinsic unavailable in target profile")
  else if stack.length < argc then .error .invalidState else do
    let operands ← scalars (stack.take argc).reverse
    let value ← checkedIntrinsic operation operands
    return .next (pc + 1) ((← checkedValue memory (.scalar value)) :: stack.drop argc) frame memory

/-- A feature test pushes 1 when `profile` has `feature`, and 0 otherwise. -/
def featureCall (profile : CIL.FeatureProfile) (feature : CIL.Feature) (pc : Nat) (frame : Frame)
    (stack : List Value) (memory : Memory) : ExecutionResult FrameAction :=
  .ok (.next (pc + 1) (.scalar (.i32 (if profile.evaluate feature then 1 else 0)) :: stack) frame
    memory)

/-- Two closed types compare when their scoped metadata establishes their runtime identity. -/
def runtimeTypeEqual (left right : CIL.Extraction.TypeExpr) : ExecutionResult Bool :=
  match CIL.Extraction.sameRuntimeType left right with
  | some equal => .ok equal
  | none => .error (.unsupported "Type comparison needs a resolved type identity")

/-- A reference comparison pushes 1 when the two references, deepest first, stand in
    `relation`, and 0 otherwise; a readonly reference compares as its address. -/
def referenceCompareCall (relation : CIL.ReferenceRelation) (pc : Nat) (frame : Frame)
    (stack : List Value) (memory : Memory) : ExecutionResult FrameAction := do
  match stack with
  | .reference right :: .reference left :: rest
  | .reference right :: .readOnlyReference left :: rest
  | .readOnlyReference right :: .reference left :: rest
  | .readOnlyReference right :: .readOnlyReference left :: rest =>
    let holds ← match relation with
      | .same => referenceEqual memory left right
      | .less => referenceLess memory left right
      | .greater => referenceLess memory right left
    return .next (pc + 1) (.scalar (.i32 (if holds then 1 else 0)) :: rest) frame memory
  | _ => .error .invalidState

/-- A reference below a byte offset moves back by that offset and keeps its readonly
    restriction. -/
def referenceSubtractCall (pc : Nat) (frame : Frame) (stack : List Value) (memory : Memory) :
    ExecutionResult FrameAction := do
  match stack with
  | .scalar offset :: .reference value :: rest =>
    let result ← referenceSubtract memory value offset
    return .next (pc + 1) (.reference result :: rest) frame memory
  | .scalar offset :: .readOnlyReference value :: rest =>
    let result ← referenceSubtract memory value offset
    return .next (pc + 1) (.readOnlyReference result :: rest) frame memory
  | _ => .error .invalidState

/-- An unaligned transfer of `kind` runs as its typed load or store. -/
def typedTransferCall (kind : CIL.TransferKind) (store : Bool) (pc : Nat) (frame : Frame)
    (stack : List Value) (memory : Memory) : ExecutionResult FrameAction := do
  let (memory, values) ← observedTransfer kind store stack memory
  return .next (pc + 1) values frame memory

/-- `Unsafe.SkipInit` pops its out reference once it forms; nothing is written. A non-reference operand
    gives an unsupported result. -/
def skipInitCall (pc : Nat) (frame : Frame) (stack : List Value) (memory : Memory) :
    ExecutionResult FrameAction := do
  match stack with
  | .reference reference :: rest =>
    let _ ← formValue memory reference
    return .next (pc + 1) rest frame memory
  | _ => .error (.unsupported "Not a memory instruction")

/-- A span constructor run in place: `constructor` builds the span from the arguments, and the
    slot named by the home beneath them then holds it. The constructor must build spans of the
    slot's width and access. A view or any other receiver names no slot, so the call faults. -/
def spanInPlaceCall (constructor : CIL.SpanConstructor) (pc : Nat) (frame : Frame)
    (stack : List Value) (memory : Memory) : ExecutionResult FrameAction := do
  let (memory, values) ← memoryInstruction constructor.operation stack memory
  match values with
  | value :: .spanHome index :: rest =>
    let some (.span width writable view) := frame.locals[index]? | .error .invalidState
    if constructor.shape != (width, writable) then
      .error (.unsupported "Span constructor does not build the span of its home") else pure ()
    let (slot, memory) ← storeLocal memory (.span width writable view) value
    return .next (pc + 1) rest { frame with locals := frame.locals.set index slot } memory
  | _ => .error .invalidState

/-- Executes `model` as the call at `pc` of `body`. The caller applies `observedCall` with
    `model.observerCount` first. On the stacks a model admits this equals `step` on the
    instruction emitted for the call, and it refuses every other stack. -/
def runModel (body : CIL.Method) (model : CIL.RuntimeModel) (pc : Nat) (frame : Frame)
    (stack : List Value) (memory : Memory) : ExecutionResult FrameAction :=
  match model with
  | .intrinsic operation argc => intrinsicCall body.profile operation argc pc frame stack memory
  | .memory operation => do
    let operands ← viewOperands frame memory (viewOperandCount operation) stack
    let operands ← spanFieldOperands memory (spanFieldOperandCount operation) operands
    let (memory, values) ← memoryInstruction operation operands memory
    return .next (pc + 1) values frame memory
  | .feature feature => featureCall body.profile feature pc frame stack memory
  | .constant value => .ok (.next (pc + 1) (.scalar (.i32 value) :: stack) frame memory)
  | .referenceCompare relation => referenceCompareCall relation pc frame stack memory
  | .referenceSubtract => referenceSubtractCall pc frame stack memory
  | .typedTransfer kind store => typedTransferCall kind store pc frame stack memory
  | .skipInit => skipInitCall pc frame stack memory
  | .typeFromHandle => match stack with
    | .typeHandle type :: rest => .ok (.next (pc + 1) (.runtimeType type :: rest) frame memory)
    | _ => .error (.unsupported "GetTypeFromHandle requires a type handle")
  | .typeEquality equal => match stack with
    | .runtimeType right :: .runtimeType left :: rest => do
      let same ← runtimeTypeEqual left right
      return .next (pc + 1) (.scalar (.i32 (if same == equal then 1 else 0)) :: rest) frame memory
    | _ => .error (.unsupported "Type comparison requires two runtime types")
  | .objectConstructor => match stack with
    | _ :: rest => .ok (.next (pc + 1) rest frame memory)
    | [] => .error (.unsupported "Not a memory instruction")
  | .spanInPlace constructor => spanInPlaceCall constructor pc frame stack memory
  | .arrayPool operation element => do
    let (memory, values) ← arrayPoolInstruction operation element stack memory
    return .next (pc + 1) values frame memory
  | .list operation owner element => do
    let (memory, values) ← listInstruction operation owner element stack memory
    return .next (pc + 1) values frame memory
  -- A fresh array stays above the caller's stack.
  -- The span `ToArray` copies may be a home or a span field's address, read as its view.
  | .emptyArray element => do
    let (array, memory) ← emptyArray memory element
    return .next (pc + 1) (.array array :: stack) frame memory
  | .spanToArray element => do
    let operands ← viewOperands frame memory 1 stack
    let operands ← spanFieldOperands memory 1 operands
    let (memory, values) ← spanToArrayInstruction element operands memory
    return .next (pc + 1) values frame memory
  | .stackProbe => match memory.pools.stackProbes with
    | sufficient :: remaining =>
      .ok (.next (pc + 1) (.scalar (.i32 (if sufficient then 1 else 0)) :: stack) frame
        (probedMemory memory remaining))
    | [] => .error (.unsupported "Stack probe answer is not supplied")
  | .stringFill => do
    let (memory, values) ← stringFillInstruction stack memory
    return .next (pc + 1) values frame memory

/-- A call whose pc states no link runs `model`, the runtime model its method stands for, after
    checking the operands the model observes; without one it faults with `unlinkedCall`. -/
def modelStep (model : Option CIL.RuntimeModel) (body : CIL.Method) (pc : Nat) (frame : Frame)
    (stack : List Value) (memory : Memory) : ExecutionResult FrameAction :=
  match model with
  | some model =>
    observedCall model.observerCount stack fun _ => runModel body model pc frame stack memory
  | none => .error unlinkedCall

/-- A store into a span slot leaves a span slot of the same width and access. -/
theorem storeLocal_span_slot {memory after : Memory} {width : Nat} {writable : Bool}
    {view : Option SpanView} {value : Value} {slot : LocalSlot}
    (stored : storeLocal memory (.span width writable view) value = .ok (slot, after)) :
    ∃ newView, slot = .span width writable (some newView) := by
  unfold storeLocal at stored
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at stored
  repeat' (first | contradiction | split at stored)
  all_goals (cases stored; simp_all)

#print axioms storeLocal_span_slot

/-- A span constructor run in place continues at the next pc with only the span slot its home
    names changed, to a span of the slot's width and access, which the constructor builds. -/
theorem spanInPlaceCall_frame {constructor : CIL.SpanConstructor} {pc : Nat} {frame : Frame}
    {stack : List Value} {memory : Memory} {action : FrameAction}
    (executed : spanInPlaceCall constructor pc frame stack memory = .ok action) :
    ∃ values final index width writable view newView,
      constructor.shape = (width, writable) ∧
      frame.locals[index]? = some (.span width writable view) ∧
      action = .next (pc + 1) values
        { frame with locals := frame.locals.set index (.span width writable (some newView)) }
        final := by
  unfold spanInPlaceCall at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' (first | contradiction | split at executed)
  all_goals
    cases executed
    obtain ⟨newView, slotIs⟩ := storeLocal_span_slot ‹storeLocal _ _ _ = _›
    rw [slotIs]
    refine ⟨_, _, _, _, _, _, newView, ?_, ‹frame.locals[_]? = some _›, rfl⟩
    simp_all

#print axioms spanInPlaceCall_frame

/-- A call's runtime model continues at the next pc. The frame stays the same, except that a span
    constructor run in place sets the span slot its home names to a span of the slot's width and
    access, which the constructor builds. -/
theorem modelStep_frame {model : Option CIL.RuntimeModel} {body : CIL.Method} {pc : Nat}
    {frame : Frame} {stack : List Value} {memory : Memory} {action : FrameAction}
    (executed : modelStep model body pc frame stack memory = .ok action) :
    ∃ values final changed, action = .next (pc + 1) values changed final ∧
      (changed = frame ∨ ∃ constructor index width writable view newView,
        model = some (.spanInPlace constructor) ∧ constructor.shape = (width, writable) ∧
        frame.locals[index]? = some (.span width writable view) ∧
        changed = { frame with
          locals := frame.locals.set index (.span width writable (some newView)) }) := by
  unfold modelStep observedCall runModel intrinsicCall featureCall referenceCompareCall
    referenceSubtractCall typedTransferCall skipInitCall at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | exact ⟨_, _, _, (Except.ok.inj executed).symm, .inl rfl⟩
    | (obtain ⟨_, _, _, _, _, _, _, shaped, held, rfl⟩ := spanInPlaceCall_frame executed
       exact ⟨_, _, _, rfl, .inr ⟨_, _, _, _, _, _, by first | rfl | simp_all, shaped, held, rfl⟩⟩)
    | cases executed
    | split at executed

#print axioms modelStep_frame

/-- A call's runtime model reads its body only through the profile. -/
theorem modelStep_profile_congr {moved body : CIL.Method} (profile : moved.profile = body.profile)
    (model : Option CIL.RuntimeModel) (pc : Nat) (frame : Frame) (stack : List Value)
    (memory : Memory) :
    modelStep model moved pc frame stack memory = modelStep model body pc frame stack memory := by
  simp only [modelStep, runModel, profile]

#print axioms modelStep_profile_congr

/-- `ldfld` of `field` as `body` resolves it: a class slot through the receiver, or a struct
    field at its checked offset and width through a reference or out of a struct value. A field
    outside the checked layouts and class slots faults with its reason. -/
def fieldLoad (body : CIL.Method) (field : CIL.Extraction.FieldRef) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) :=
  match body.fieldShape field with
  | .classSlot offset (.aggregate size) => classStructLoad field.owner offset size stack memory
  | .classSlot offset slot => classFieldLoad field.owner offset slot stack memory
  | .value offset width signed => loadValueField offset width signed stack memory
  | .aggregate offset size => loadAggregateField offset size stack memory
  | .span offset width writable => loadSpanFieldValue offset width writable stack memory
  | .unsupported reason => .error (.unsupported reason)

/-- `stfld` of `field` as `body` resolves it: a class slot through the receiver, or a struct
    field at its checked offset and width through a writable reference; faults as `fieldLoad`. -/
def fieldStore (body : CIL.Method) (field : CIL.Extraction.FieldRef) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) :=
  match body.fieldShape field with
  | .classSlot offset (.aggregate size) => classStructStore field.owner offset size stack memory
  | .classSlot offset slot => classFieldStore field.owner offset slot stack memory
  | .value offset width _ => storeValueField offset width stack memory
  | .aggregate offset size => storeAggregateField offset size stack memory
  | .span offset width writable => storeSpanFieldValue offset width writable stack memory
  | .unsupported reason => .error (.unsupported reason)

/-- `ldflda` of `field` as `body` resolves it: the address of a struct field at its checked
    offset, read-only through a read-only reference. A span field needs a home recording its
    declared span type. A struct-typed class field has its own allocation, addressed at its
    start. No other class field becomes an ordinary managed reference. -/
def fieldReference (body : CIL.Method) (field : CIL.Extraction.FieldRef) (stack : List Value)
    (memory : Memory) : ExecutionResult (Memory × List Value) :=
  match body.fieldShape field with
  | .value offset .. | .aggregate offset _ => structFieldAddress offset stack memory
  | .span offset width writable => spanFieldReference offset width writable stack memory
  | .classSlot offset (.aggregate size) => classStructAddress field.owner offset size stack memory
  | .classSlot .. => .error (.unsupported "Class field address")
  | .unsupported reason => .error (.unsupported reason)

/-- `localloc` of the byte count alone on the stack: fresh storage owned by `frame`, zeroed when
    `initLocals` is set. Any other stack is an invalid state. -/
def localAllocation (initLocals : Bool) (pc : Nat) (frame : Frame) (stack : List Value)
    (memory : Memory) : ExecutionResult FrameAction := do
  let [.scalar size] := stack | .error .invalidState
  let bytes ← match size with
    | .i32 bits => pure bits.toNat
    | .i64 bits => pure bits.toNat
    | _ => .error .invalidState
  let (reference, owner, memory) ← allocateStack memory frame bytes initLocals
  return .next (pc + 1) [.reference reference] owner memory

/-- `newarr` of `length` elements of `shape`: an inline value array or an array of null class
    references; a method-table or unsupported shape allocates nothing. -/
def allocateElements (shape : ElementShape) (length : CIL.Value) (memory : Memory) :
    ExecutionResult (Value × Memory) := do
  match shape with
  | .value element =>
    let (view, memory) ← newArray memory element length
    return (.array view, memory)
  | .reference element =>
    let (array, memory) ← newReferenceArray memory element length
    return (.object (.address array), memory)
  | .method _ => .error (.unsupported ElementShape.methodAllocation)
  | .unsupported reason => .error (.unsupported reason)

/-- `initobj` of a span through the home on top of the stack: its slot then holds the empty view
    of the slot's width and access. Any other operand has no width to initialize. -/
def initializeSpanHome (pc : Nat) (frame : Frame) (stack : List Value) (memory : Memory) :
    ExecutionResult FrameAction :=
  match stack with
  | .spanHome index :: rest => do
    let some (.span width writable view) := frame.locals[index]? | .error .invalidState
    let (slot, memory) ← storeLocal memory (.span width writable view)
      (.bufferSpan ⟨.null, 0, width, writable⟩)
    return .next (pc + 1) rest { frame with locals := frame.locals.set index slot } memory
  | _ => .error (.unsupported "Initialization width")

/-- `newobj` of a value type: a zeroed temporary of `size` bytes owned by `frame`, passed by
    address to `callee` ahead of the `argc` arguments on the stack; the driver pushes the
    temporary's value once the constructor returns. -/
def constructAggregate (callee argc : Nat) (size : Fin (2^64)) (frame : Frame)
    (stack : List Value) (m : Memory) : ExecutionResult FrameAction := do
  if size = 0 || stack.length < argc then .error .invalidState else
    let arguments ← (stack.take argc).reverse.mapM (callArgument frame m)
    let (temporary, memory) ← allocateHome m frame.activation size
    let (_, memory) ← storeLocal memory (.bytes (.aggregate size) temporary)
      (.scalar (.aggregate (List.replicate size 0)))
    let frame := { frame with owned := temporary.allocation :: frame.owned }
    return .construct callee (.reference (.address temporary) :: arguments)
      (stack.drop argc) frame temporary (.aggregate size) memory

/-- A holder temporary belongs to the caller. Reserve the field before zeroing the home so
    the constructor can store only a view that outlives it. -/
def constructHolder (callee argc : Nat) (size : Fin (2^64)) (field : SpanField) (frame : Frame)
    (stack : List Value) (m : Memory) : ExecutionResult FrameAction := do
  if size.val < field.offset + spanFieldSize || stack.length < argc then .error .invalidState
  else
    let arguments ← (stack.take argc).reverse.mapM (callArgument frame m)
    let (temporary, memory) ←
      allocateHome m frame.activation size 1 [(field.offset, spanFieldSize)]
    let frame := { frame with owned := temporary.allocation :: frame.owned }
    return .construct callee (.reference (.address temporary) :: arguments)
      (stack.drop argc) frame temporary (.structWithSpans size [field])
      (initStructHome memory temporary size [field] true)

/-- The temporary read after a constructor returns uses the same slot as an ordinary local. -/
def constructorSlot (kind : LocalKind) (home : Reference) : LocalSlot :=
  match kind with
  | .structWithSpans size fields => .structWithSpans size fields home
  | _ => .bytes kind home

/-- `newobj` of a class: a fresh zeroed instance of `type` with `size` bytes of fields, each
    struct-typed one in `fields` given its own zeroed allocation, passed to `constructor` as its
    receiver ahead of the `argc` arguments on the stack, and left on the caller's stack for when
    the constructor returns. -/
def constructObject (constructor argc : Nat) (type : RuntimeType) (size : Nat)
    (fields : List (Nat × Nat)) (frame : Frame) (stack : List Value) (m : Memory) :
    ExecutionResult FrameAction := do
  if stack.length < argc then .error .invalidState else
    let arguments ← (stack.take argc).reverse.mapM (callArgument frame m)
    let (object, memory) ← allocateObject m type size
    let memory ← allocateStructFields object fields memory
    let created := Value.object (.address object)
    return .call constructor (created :: arguments) (created :: stack.drop argc) memory

/-- Construction uses the linked body or the runtime model for the explicit arguments. -/
def newobjStep (link : Option CIL.Link) (method : CIL.Extraction.MethodRef)
    (body : CIL.Method) (pc : Nat) (frame : Frame) (stack : List Value) (m : Memory) :
    ExecutionResult FrameAction :=
  let argc := method.parameters.length
  let owner := method.owner
  match link with
  | some (.aggregate callee size) => constructAggregate callee argc size frame stack m
  | some (.holder callee size field) => constructHolder callee argc size field frame stack m
  | some (.object constructor bases size fields) =>
    constructObject constructor argc ⟨owner, bases⟩ size fields frame stack m
  | none => modelStep (CIL.Extraction.runtimeModel body.environment .newobj method) body pc
      frame stack m
  | _ => .error unlinkedCall

/-- The first clause of `clauses`, numbered from `index`, that satisfies `test`, with its
    number. -/
def findClause (test : CIL.ExceptionClause → Bool) :
    Nat → List CIL.ExceptionClause → Option (Nat × CIL.ExceptionClause)
  | _, [] => none
  | index, clause :: rest =>
    if test clause then some (index, clause) else findClause test (index + 1) rest

/-- A `leave` from `pc` to `target` with an empty stack: through the handler of the innermost
    finally whose protected range holds `pc` but not `target`, whose `endfinally` resumes the
    leave, or at `target` once no such finally remains. -/
def leaveFrom (body : CIL.Method) (pc target : Nat) (frame : Frame) (memory : Memory) :
    FrameAction :=
  match findClause (fun clause => clause.isFinally && clause.protects pc && !clause.protects target)
      0 body.handlers with
  | none => .next target [] frame memory
  | some (index, clause) =>
    .next clause.handlerStart []
      { frame with resumptions := (index, .leave target) :: frame.resumptions } memory

/-- `leave` at `pc` to `target`. Only `endfinally` ends a finally handler, so a leave from inside
    one to outside it is an invalid state. -/
def leaveStep (body : CIL.Method) (pc target : Nat) (frame : Frame) (memory : Memory) :
    ExecutionResult FrameAction :=
  if body.handlers.any fun clause =>
      clause.isFinally && clause.handles pc && !clause.handles target then
    .error .invalidState
  else .ok (leaveFrom body pc target frame memory)

/-- `endfinally` at `pc` ends the handler of the innermost finally that holds `pc` and resumes
    how the activation entered it: the pending `leave`, or the exception raised again. Outside a
    finally handler, or with another clause's resumption pending, the state is invalid. -/
def endFinallyStep (body : CIL.Method) (pc : Nat) (frame : Frame) (memory : Memory) :
    ExecutionResult FrameAction :=
  match findClause (fun clause => clause.isFinally && clause.handles pc) 0 body.handlers,
      frame.resumptions with
  | some (index, _), (pending, resumption) :: rest =>
    if pending != index then .error .invalidState else
    let frame := { frame with resumptions := rest }
    match resumption with
    | .leave target => .ok (leaveFrom body pc target frame memory)
    | .raise location object => .ok (.raise location object frame memory)
  | _, _ => .error .invalidState

/-- A null test of an array validates its extent without observing its allocation identity.
    `present` selects the non-null test. The other operand must be the null literal. -/
def arrayNullTest (memory : Memory) (present : Bool) (view : ArrayView)
    (other : ManagedReference) : ExecutionResult Bool := do
  if other != .null then .error .invalidState else
  let _ ← checkedAt view.reference 0 (view.validate memory)
  return (view.reference != .null) == present

/-- Executes one instruction of `body`. Instructions that would observe unspecified vector
    bits are rejected before dispatch, and a call in the arm of its link. -/
def step (body : CIL.Method) (op : CIL.Instruction) (pc : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) (m : Memory) : ExecutionResult FrameAction := do
  if unspecifiedOperands (observerCount op) stack then
    .error (.unsupported "Instruction observes unspecified vector bits") else
  -- Native table offsets, faulting arithmetic, object identity, type tests, instance fields,
  -- argument homes, `localloc`, `newarr` and `newobj` are matched apart, so neither match exceeds
  -- the 79 alternatives `split` handles.
  match op, stack with
  -- A native table offset is a byte count; the cursor keeps the table's identities.
  | .add, .scalar offset :: .methodTable table :: rest
  | .add, .methodTable table :: .scalar offset :: rest =>
    let offset ← match offset with
      | .i32 bits => .ok (bits.signExtend 64)
      | .i64 bits => .ok bits
      | _ => .error .invalidState
    let selected ← checkedAt .null nativeMethodWidth (addNativeTable table m offset)
    return .next (pc + 1) (.methodTable selected :: rest) frame m
  -- One arm per overflow-checked arithmetic constructor, flags as `checkedKind?` gives them.
  | .add_ovf, .scalar y :: .scalar x :: rest =>
    let value ← (CIL.checkedValues .add true x y).mapError ExecutionFault.arithmetic
    return .next (pc + 1) ((← checkedValue m (.scalar value)) :: rest) frame m
  | .add_ovf_un, .scalar y :: .scalar x :: rest =>
    let value ← (CIL.checkedValues .add false x y).mapError ExecutionFault.arithmetic
    return .next (pc + 1) ((← checkedValue m (.scalar value)) :: rest) frame m
  | .sub_ovf, .scalar y :: .scalar x :: rest =>
    let value ← (CIL.checkedValues .sub true x y).mapError ExecutionFault.arithmetic
    return .next (pc + 1) ((← checkedValue m (.scalar value)) :: rest) frame m
  | .sub_ovf_un, .scalar y :: .scalar x :: rest =>
    let value ← (CIL.checkedValues .sub false x y).mapError ExecutionFault.arithmetic
    return .next (pc + 1) ((← checkedValue m (.scalar value)) :: rest) frame m
  | .mul_ovf, .scalar y :: .scalar x :: rest =>
    let value ← (CIL.checkedValues .mul true x y).mapError ExecutionFault.arithmetic
    return .next (pc + 1) ((← checkedValue m (.scalar value)) :: rest) frame m
  | .mul_ovf_un, .scalar y :: .scalar x :: rest =>
    let value ← (CIL.checkedValues .mul false x y).mapError ExecutionFault.arithmetic
    return .next (pc + 1) ((← checkedValue m (.scalar value)) :: rest) frame m
  -- One arm per division constructor, flags as `divideKind?` gives them.
  | .div, .scalar y :: .scalar x :: rest =>
    let value ← (CIL.divideValues true false x y).mapError ExecutionFault.arithmetic
    return .next (pc + 1) ((← checkedValue m (.scalar value)) :: rest) frame m
  | .div_un, .scalar y :: .scalar x :: rest =>
    let value ← (CIL.divideValues false false x y).mapError ExecutionFault.arithmetic
    return .next (pc + 1) ((← checkedValue m (.scalar value)) :: rest) frame m
  | .rem, .scalar y :: .scalar x :: rest =>
    let value ← (CIL.divideValues true true x y).mapError ExecutionFault.arithmetic
    return .next (pc + 1) ((← checkedValue m (.scalar value)) :: rest) frame m
  | .rem_un, .scalar y :: .scalar x :: rest =>
    let value ← (CIL.divideValues false true x y).mapError ExecutionFault.arithmetic
    return .next (pc + 1) ((← checkedValue m (.scalar value)) :: rest) frame m
  -- Overflow-checked conversions, reading the operand as signed or as unsigned.
  | .conv_ovf target, .scalar x :: rest =>
    let value ← (CIL.convertInteger target.width target.signed false x).mapError
      ExecutionFault.arithmetic
    return .next (pc + 1) ((← checkedValue m (.scalar value)) :: rest) frame m
  | .conv_ovf_un target, .scalar x :: rest =>
    let value ← (CIL.convertInteger target.width target.signed true x).mapError
      ExecutionFault.arithmetic
    return .next (pc + 1) ((← checkedValue m (.scalar value)) :: rest) frame m
  | .ldtoken (.type type), _ => .ok (.next (pc + 1) (.typeHandle type :: stack) frame m)
  | .ceq, .runtimeType right :: .runtimeType left :: rest => do
    let same ← runtimeTypeEqual left right
    return .next (pc + 1) (.scalar (.i32 (if same then 1 else 0)) :: rest) frame m
  | .beq target, .runtimeType right :: .runtimeType left :: rest => do
    let same ← runtimeTypeEqual left right
    return .next (if same then target else pc + 1) rest frame m
  | .bne_un target, .runtimeType right :: .runtimeType left :: rest => do
    let same ← runtimeTypeEqual left right
    return .next (if same then pc + 1 else target) rest frame m
  -- Object identity and null tests; `x != null` compiles to `cgt.un` against null.
  | .ceq, .object right :: .object left :: rest =>
    let equal ← objectEqual m left right
    return .next (pc + 1) (.scalar (.i32 (if equal then 1 else 0)) :: rest) frame m
  | .beq target, .object right :: .object left :: rest =>
    let equal ← objectEqual m left right
    return .next (if equal then target else pc + 1) rest frame m
  | .bne_un target, .object right :: .object left :: rest =>
    let equal ← objectEqual m left right
    return .next (if equal then pc + 1 else target) rest frame m
  | .cgt_un, .object right :: .object left :: rest =>
    let present ← objectAboveNull m left right
    return .next (pc + 1) (.scalar (.i32 (if present then 1 else 0)) :: rest) frame m
  | .brfalse target, .object value :: rest =>
    let present ← objectNonNull m value
    return .next (if present then pc + 1 else target) rest frame m
  | .brtrue target, .object value :: rest =>
    let present ← objectNonNull m value
    return .next (if present then target else pc + 1) rest frame m
  -- A value array is an array view, while the null literal is an object.
  | .ceq, .object other :: .array view :: rest
  | .ceq, .array view :: .object other :: rest =>
    let equal ← arrayNullTest m false view other
    return .next (pc + 1) (.scalar (.i32 (if equal then 1 else 0)) :: rest) frame m
  | .beq target, .object other :: .array view :: rest
  | .beq target, .array view :: .object other :: rest =>
    let equal ← arrayNullTest m false view other
    return .next (if equal then target else pc + 1) rest frame m
  | .bne_un target, .object other :: .array view :: rest
  | .bne_un target, .array view :: .object other :: rest =>
    let equal ← arrayNullTest m false view other
    return .next (if equal then pc + 1 else target) rest frame m
  | .cgt_un, .object other :: .array view :: rest =>
    let present ← arrayNullTest m true view other
    return .next (pc + 1) (.scalar (.i32 (if present then 1 else 0)) :: rest) frame m
  -- Class type tests: null and an instance of `type` pass; another object fails the test.
  | .castclass type, .object value :: rest =>
    let result ← objectTest m type true value
    return .next (pc + 1) (.object result :: rest) frame m
  | .isinst type, .object value :: rest =>
    let result ← objectTest m type false value
    return .next (pc + 1) (.object result :: rest) frame m
  -- Instance fields, as the body's layout environment resolves them.
  | .ldfld field, _ =>
    let (memory, stack) ← fieldLoad body field stack m
    return .next (pc + 1) stack frame memory
  | .ldflda field, _ =>
    let (memory, stack) ← fieldReference body field stack m
    return .next (pc + 1) stack frame memory
  | .stfld field, _ =>
    let (memory, stack) ← fieldStore body field stack m
    return .next (pc + 1) stack frame memory
  -- An argument's home is written and addressed as the local slot it is.
  | .starg index, value :: rest =>
    let (frame, memory) ← storeArgument body index value frame m
    return .next (pc + 1) rest frame memory
  | .ldarga index, _ =>
    return .next (pc + 1) ((← addressArgument body index frame m) :: stack) frame m

  -- Dynamic frame storage, zeroed as the body's declared localsinit flag says.
  | .localloc, _ => localAllocation body.declared.initLocals pc frame stack m
  -- Static fields resolve the descriptor extraction bound to their pc.
  | .ldsfld _, _ =>
    let (memory, value) ← staticLoad body pc m
    return .next (pc + 1) (value :: stack) frame memory
  | .ldsflda _, _ | .ldtoken (.field _), _ =>
    let (memory, value) ← staticAddress body pc m
    return .next (pc + 1) (value :: stack) frame memory
  | .stsfld _, _ => .error (.unsupported "Static field store")
  -- A fresh array of the storage the layouts give its declared element type.
  | .newarr element, .scalar length :: rest =>
    let (array, memory) ← allocateElements (body.elementShape element) length m
    return .next (pc + 1) (array :: rest) frame memory
  -- Object transfers use the checked shape of the instruction's closed type operand. A span load
  -- reads a home or a span field's address as the view it holds when the load runs.
  | .ldobj type, _ =>
    let operands ← viewOperands frame m (if Extraction.spanLocal type then 1 else 0) stack
    let operands ← spanFieldOperands m (if Extraction.spanLocal type then 1 else 0) operands
    let (memory, values) ← transferObject (body.valueShape type) false operands m
    return .next (pc + 1) values frame memory
  | .stobj type, _ =>
    let (memory, values) ← transferObject (body.valueShape type) true stack m
    return .next (pc + 1) values frame memory
  | .cpobj type, _ =>
    let some size := (body.valueShape type).size? | .error (.unsupported "Typed copy width")
    let (memory, values) ← copyInitializedBytes size stack m
    return .next (pc + 1) values frame memory
  | .initobj type, _ =>
    let some size := (body.valueShape type).size? | match body.valueShape type with
      | .span => initializeSpanHome pc frame stack m
      | _ => .error (.unsupported "Initialization width")
    let (memory, values) ← initializeBytes size stack m
    return .next (pc + 1) values frame memory
  | .sizeof type, _ =>
    let some size := (body.environment.callLayouts.valueShape type).size?
      | .error (.unsupported "Object size")
    return .next (pc + 1) (.scalar (.i32 (BitVec.ofNat 32 size)) :: stack) frame m
  -- Typed element accesses take the storage the layouts give their declared element type.
  | .ldelem_any element, _ =>
    let (memory, values) ← typedElementInstruction (body.elementShape element) false stack m
    return .next (pc + 1) values frame memory
  | .stelem_any element, _ =>
    let (memory, values) ← typedElementInstruction (body.elementShape element) true stack m
    return .next (pc + 1) values frame memory
  | .ldelema element readOnly, _ =>
    let (memory, values) ← elementAddressInstruction (body.elementShape element) readOnly stack m
    return .next (pc + 1) values frame memory
  -- A call enters the body its pc links to once its method's arguments are specified.
  -- A pc with no link runs the runtime model its operand names, which checks what it observes.
  -- That model leaves no frame for a `tail.` call to retire.
  -- A pc that links a catalog runs `String.Create`, which enters its callback.
  | .call method prefixes, _ =>
    match body.linkAt pc with
    | none =>
      if prefixes.tail then .error unlinkedCall else
        modelStep (CIL.Extraction.runtimeModel body.environment .call method) body pc frame stack m
    | some link => observedCall method.argumentCount stack fun _ => do
      match link with
      | .direct callee =>
        if prefixes.tail then
          if stack.length != method.argumentCount then .error .invalidState else
            return .tailCall callee (← stack.reverse.mapM (callArgument frame m)) m
        else if stack.length < method.argumentCount then .error .invalidState else
          let arguments ← (stack.take method.argumentCount).reverse.mapM (callArgument frame m)
          return .call callee arguments (stack.drop method.argumentCount) m
      | .indirect catalog => callbackCall method catalog prefixes.tail pc frame stack m
      | _ => .error unlinkedCall
  -- A construction allocates what the link at its pc states and enters the constructor it names.
  | .newobj constructor, _ =>
    newobjStep (body.linkAt pc) constructor body pc frame stack m
  -- A hole faults on every stack.
  | .unadmitted _, _ => .error (.unsupported "Opcode not admitted")
  | _, _ =>
  match op, stack with
  | .ldftn identity signature, _ =>
    return .next (pc + 1) (.methodPointer ⟨signature, some identity⟩ :: stack) frame m
  | .calli signature tail, _ => calliStep signature tail (body.linkAt pc) frame stack m
  | .add, .scalar _ :: .reference _ :: _
  | .add, .reference _ :: .scalar _ :: _
  | .add, .scalar _ :: .readOnlyReference _ :: _
  | .add, .readOnlyReference _ :: .scalar _ :: _ =>
    let (memory, values) ← referenceAddInstruction 1 true stack m
    return .next (pc + 1) values frame memory
  | .sub, .scalar _ :: .reference _ :: _
  | .sub, .scalar _ :: .readOnlyReference _ :: _ => referenceSubtractCall pc frame stack m
  | .sub, .reference right :: .reference left :: rest
  | .sub, .reference right :: .readOnlyReference left :: rest
  | .sub, .readOnlyReference right :: .reference left :: rest
  | .sub, .readOnlyReference right :: .readOnlyReference left :: rest =>
    let result ← referenceDifference m left right
    return .next (pc + 1) (.scalar (.i64 result) :: rest) frame m
  | .clt_un, .reference _ :: .reference _ :: _
  | .clt_un, .reference _ :: .readOnlyReference _ :: _
  | .clt_un, .readOnlyReference _ :: .reference _ :: _
  | .clt_un, .readOnlyReference _ :: .readOnlyReference _ :: _ =>
    referenceCompareCall .less pc frame stack m
  | .cgt_un, .reference _ :: .reference _ :: _
  | .cgt_un, .reference _ :: .readOnlyReference _ :: _
  | .cgt_un, .readOnlyReference _ :: .reference _ :: _
  | .cgt_un, .readOnlyReference _ :: .readOnlyReference _ :: _ =>
    referenceCompareCall .greater pc frame stack m
  | .blt_un target, .reference right :: .reference left :: rest
  | .blt_un target, .reference right :: .readOnlyReference left :: rest
  | .blt_un target, .readOnlyReference right :: .reference left :: rest
  | .blt_un target, .readOnlyReference right :: .readOnlyReference left :: rest =>
    let less ← referenceLess m left right
    return .next (if less then target else pc + 1) rest frame m
  | .bge_un target, .reference right :: .reference left :: rest
  | .bge_un target, .reference right :: .readOnlyReference left :: rest
  | .bge_un target, .readOnlyReference right :: .reference left :: rest
  | .bge_un target, .readOnlyReference right :: .readOnlyReference left :: rest =>
    let less ← referenceLess m left right
    return .next (if less then pc + 1 else target) rest frame m
  | .bgt_un target, .reference right :: .reference left :: rest
  | .bgt_un target, .reference right :: .readOnlyReference left :: rest
  | .bgt_un target, .readOnlyReference right :: .reference left :: rest
  | .bgt_un target, .readOnlyReference right :: .readOnlyReference left :: rest =>
    let less ← referenceLess m right left
    return .next (if less then target else pc + 1) rest frame m
  | .ble_un target, .reference right :: .reference left :: rest
  | .ble_un target, .reference right :: .readOnlyReference left :: rest
  | .ble_un target, .readOnlyReference right :: .reference left :: rest
  | .ble_un target, .readOnlyReference right :: .readOnlyReference left :: rest =>
    let less ← referenceLess m right left
    return .next (if less then pc + 1 else target) rest frame m
  -- Reference observations preserve memory and do not grant byte access authority.
  | .brfalse target, .array view :: rest =>
    let present ← arrayNullTest m true view .null
    return .next (if present then pc + 1 else target) rest frame m
  | .brtrue target, .array view :: rest =>
    let present ← arrayNullTest m true view .null
    return .next (if present then target else pc + 1) rest frame m
  | .brfalse target, .reference value :: rest
  | .brfalse target, .readOnlyReference value :: rest =>
    let present ← referenceNonNull m value
    return .next (if present then pc + 1 else target) rest frame m
  | .brtrue target, .reference value :: rest
  | .brtrue target, .readOnlyReference value :: rest =>
    let present ← referenceNonNull m value
    return .next (if present then target else pc + 1) rest frame m
  | .ceq, .reference _ :: .reference _ :: _
  | .ceq, .reference _ :: .readOnlyReference _ :: _
  | .ceq, .readOnlyReference _ :: .reference _ :: _
  | .ceq, .readOnlyReference _ :: .readOnlyReference _ :: _ =>
    referenceCompareCall .same pc frame stack m
  | .beq target, .reference right :: .reference left :: rest
  | .beq target, .reference right :: .readOnlyReference left :: rest
  | .beq target, .readOnlyReference right :: .reference left :: rest
  | .beq target, .readOnlyReference right :: .readOnlyReference left :: rest =>
    let equal ← referenceEqual m left right
    return .next (if equal then target else pc + 1) rest frame m
  | .bne_un target, .reference right :: .reference left :: rest
  | .bne_un target, .reference right :: .readOnlyReference left :: rest
  | .bne_un target, .readOnlyReference right :: .reference left :: rest
  | .bne_un target, .readOnlyReference right :: .readOnlyReference left :: rest =>
    let equal ← referenceEqual m left right
    return .next (if equal then pc + 1 else target) rest frame m
  | .ldarg index, _ =>
    return .next (pc + 1) ((← loadArgument body index args frame m) :: stack) frame m
  | .ldloc i, _ =>
    let some slot := frame.locals[i]? | .error .invalidState
    return .next (pc + 1) ((← loadLocal m slot) :: stack) frame m
  | .ldloca i, _ =>
    let some slot := frame.locals[i]? | .error .invalidState
    return .next (pc + 1) ((← localAddress m i slot) :: stack) frame m
  | .stloc i, value :: rest =>
    let some slot := frame.locals[i]? | .error .invalidState
    let (slot, memory) ← storeLocal m slot value
    return .next (pc + 1) rest { frame with locals := frame.locals.set i slot } memory
  -- Each receiver call and construction reads the method it enters from the link of its pc.
  | .callvirt method, _ =>
    let argc := method.argumentCount
    match body.linkAt pc with
    | none =>
      modelStep (CIL.Extraction.runtimeModel body.environment .callvirt method)
        body pc frame stack m
    | some (.direct callee) =>
      if stack.length < argc then .error .invalidState else
        let arguments ← (stack.take argc).reverse.mapM (callArgument frame m)
        -- The receiver is the deepest argument; anything but an object reference is ill-typed.
        match arguments with
        | .object (.address _) :: _ => return .call callee arguments (stack.drop argc) m
        | .object .null :: _ => .error (.thrown .nullReference)
        | _ => .error .invalidState
    | some (.virtual targets) =>
      if stack.length < argc then .error .invalidState else
        let arguments ← (stack.take argc).reverse.mapM (callArgument frame m)
        match arguments with
        | .object (.address receiver) :: _ =>
          return .call (← virtualTarget m targets receiver) arguments (stack.drop argc) m
        | .object .null :: _ => .error (.thrown .nullReference)
        | _ => .error .invalidState
    | _ => .error unlinkedCall
  | .cpblk alignment, _ => do
    let (memory, values) ← copyBlockBytes alignment stack m
    return .next (pc + 1) values frame memory
  | .initblk alignment, _ => do
    let (memory, values) ← initBlockBytes alignment stack m
    return .next (pc + 1) values frame memory
  | .ldstr text, _ => do
    let (memory, values) ← stringLiteralInstruction text stack m
    return .next (pc + 1) values frame memory
  | .newString, _ => do
    let (object, memory) ← newString m
    return .next (pc + 1) (.object (.address object) :: stack) frame memory
  | .throw folded, _ => .error (match folded with
    | some exception => .thrown exception
    | none => throwFault m stack)
  | .ret, _ => returnFrom body.returnNarrow body.returnsValue stack m
  -- Protected ranges are left by `leave`, and a finally handler ends at `endfinally`.
  | .leave target, _ => leaveStep body pc target frame m
  | .endfinally, _ => endFinallyStep body pc frame m
  | _, _ =>
    match pureArity op with
    | some argc =>
      if stack.length < argc then .error .invalidState else
        let values ← scalars (stack.take argc)
        let some (.next target result _) :=
          CIL.step op false none pc values (fun _ => none) body.profile
            | .error .invalidState
        let result ← (result.map Value.scalar).mapM (checkedValue m)
        return .next target (result ++ stack.drop argc) frame m
    | none =>
      let (memory, values) ← instruction op stack m
      return .next (pc + 1) values frame memory

/-- The exception that unwinds the stack, as a typed catch sees it. -/
inductive RaisedException where
  /-- The live object an explicit stack throw raised. -/
  | object (reference : Reference)
  /-- An exception the runtime makes for a faulting instruction. It gets storage only when a
      catch receives it. -/
  | runtime (exception : FaultException)
  deriving DecidableEq, Repr

/-- The state execution stopped in: where it stopped, the memory there, the memory after leaving
    every activation the invocation entered, and the exception raised, when the model knows its
    object or that the runtime makes one. -/
structure FaultState where
  location : LocatedFault
  memory : Memory
  /-- Storage after exiting all frames entered by this invocation. -/
  unwoundMemory : Memory
  raised : Option RaisedException

/-- The object an explicit stack throw raised. -/
def FaultState.exceptionObject (fault : FaultState) : Option Reference :=
  match fault.raised with
  | some (.object reference) => some reference
  | _ => none

/-- Expire the storage of the caller a fault has just left. -/
def FaultState.unwind (frame : Frame) (fault : FaultState) : FaultState :=
  { fault with unwoundMemory := leaveFrame frame fault.unwoundMemory }

/-- The live object at offset 0 that an explicit stack throw raises; `none` for any other
    instruction or operand. -/
def thrownReference (memory : Memory) : CIL.Instruction → List Value → Option Reference
  | .throw none, .object (.address reference) :: _ =>
    match runtimeTypeOf memory reference with
    | .ok _ => if reference.offset = 0 then some reference else none
    | .error _ => none
  | _, _ => none

/-- The exception that `operation` at `pc` of `body` raises on `stack` with `fault`: the thrown
    `object`, or the one the runtime makes for a checked arithmetic fault or an access through a
    null address. An `endfinally` raises again only what entered its handler, so its null
    dereference was such an access. -/
def raisedException (body : CIL.Method) (pc : Nat) (operation : CIL.Instruction)
    (stack : List Value) (fault : ExecutionFault) (object : Option Reference) :
    Option RaisedException :=
  match object, fault with
  | some reference, _ => some (.object reference)
  | none, .arithmetic .overflow => some (.runtime .overflow)
  | none, .arithmetic .divideByZero => some (.runtime .divideByZero)
  | none, .memory .nullDereference _ _ =>
    if (operation matches .endfinally) || accessesNull body pc operation stack then
      some (.runtime .nullReference)
    else none
  | none, _ => none

/-- A raised exception keeps the object its throw supplied, and adds none. -/
@[simp] theorem exceptionObject_raisedException (body : CIL.Method) (pc : Nat)
    (operation : CIL.Instruction) (stack : List Value) (location : LocatedFault)
    (memory unwound : Memory) (object : Option Reference) :
    FaultState.exceptionObject
      ⟨location, memory, unwound, raisedException body pc operation stack location.fault object⟩ =
        object := by
  cases object with
  | some => rfl
  | none =>
    unfold raisedException
    split
    · contradiction
    · rfl
    · rfl
    · generalize ((operation matches .endfinally) || accessesNull body pc operation stack) =
        accessed
      cases accessed <;> rfl
    · rfl

#print axioms exceptionObject_raisedException

/-- Whether a catch of class `type` takes the raised exception. -/
def RaisedException.caughtBy (memory : Memory) (type : CIL.Extraction.TypeExpr) :
    RaisedException → ExecutionResult Bool
  | .object reference => catchesObject memory type reference
  | .runtime exception => exception.caughtBy type

/-- The object a catch handler receives: the thrown one, or a fresh one for an exception the
    runtime makes. -/
def RaisedException.receive (memory : Memory) :
    RaisedException → ExecutionResult (Reference × Memory)
  | .object reference => .ok (reference, memory)
  | .runtime exception => allocateFaultException memory exception

/-- The handler of the activation that a raised exception enters. -/
inductive HandlerEntry where
  /-- The catch handler at `start`, which receives the `raised` exception. -/
  | catch (start : Nat) (raised : RaisedException)
  /-- The handler at `start` of the finally clause numbered `index`. -/
  | finally (index start : Nat)

/-- The handler of `clauses`, numbered from `index`, that an exception raised at `pc` enters:
    that of the first clause whose protected range holds `pc` and that is a finally, or a catch
    of the class of the `raised` exception. A catch cannot test an exception of unknown object. -/
def handlerFor (memory : Memory) (raised : Option RaisedException) (pc : Nat) :
    Nat → List CIL.ExceptionClause → ExecutionResult (Option HandlerEntry)
  | _, [] => .ok none
  | index, clause :: rest =>
    if !clause.protects pc then handlerFor memory raised pc (index + 1) rest else
    match clause.kind, raised with
    | .finally, _ => .ok (some (.finally index clause.handlerStart))
    | .catch type, some exception => do
      if ← exception.caughtBy memory type then
        .ok (some (.catch clause.handlerStart exception))
      else handlerFor memory raised pc (index + 1) rest
    | .catch _, none => .error (.unsupported "Exception without an object at a typed catch")

/-- `frame` without the pending resumptions of the finally handlers that hold `pc` but not
    `target`: an exception raised in a finally handler abandons what it would resume. -/
def exitHandlers (body : CIL.Method) (pc target : Nat) (frame : Frame) : Frame :=
  { frame with resumptions := frame.resumptions.filter fun (index, _) =>
      match body.handlers[index]? with
      | some clause => !(clause.handles pc && !clause.handles target)
      | none => true }

/-- The stopped state a fault without an exception object leaves at a protected `pc`: the
    runtime would raise an exception there that handlers see, which the model does not build. -/
def unraisedAt (method pc : Nat) (frame : Frame) (memory : Memory) : FaultState :=
  ⟨⟨method, pc, .unsupported "Fault without an exception object in a protected range"⟩, memory,
    leaveFrame frame memory, none⟩

/-- How the activation of `method`, running `body` at `pc` in `frame`, meets the stopped state
    `state`: it resumes in the handler that takes the raised exception, a finally handler recording
    the exception to raise again, or `state` leaves it. The handler starts with `memory`, to which
    a catch of an exception the runtime makes adds its object; without room for that object the
    outcome is inconclusive. Fuel exhaustion, an invalid state and an unmodelled operation pass
    every handler. Any other fault that raises no known exception is inconclusive at a protected
    pc, since the runtime would raise one there. -/
def recover (method : Nat) (body : CIL.Method) (pc : Nat) (frame : Frame) (memory : Memory)
    (state : FaultState) : Except FaultState (Nat × List Value × Frame × Memory) :=
  if body.unprotectedAt pc then .error state else
  match state.location.fault, state.raised with
  | .fuelExhausted, _ | .invalidState, _ | .unsupported _, none => .error state
  | .thrown _, _ | .thrownClass _, _ | .arithmetic _, _ | .unsupported _, some _
  | .memory .., some _ =>
    match handlerFor memory state.raised pc 0 body.handlers with
    | .error fault => .error ⟨⟨method, pc, fault⟩, memory, leaveFrame frame memory, none⟩
    | .ok none => .error state
    | .ok (some (.catch start raised)) =>
      match raised.receive memory with
      | .error _ => .error (unraisedAt method pc frame memory)
      | .ok (object, received) =>
        .ok (start, [.object (.address object)], exitHandlers body pc start frame, received)
    | .ok (some (.finally index start)) =>
      let frame := exitHandlers body pc start frame
      .ok (start, [], { frame with resumptions :=
        (index, .raise state.location state.exceptionObject) :: frame.resumptions }, memory)
  | _, _ => .error (unraisedAt method pc frame memory)

/-- A checked step can suspend before the execution loop consumes its action. The original
    operands and memory let a selected handler retain a class field's receiver. -/
abbrev ExecutionBackend (Computation : Type → Type) :=
  Nat → Nat → CIL.Instruction → Frame → List Value → Memory → ExecutionResult FrameAction →
    Computation (ExecutionResult FrameAction)

/-- Ordinary execution consumes each checked step immediately. -/
def ordinaryExecution : ExecutionBackend Id := fun _ _ _ _ _ _ result => result

/-- Execute checked actions through one call, return, construction and exception-handling loop.
    Fuel retains the recursive accounting of ordinary execution, including the caller's budget
    when a callee returns. The backend supplies no alternative managed-call semantics. -/
def runExecution [Monad Computation] (backend : ExecutionBackend Computation)
    (lookup : Nat → Option CIL.Method) :
    Nat → Nat → Nat → List Value → Frame → List Value → Memory →
      ExceptT FaultState Computation (Memory × List Value)
  | 0, method, pc, _, frame, _, memory =>
    throw ⟨⟨method, pc, .fuelExhausted⟩, memory, leaveFrame frame memory, none⟩
  | fuel + 1, method, pc, args, frame, stack, memory => do
    let some body := lookup method |
      throw ⟨⟨method, pc, .invalidState⟩, memory, leaveFrame frame memory, none⟩
    let some operation := body.code[pc]? |
      throw ⟨⟨method, pc, .invalidState⟩, memory, leaveFrame frame memory, none⟩
    match ← ExceptT.lift
        (backend method pc operation frame stack memory
          (step body operation pc args frame stack memory)) with
    | .error fault =>
      let (target, values, nextFrame, updated) ← liftM
        (recover method body pc frame memory
          ⟨⟨method, pc, fault⟩, memory, leaveFrame frame memory,
            raisedException body pc operation stack fault
              (thrownReference memory operation stack)⟩)
      runExecution backend lookup fuel method target args nextFrame values updated
    | .ok (.next target stack frame memory) =>
      runExecution backend lookup fuel method target args frame stack memory
    | .ok (.raise location object frame memory) =>
      let (target, values, nextFrame, updated) ← liftM
        (recover method body pc frame memory ⟨location, memory, leaveFrame frame memory,
          raisedException body pc operation stack location.fault object⟩)
      runExecution backend lookup fuel method target args nextFrame values updated
    | .ok (.call callee arguments rest memory) =>
      let some child := lookup callee |
        throw ⟨⟨method, pc, .invalidState⟩, memory, leaveFrame frame memory, none⟩
      let (childFrame, entered) ← liftM ((enterFrame child arguments memory).mapError
        fun fault => (⟨⟨method, pc, fault⟩, memory, leaveFrame frame memory, none⟩ : FaultState))
      match ← ExceptT.lift
          (runExecution backend lookup fuel callee 0 arguments childFrame [] entered).run with
      | .ok (updated, values) =>
        runExecution backend lookup fuel method (pc + 1) args frame (values ++ rest) updated
      | .error state =>
        let (target, values, nextFrame, updated) ← liftM
          (recover method body pc frame state.unwoundMemory (state.unwind frame))
        runExecution backend lookup fuel method target args nextFrame values updated
    | .ok (.tailCall callee arguments memory) =>
      let some child := lookup callee |
        throw ⟨⟨method, pc, .invalidState⟩, memory, leaveFrame frame memory, none⟩
      if child.returnsValue != body.returnsValue then
        throw ⟨⟨method, pc, .invalidState⟩, memory, leaveFrame frame memory, none⟩
      else
        let updated := leaveFrame frame memory
        let checked ← liftM ((arguments.mapM (checkedValue updated)).mapError
          fun fault => (⟨⟨method, pc, fault⟩, updated, updated, none⟩ : FaultState))
        let (childFrame, entered) ← liftM ((enterFrame child checked updated).mapError
          fun fault => (⟨⟨method, pc, fault⟩, updated, updated, none⟩ : FaultState))
        runExecution backend lookup fuel callee 0 checked childFrame [] entered
    | .ok (.construct callee arguments rest frame temporary kind memory) =>
      let some child := lookup callee |
        throw ⟨⟨method, pc, .invalidState⟩, memory, leaveFrame frame memory, none⟩
      let (childFrame, entered) ← liftM ((enterFrame child arguments memory).mapError
        fun fault => (⟨⟨method, pc, fault⟩, memory, leaveFrame frame memory, none⟩ : FaultState))
      match ← ExceptT.lift
          (runExecution backend lookup fuel callee 0 arguments childFrame [] entered).run with
      | .error state =>
        let (target, values, nextFrame, updated) ← liftM
          (recover method body pc frame state.unwoundMemory (state.unwind frame))
        runExecution backend lookup fuel method target args nextFrame values updated
      | .ok (updated, values) =>
        if !values.isEmpty then
          throw ⟨⟨method, pc, .invalidState⟩, updated, leaveFrame frame updated, none⟩
        else
          let value ← liftM ((loadLocal updated (constructorSlot kind temporary)).mapError
            fun fault =>
              (⟨⟨method, pc, fault⟩, updated, leaveFrame frame updated, none⟩ : FaultState))
          runExecution backend lookup fuel method (pc + 1) args frame (value :: rest) updated
    | .ok (.returned values memory) =>
      let updated := leaveFrame frame memory
      let checked ← liftM ((values.mapM (checkedValue updated)).mapError
        fun fault => (⟨⟨method, pc, fault⟩, updated, updated, none⟩ : FaultState))
      return (updated, checked)

/-- Enter the shared executor through the original argument and frame checks. -/
def invokeExecution [Monad Computation] (backend : ExecutionBackend Computation)
    (lookup : Nat → Option CIL.Method) (fuel method : Nat) (args : List Value) (memory : Memory) :
    ExceptT FaultState Computation (Memory × List Value) := do
  let some body := lookup method |
    throw (⟨⟨method, 0, .invalidState⟩, memory, memory, none⟩ : FaultState)
  let checked ← liftM ((args.mapM (checkedValue memory)).mapError
    fun fault => (⟨⟨method, 0, fault⟩, memory, memory, none⟩ : FaultState))
  let (frame, entered) ← liftM ((enterFrame body checked memory).mapError
    fun fault => (⟨⟨method, 0, fault⟩, memory, memory, none⟩ : FaultState))
  runExecution backend lookup fuel method 0 checked frame [] entered

/-- Execute the methods `lookup` supplies, stopping in the state a fault leaves. An exception
    meets the handlers of each activation it leaves through `recover`, innermost first.
    Constructor storage belongs to its caller, so expiration of the constructor's private frame
    does not destroy the value being constructed. Static instructions use extraction-bound field
    identities and readonly allocation storage. -/
def runFaulting (lookup : Nat → Option CIL.Method) (fuel method pc : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) (memory : Memory) :
    Except FaultState (Memory × List Value) :=
  runExecution ordinaryExecution lookup fuel method pc args frame stack memory

/-- The ordinary specialization's recursive equations, without exposing its computation monad. -/
theorem runFaulting_succ (lookup : Nat → Option CIL.Method) (fuel method pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (memory : Memory) :
    runFaulting lookup (fuel + 1) method pc args frame stack memory =
      (do
        let some body := lookup method |
          .error ⟨⟨method, pc, .invalidState⟩, memory, leaveFrame frame memory, none⟩
        let some operation := body.code[pc]? |
          .error ⟨⟨method, pc, .invalidState⟩, memory, leaveFrame frame memory, none⟩
        match step body operation pc args frame stack memory with
        | .error fault =>
          let (target, values, nextFrame, updated) ← recover method body pc frame memory
            ⟨⟨method, pc, fault⟩, memory, leaveFrame frame memory,
              raisedException body pc operation stack fault
                (thrownReference memory operation stack)⟩
          runFaulting lookup fuel method target args nextFrame values updated
        | .ok (.next target values nextFrame updated) =>
          runFaulting lookup fuel method target args nextFrame values updated
        | .ok (.raise location object nextFrame updated) =>
          let (target, values, recovered, final) ← recover method body pc nextFrame updated
            ⟨location, updated, leaveFrame nextFrame updated,
              raisedException body pc operation stack location.fault object⟩
          runFaulting lookup fuel method target args recovered values final
        | .ok (.call callee arguments rest updated) =>
          let some child := lookup callee |
            .error ⟨⟨method, pc, .invalidState⟩, updated, leaveFrame frame updated, none⟩
          let (childFrame, entered) ← (enterFrame child arguments updated).mapError
            fun fault => ⟨⟨method, pc, fault⟩, updated, leaveFrame frame updated, none⟩
          match runFaulting lookup fuel callee 0 arguments childFrame [] entered with
          | .ok (final, values) =>
            runFaulting lookup fuel method (pc + 1) args frame (values ++ rest) final
          | .error state =>
            let (target, values, recovered, final) ←
              recover method body pc frame state.unwoundMemory (state.unwind frame)
            runFaulting lookup fuel method target args recovered values final
        | .ok (.tailCall callee arguments updated) =>
          let some child := lookup callee |
            .error ⟨⟨method, pc, .invalidState⟩, updated, leaveFrame frame updated, none⟩
          if child.returnsValue != body.returnsValue then
            .error ⟨⟨method, pc, .invalidState⟩, updated, leaveFrame frame updated, none⟩
          else
            let final := leaveFrame frame updated
            let values ← (arguments.mapM (checkedValue final)).mapError
              fun fault => ⟨⟨method, pc, fault⟩, final, final, none⟩
            let (childFrame, entered) ← (enterFrame child values final).mapError
              fun fault => ⟨⟨method, pc, fault⟩, final, final, none⟩
            runFaulting lookup fuel callee 0 values childFrame [] entered
        | .ok (.construct callee arguments rest nextFrame temporary kind updated) =>
          let some child := lookup callee |
            .error ⟨⟨method, pc, .invalidState⟩, updated, leaveFrame nextFrame updated, none⟩
          let (childFrame, entered) ← (enterFrame child arguments updated).mapError
            fun fault => ⟨⟨method, pc, fault⟩, updated, leaveFrame nextFrame updated, none⟩
          match runFaulting lookup fuel callee 0 arguments childFrame [] entered with
          | .error state =>
            let (target, values, recovered, final) ←
              recover method body pc nextFrame state.unwoundMemory (state.unwind nextFrame)
            runFaulting lookup fuel method target args recovered values final
          | .ok (final, values) =>
            if !values.isEmpty then
              .error ⟨⟨method, pc, .invalidState⟩, final, leaveFrame nextFrame final, none⟩
            else
              let value ← (loadLocal final (constructorSlot kind temporary)).mapError
                fun fault => ⟨⟨method, pc, fault⟩, final, leaveFrame nextFrame final, none⟩
              runFaulting lookup fuel method (pc + 1) args nextFrame (value :: rest) final
        | .ok (.returned values updated) =>
          let final := leaveFrame frame updated
          let checked ← (values.mapM (checkedValue final)).mapError
            fun fault => ⟨⟨method, pc, fault⟩, final, final, none⟩
          return (final, checked)) := by
  unfold runFaulting
  rw [runExecution]
  dsimp only [ordinaryExecution, ExceptT.lift, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, Bind.bind, Pure.pure, Functor.map,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, MonadExceptOf.throw,
    Except.bind, Except.pure, Except.mapError, id]
  repeat' (split <;> try simp_all only [])
  all_goals rfl

#print axioms runFaulting_succ

/-- An empty ordinary budget expires the active frame without evaluating an instruction. -/
theorem runFaulting_zero (lookup : Nat → Option CIL.Method) (method pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (memory : Memory) :
    runFaulting lookup 0 method pc args frame stack memory =
      .error ⟨⟨method, pc, .fuelExhausted⟩, memory, leaveFrame frame memory, none⟩ := rfl

#print axioms runFaulting_zero

/-- Calls the method `lookup` gives at `method` with checked `args` in a fresh frame, stopping
    in the state a fault leaves. -/
def invokeFaulting (lookup : Nat → Option CIL.Method) (fuel method : Nat) (args : List Value)
    (m : Memory) : Except FaultState (Memory × List Value) :=
  invokeExecution ordinaryExecution lookup fuel method args m

/-- Ordinary frame entry exposes no computation-monad details to invocation proofs. -/
theorem invokeFaulting_eq (lookup : Nat → Option CIL.Method) (fuel method : Nat)
    (args : List Value) (memory : Memory) :
    invokeFaulting lookup fuel method args memory = (do
      let some body := lookup method | .error ⟨⟨method, 0, .invalidState⟩, memory, memory, none⟩
      let checked ← (args.mapM (checkedValue memory)).mapError
        fun fault => ⟨⟨method, 0, fault⟩, memory, memory, none⟩
      let (frame, entered) ← (enterFrame body checked memory).mapError
        fun fault => ⟨⟨method, 0, fault⟩, memory, memory, none⟩
      runFaulting lookup fuel method 0 checked frame [] entered) := by
  unfold invokeFaulting invokeExecution runFaulting
  dsimp only [ordinaryExecution, ExceptT.lift, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, Bind.bind, Pure.pure, Functor.map,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, MonadExceptOf.throw,
    Except.bind, Except.pure, Except.mapError, id]
  repeat' (split <;> try simp_all only [])
  all_goals rfl

#print axioms invokeFaulting_eq

/-- Execute with the public located-fault observation. -/
def runWith (lookup : Nat → Option CIL.Method) (fuel method pc : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) (memory : Memory) :
    Except LocatedFault (Memory × List Value) :=
  (runFaulting lookup fuel method pc args frame stack memory).mapError FaultState.location

/-- Enter with the public located-fault observation. -/
def invokeWith (lookup : Nat → Option CIL.Method) (fuel method : Nat) (args : List Value)
    (m : Memory) : Except LocatedFault (Memory × List Value) :=
  (invokeFaulting lookup fuel method args m).mapError FaultState.location

/-- Enter the same checked program and retain the failure state needed by handlers. -/
def invokeWithFaultState (program : CIL.Program) :=
  invokeFaulting (program[·]?)

/-- The interpreter over `program`, reading each method by its index in the list. A proof that
    evaluates it rewrites by `run_eq_runWith` to read an index of the program instead. -/
def run (program : CIL.Program) : Nat → Nat → Nat → List Value → Frame → List Value → Memory →
    Except LocatedFault (Memory × List Value) :=
  runWith (program[·]?)

/-- Calls `method` of `program` with checked `args` in a fresh frame. -/
def invoke (program : CIL.Program) (fuel method : Nat) (args : List Value) (m : Memory) :
    Except LocatedFault (Memory × List Value) :=
  invokeWith (program[·]?) fuel method args m

/-- Projecting a fault state to its location recovers ordinary invocation for every program. -/
theorem invokeWithFaultState_location (program : CIL.Program) (fuel method : Nat)
    (args : List Value) (memory : Memory) :
    (invokeWithFaultState program fuel method args memory).mapError FaultState.location =
      invoke program fuel method args memory := rfl
#print axioms invokeWithFaultState_location

/-- A checked execution with a decidable result can be compared by its fault or return value. -/
instance {α : Type} [DecidableEq α] : DecidableEq (Except LocatedFault α)
  | .ok left, .ok right => decidable_of_iff (left = right) ⟨congrArg _, Except.ok.inj⟩
  | .error left, .error right =>
    decidable_of_iff (left = right) ⟨congrArg _, Except.error.inj⟩
  | .ok _, .error _ | .error _, .ok _ => isFalse (by intro equal; cases equal)

/-- Out of fuel, `run` stops at the method and pc it would execute. -/
theorem run_zero (program : CIL.Program) (method pc : Nat) (args : List Value) (frame : Frame)
    (stack : List Value) (memory : Memory) :
    run program 0 method pc args frame stack memory = .error ⟨method, pc, .fuelExhausted⟩ := rfl

#print axioms run_zero

/-- At a pc no clause protects, every stopped state leaves the activation unchanged. -/
theorem recover_of_unprotected {method : Nat} {body : CIL.Method} {pc : Nat}
    (unprotected : body.unprotectedAt pc = true) (frame : Frame) (memory : Memory)
    (state : FaultState) : recover method body pc frame memory state = .error state := by
  simp [recover, unprotected]

#print axioms recover_of_unprotected

/-- No method of `program` has an exception clause, so every fault leaves its activation. -/
def HandlerFree (program : CIL.Program) : Prop :=
  ∀ body ∈ program, body.handlers = []

/-- In a program without exception clauses no clause protects any pc. -/
theorem HandlerFree.unprotected {program : CIL.Program} (free : HandlerFree program)
    (method pc : Nat) : (program[method]?).all (·.unprotectedAt pc) = true := by
  cases found : program[method]? with
  | none => rfl
  | some body =>
    simp [CIL.Method.unprotectedAt, free body (List.mem_of_getElem? found)]

#print axioms HandlerFree.unprotected

/-- A found body that no clause protects at `pc` leaves a fault there to the caller. -/
theorem unprotected_of_found {program : CIL.Program} {method pc : Nat} {body : CIL.Method}
    (found : program[method]? = some body) (unprotected : body.unprotectedAt pc = true) :
    (program[method]?).all (·.unprotectedAt pc) = true := by
  simp [found, unprotected]

#print axioms unprotected_of_found

/-- Discharges `body.unprotectedAt pc = true` from a premise in scope or by evaluation. -/
macro "unprotected_at" : tactic => `(tactic| first | assumption | rfl)

/-- `runWith` takes one step at a pc of a method no exception clause protects. -/
theorem runWith_succ (lookup : Nat → Option CIL.Method) (fuel method pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (memory : Memory)
    (unprotected : (lookup method).all (·.unprotectedAt pc) = true) :
    runWith lookup (fuel + 1) method pc args frame stack memory = (do
      let some body := lookup method | .error ⟨method, pc, .invalidState⟩
      let some op := body.code[pc]? | .error ⟨method, pc, .invalidState⟩
      let action ← (step body op pc args frame stack memory).mapError
        fun fault => ⟨method, pc, fault⟩
      match action with
      | .next target stack frame memory => runWith lookup fuel method target args frame stack memory
      | .raise location _ _ _ => .error location
      | .call callee arguments rest memory =>
        let some child := lookup callee | .error ⟨method, pc, .invalidState⟩
        let (childFrame, memory) ← (enterFrame child arguments memory).mapError
          fun fault => ⟨method, pc, fault⟩
        let (memory, result) ← runWith lookup fuel callee 0 arguments childFrame [] memory
        runWith lookup fuel method (pc + 1) args frame (result ++ rest) memory
      | .tailCall callee arguments memory =>
        let some child := lookup callee | .error ⟨method, pc, .invalidState⟩
        if child.returnsValue != body.returnsValue then .error ⟨method, pc, .invalidState⟩ else
          let memory := leaveFrame frame memory
          let arguments ← (arguments.mapM (checkedValue memory)).mapError
            fun fault => ⟨method, pc, fault⟩
          let (childFrame, memory) ← (enterFrame child arguments memory).mapError
            fun fault => ⟨method, pc, fault⟩
          runWith lookup fuel callee 0 arguments childFrame [] memory
      | .construct callee arguments rest frame temporary kind memory =>
        let some child := lookup callee | .error ⟨method, pc, .invalidState⟩
        let (childFrame, memory) ← (enterFrame child arguments memory).mapError
          fun fault => ⟨method, pc, fault⟩
        let (memory, result) ← runWith lookup fuel callee 0 arguments childFrame [] memory
        if !result.isEmpty then .error ⟨method, pc, .invalidState⟩ else
          let value ← (loadLocal memory (constructorSlot kind temporary)).mapError
            fun fault => ⟨method, pc, fault⟩
          runWith lookup fuel method (pc + 1) args frame (value :: rest) memory
      | .returned result memory =>
        let memory := leaveFrame frame memory
        let result ← (result.mapM (checkedValue memory)).mapError
          fun fault => ⟨method, pc, fault⟩
        return (memory, result)) := by
  unfold runWith
  rw [runFaulting_succ]
  cases found : lookup method with
  | none => rfl
  | some body =>
    have free : body.unprotectedAt pc = true := by simpa [found] using unprotected
    dsimp only
    cases fetched : body.code[pc]? with
    | none => rfl
    | some op =>
      dsimp only
      cases stepped : step body op pc args frame stack memory with
      | error fault => dsimp only; rw [recover_of_unprotected free]; rfl
      | ok action =>
        cases action with
        | next => rfl
        | raise => dsimp only; rw [recover_of_unprotected free]; rfl
        | call callee arguments rest updated =>
          dsimp only [Except.mapError, Bind.bind, Except.bind]
          cases lookup callee with
          | none => rfl
          | some child =>
            dsimp only
            cases enterFrame child arguments updated with
            | error => rfl
            | ok entered =>
              dsimp only
              cases runFaulting lookup fuel callee 0 arguments entered.1 [] entered.2 with
              | error state => dsimp only; rw [recover_of_unprotected free]; rfl
              | ok => rfl
        | tailCall callee arguments updated =>
          dsimp only [Except.mapError, Bind.bind, Except.bind]
          cases lookup callee with
          | none => rfl
          | some child =>
            dsimp only
            cases child.returnsValue != body.returnsValue
            · cases arguments.mapM (checkedValue (leaveFrame frame updated)) with
              | error => rfl
              | ok checked =>
                dsimp only
                cases enterFrame child checked (leaveFrame frame updated) <;> rfl
            · rfl
        | construct callee arguments rest parent temporary kind updated =>
          dsimp only [Except.mapError, Bind.bind, Except.bind]
          cases lookup callee with
          | none => rfl
          | some child =>
            dsimp only
            cases enterFrame child arguments updated with
            | error => rfl
            | ok entered =>
              dsimp only
              cases runFaulting lookup fuel callee 0 arguments entered.1 [] entered.2 with
              | error state => dsimp only; rw [recover_of_unprotected free]; rfl
              | ok result =>
                obtain ⟨returned, values⟩ := result
                dsimp only
                cases values.isEmpty <;>
                  cases loadLocal returned (constructorSlot kind temporary) <;> rfl
        | returned result updated =>
          dsimp only [Except.mapError, Bind.bind, Except.bind]
          cases result.mapM (checkedValue (leaveFrame frame updated)) <;> rfl

#print axioms runWith_succ

/-- `run` takes one step as the interpreter over the list reads it, at a pc of a method no
    exception clause protects. -/
theorem run_succ (program : CIL.Program) (fuel method pc : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) (memory : Memory)
    (unprotected : (program[method]?).all (·.unprotectedAt pc) = true) :
    run program (fuel + 1) method pc args frame stack memory = (do
      let some body := program[method]? | .error ⟨method, pc, .invalidState⟩
      let some op := body.code[pc]? | .error ⟨method, pc, .invalidState⟩
      let action ← (step body op pc args frame stack memory).mapError
        fun fault => ⟨method, pc, fault⟩
      match action with
      | .next target stack frame memory => run program fuel method target args frame stack memory
      | .raise location _ _ _ => .error location
      | .call callee arguments rest memory =>
        let some child := program[callee]? | .error ⟨method, pc, .invalidState⟩
        let (childFrame, memory) ← (enterFrame child arguments memory).mapError
          fun fault => ⟨method, pc, fault⟩
        let (memory, result) ← run program fuel callee 0 arguments childFrame [] memory
        run program fuel method (pc + 1) args frame (result ++ rest) memory
      | .tailCall callee arguments memory =>
        let some child := program[callee]? | .error ⟨method, pc, .invalidState⟩
        if child.returnsValue != body.returnsValue then .error ⟨method, pc, .invalidState⟩ else
          let memory := leaveFrame frame memory
          let arguments ← (arguments.mapM (checkedValue memory)).mapError
            fun fault => ⟨method, pc, fault⟩
          let (childFrame, memory) ← (enterFrame child arguments memory).mapError
            fun fault => ⟨method, pc, fault⟩
          run program fuel callee 0 arguments childFrame [] memory
      | .construct callee arguments rest frame temporary kind memory =>
        let some child := program[callee]? | .error ⟨method, pc, .invalidState⟩
        let (childFrame, memory) ← (enterFrame child arguments memory).mapError
          fun fault => ⟨method, pc, fault⟩
        let (memory, result) ← run program fuel callee 0 arguments childFrame [] memory
        if !result.isEmpty then .error ⟨method, pc, .invalidState⟩ else
          let value ← (loadLocal memory (constructorSlot kind temporary)).mapError
            fun fault => ⟨method, pc, fault⟩
          run program fuel method (pc + 1) args frame (value :: rest) memory
      | .returned result memory =>
        let memory := leaveFrame frame memory
        let result ← (result.mapM (checkedValue memory)).mapError
          fun fault => ⟨method, pc, fault⟩
        return (memory, result)) :=
  runWith_succ (program[·]?) fuel method pc args frame stack memory unprotected

#print axioms run_succ

/-- `invoke` enters the method it reads from the list and runs it. -/
theorem invoke_eq (program : CIL.Program) (fuel method : Nat) (args : List Value) (m : Memory) :
    invoke program fuel method args m = (do
      let some body := program[method]? | .error ⟨method, 0, .invalidState⟩
      let args ← (args.mapM (checkedValue m)).mapError fun fault => ⟨method, 0, fault⟩
      let (frame, memory) ← (enterFrame body args m).mapError fun fault => ⟨method, 0, fault⟩
      run program fuel method 0 args frame [] memory) := by
  simp only [invoke, invokeWith, invokeFaulting_eq, run, runWith]
  cases program[method]? with
  | none => rfl
  | some body =>
    simp only [Bind.bind, Except.bind, Except.mapError]
    cases args.mapM (checkedValue m) with
    | error => rfl
    | ok checked =>
      simp only []
      cases enterFrame body checked m with
      | error => rfl
      | ok => rfl

#print axioms invoke_eq

/-- A lookup that gives each method of `program` at its index runs as the list does. -/
theorem run_eq_runWith {program : CIL.Program} {lookup : Nat → Option CIL.Method}
    (agrees : ∀ index, lookup index = program[index]?) : run program = runWith lookup := by
  have same : lookup = (program[·]?) := funext agrees
  subst same
  rfl

#print axioms run_eq_runWith

/-- A lookup that gives each method of `program` at its index invokes as the list does. -/
theorem invoke_eq_invokeWith {program : CIL.Program} {lookup : Nat → Option CIL.Method}
    (agrees : ∀ index, lookup index = program[index]?) : invoke program = invokeWith lookup := by
  have same : lookup = (program[·]?) := funext agrees
  subst same
  rfl

#print axioms invoke_eq_invokeWith

/-- Consumer macros name the dispatchers' `eq_def`, which a quotation cannot generate itself. -/
private theorem dispatch_eq_def_generated : True := by
  have := @CIL.step.eq_def
  have := @step.eq_def
  trivial

end CIL.Safety
