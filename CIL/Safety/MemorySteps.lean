import CIL.Safety.StepComposition
import CIL.Safety.GuardNormalization
import CIL.Safety.WriteEffects

/-!
# Memory step equations

One `@[cil_step]` equation per memory model and operand shape, so a bound call
rewrites to that arm's body and never unfolds `staticInstruction` or `memoryInstruction`.
The span constructors over static storage keep `modelStep_memory`, which these outrank. `ldlen` of a
value array has its equations here beside the view checks it shares with them.
-/

namespace CIL.Safety

private theorem bind_ite {α β : Type} (c : Prop) [Decidable c] (a b : ExecutionResult α)
    (f : α → ExecutionResult β) : (if c then a else b) >>= f = if c then a >>= f else b >>= f := by
  split <;> rfl

/-- Reads the operands of one memory step, leaving `staticInstruction` applied to concrete
    values. A dispatcher unfolded over unread operands visits every arm. -/
local macro "read_memory_operands" : tactic => `(tactic|
  try simp only [modelStep_memory, viewOperandCount, viewOperands,
    spanFieldOperandCount, spanFieldOperands, spanFieldOperand, spanView,
    CIL.MemoryOp.argumentCount, unspecifiedOperands, List.take, List.any, Value.hasUnspecified,
    Bool.or_false, Bool.false_eq_true, ite_false, ite_true, cil_guard, pure_bind])

/-- Closes one memory step equation through `step` and both memory dispatchers. Both
    dispatchers check the same operands, so a decided guard leaves one arm and no `if`. -/
local macro "memory_step_proof" : tactic => `(tactic| (
  read_memory_operands
  all_goals try simp only [staticInstruction, memoryInstruction, spanFillInstruction,
    spanCopyInstruction, spanEqualInstruction, spanIndexOfAnyExceptInstruction,
    spanReverseInstruction, copyBlockBytes, initBlockBytes, otherMemoryInstruction,
    wideArithmeticInstruction, referenceAddInstruction, vectorUnsafeInstruction,
    CIL.UnsafeVectorWidth.bytes, displaceReference, binaryTransferInstruction,
    CIL.MemoryOp.argumentCount, unspecifiedOperands, List.take, List.any, Value.hasUnspecified,
    Bool.or_false, Bool.false_eq_true, ite_false, ite_true, CIL.offsetValue, cil_guard, bind_ite,
    bind_assoc, pure_bind]
  all_goals (repeat' split) <;>
    (try simp only [*, Bool.false_eq_true, ite_false, ite_true, bind_assoc, pure_bind]) <;> rfl))

section MemoryEquations

variable (body : CIL.Method) (pc : Nat) (args : List Value) (frame : Frame) (memory : Memory)

/-- Loading through a writable reference uses the existing width check and checked scalar read. -/
@[cil_step high] theorem transfer_scalar_reference_eq (width : Nat) (signed : Bool)
    (reference : ManagedReference) (rest : List Value) :
    typedTransferCall (.scalar width signed) false pc frame (.reference reference :: rest) memory =
      if width = 1 || width = 2 || width = 4 || width = 8 then do
        let value ← loadValue memory reference width signed
        return .next (pc + 1) (.scalar value :: rest) frame memory
      else .error (.unsupported "Scalar memory width") := by
  simp only [typedTransferCall, observedTransfer, transferValues, cil_guard, unspecifiedOperands,
    List.take, List.any,
    Value.hasUnspecified, Bool.or_false, Bool.false_eq_true, ite_false, bind_ite,
    bind_assoc, pure_bind]
  rfl
#print axioms transfer_scalar_reference_eq

/-- A readonly reference permits the same checked read without acquiring write authority. -/
@[cil_step high] theorem transfer_scalar_readOnlyReference_eq (width : Nat) (signed : Bool)
    (reference : ManagedReference) (rest : List Value) :
    typedTransferCall (.scalar width signed) false pc frame
      (.readOnlyReference reference :: rest) memory =
      if width = 1 || width = 2 || width = 4 || width = 8 then do
        let value ← loadValue memory reference width signed
        return .next (pc + 1) (.scalar value :: rest) frame memory
      else .error (.unsupported "Scalar memory width") := by
  simp only [typedTransferCall, observedTransfer, transferValues, cil_guard, unspecifiedOperands,
    List.take, List.any,
    Value.hasUnspecified, Bool.or_false, Bool.false_eq_true, ite_false, bind_ite,
    bind_assoc, pure_bind]
  rfl
#print axioms transfer_scalar_readOnlyReference_eq

/-- Loading a 128-bit vector through `memoryInstruction .load128` (used by `Unsafe.Read` /
    `Unsafe.ReadUnaligned`) reduces directly to `loadValue 16`. -/
@[cil_checked] theorem memoryInstruction_load128_reference_eq (reference : ManagedReference)
    (rest : List Value) :
    memoryInstruction .load128 (.reference reference :: rest) memory = do
      let value ← loadValue memory reference 16
      return (memory, .scalar value :: rest) := by
  memory_step_proof
#print axioms memoryInstruction_load128_reference_eq

/-- Readonly-reference form of `memoryInstruction_load128_reference_eq`. -/
@[cil_checked] theorem memoryInstruction_load128_readOnlyReference_eq
    (reference : ManagedReference) (rest : List Value) :
    memoryInstruction .load128 (.readOnlyReference reference :: rest) memory = do
      let value ← loadValue memory reference 16
      return (memory, .scalar value :: rest) := by
  memory_step_proof
#print axioms memoryInstruction_load128_readOnlyReference_eq

/-- Loading a 256-bit vector through `memoryInstruction .load256` reduces directly to
    `loadValue 32`. -/
@[cil_checked] theorem memoryInstruction_load256_reference_eq (reference : ManagedReference)
    (rest : List Value) :
    memoryInstruction .load256 (.reference reference :: rest) memory = do
      let value ← loadValue memory reference 32
      return (memory, .scalar value :: rest) := by
  memory_step_proof
#print axioms memoryInstruction_load256_reference_eq

/-- Readonly-reference form of `memoryInstruction_load256_reference_eq`. -/
@[cil_checked] theorem memoryInstruction_load256_readOnlyReference_eq
    (reference : ManagedReference) (rest : List Value) :
    memoryInstruction .load256 (.readOnlyReference reference :: rest) memory = do
      let value ← loadValue memory reference 32
      return (memory, .scalar value :: rest) := by
  memory_step_proof
#print axioms memoryInstruction_load256_readOnlyReference_eq

/-- Loading a 512-bit vector through `memoryInstruction .load512` reduces directly to
    `loadValue 64`. -/
@[cil_checked] theorem memoryInstruction_load512_reference_eq (reference : ManagedReference)
    (rest : List Value) :
    memoryInstruction .load512 (.reference reference :: rest) memory = do
      let value ← loadValue memory reference 64
      return (memory, .scalar value :: rest) := by
  memory_step_proof
#print axioms memoryInstruction_load512_reference_eq

/-- Readonly-reference form of `memoryInstruction_load512_reference_eq`. -/
@[cil_checked] theorem memoryInstruction_load512_readOnlyReference_eq
    (reference : ManagedReference) (rest : List Value) :
    memoryInstruction .load512 (.readOnlyReference reference :: rest) memory = do
      let value ← loadValue memory reference 64
      return (memory, .scalar value :: rest) := by
  memory_step_proof
#print axioms memoryInstruction_load512_readOnlyReference_eq

/-- An initialized `read` of `shape.width` bytes yields `loadSnapshot` with all-initialized
    flags. -/
theorem loadSnapshot_of_read {memory : Memory} {reference : Reference}
    {shape : CIL.SnapshotShape} {bytes : List (BitVec 8)}
    (loaded : read memory reference shape.width 1 = .ok bytes) :
    loadSnapshot memory (.address reference) shape =
      .ok (snapshotValue shape (bytes.map fun byte => (byte, true))) := by
  unfold read at loaded
  cases accessible : access memory reference shape.width 1 false with
  | error fault => simp [accessible, Bind.bind, Except.bind] at loaded
  | ok _ =>
    simp only [accessible, Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded
    split at loaded
    · rename_i initialized
      cases loaded
      simp only [loadSnapshot, referenceAt, checkedAt, readSnapshot, accessible,
        Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
      congr 2
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro offset member
      have init := List.all_eq_true.mp initialized _ (List.mem_map_of_mem member)
      simp only [Function.comp_def, init]
    · cases loaded
#print axioms loadSnapshot_of_read

/-- A scalar `loadTransfer` of an admitted byte width (`1`, `2`, `4` or `8`) reduces to
    `loadValue`. -/
theorem loadTransfer_scalar_of_loadValue {memory : Memory} {reference : ManagedReference}
    {width : Nat} {signed : Bool} {value : CIL.Value}
    (admitted : width ∈ [1, 2, 4, 8])
    (loaded : loadValue memory reference width signed = .ok value) :
    loadTransfer memory reference (.scalar width signed) = .ok value := by
  simp only [loadTransfer, admitted, ite_true, loaded]
#print axioms loadTransfer_scalar_of_loadValue

/-- A snapshot `loadTransfer` reduces directly to `loadSnapshot`. -/
theorem loadTransfer_snapshot_eq (memory : Memory) (reference : ManagedReference)
    (shape : CIL.SnapshotShape) :
    loadTransfer memory reference (.snapshot shape) = loadSnapshot memory reference shape := rfl
#print axioms loadTransfer_snapshot_eq

/-- `MemoryMarshal.Read` on a byte span validates the span, checks its element width and byte
    length, and delegates to `loadTransfer`. -/
@[cil_step high] theorem step_memory_marshalRead_eq (kind : CIL.TransferKind) (view : SpanView)
    (rest : List Value) :
    modelStep (some (.memory (.marshalRead kind false))) body pc frame
      (.bufferSpan view :: rest) memory = do
      let _ ← checkedAt view.reference 0 (view.validate memory)
      if view.width != 1 then .error .invalidState else
      if view.length < kind.width then .error (.thrown .argumentOutOfRange) else
      let value ← loadTransfer memory view.reference kind
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof
#print axioms step_memory_marshalRead_eq

/-- `MemoryMarshal.Read` on a validated byte span whose length covers `kind.width` returns the
    loaded transfer value without changing memory or the rest of the stack. -/
theorem memoryInstruction_marshalRead_of_valid {memory : Memory} {kind : CIL.TransferKind}
    {view : SpanView} {value : CIL.Value}
    (valid : view.validate memory = .ok ())
    (byteWidth : view.width = 1)
    (enough : kind.width ≤ view.length)
    (loaded : loadTransfer memory view.reference kind = .ok value)
    (rest : List Value) :
    memoryInstruction (.marshalRead kind false) (.bufferSpan view :: rest) memory =
      .ok (memory, .scalar value :: rest) := by
  simp only [memoryInstruction, otherMemoryInstruction, CIL.MemoryOp.argumentCount,
    unspecifiedOperands, List.take, List.any, Value.hasUnspecified, Bool.or_false,
    Bool.false_eq_true, ite_false, valid, checkedAt, byteWidth, bne_self_eq_false,
    Nat.not_lt.mpr enough, loaded, Except.mapError, Bind.bind, Except.bind, Pure.pure,
    Except.pure]
#print axioms memoryInstruction_marshalRead_of_valid

/-- `BinaryPrimitives.Read*Endian` on a byte span validates the span, checks its element width
    and byte length, loads the integer and orders its bytes with `endianValue`. -/
@[cil_step high] theorem step_memory_binaryRead_eq (width : Nat) (signed bigEndian : Bool)
    (view : SpanView) (rest : List Value) :
    modelStep (some (.memory (.binaryRead width signed bigEndian false))) body pc frame
      (.bufferSpan view :: rest) memory = do
      let _ ← checkedAt view.reference 0 (view.validate memory)
      if view.width != 1 then .error .invalidState else
      if view.length < width then .error (.thrown .argumentOutOfRange) else
      let value ← loadTransfer memory view.reference (.scalar width false)
      let ordered ← endianValue width signed bigEndian value
      return .next (pc + 1) (.scalar ordered :: rest) frame memory := by
  memory_step_proof
#print axioms step_memory_binaryRead_eq

/-- `BinaryPrimitives.TryRead*Endian` stores the ordered integer through `destination`, or the
    zero default when the span is short, and pushes whether the span covered `width` bytes. -/
@[cil_step high] theorem step_memory_tryBinaryRead_eq (width : Nat) (signed bigEndian : Bool)
    (destination : ManagedReference) (view : SpanView) (rest : List Value) :
    modelStep (some (.memory (.binaryRead width signed bigEndian true))) body pc frame
      (.reference destination :: .bufferSpan view :: rest) memory = do
      let _ ← checkedAt view.reference 0 (view.validate memory)
      if view.width != 1 then .error .invalidState else
      let value ← if width ≤ view.length then
          loadTransfer memory view.reference (.scalar width false)
        else .ok (defaultTransfer (.scalar width false))
      let ordered ← endianValue width signed bigEndian value
      let result ← storeTransfer memory destination (.scalar width signed) ordered
      return .next (pc + 1) (.scalar (.i32 (if width ≤ view.length then 1 else 0)) :: rest)
        frame result := by
  memory_step_proof
#print axioms step_memory_tryBinaryRead_eq

/-- `IndexOfAnyExcept` on a span of `width`-byte integers validates the view and reads all of it.
    It pushes the index of the first element other than the low bytes of `value`, or -1.
    The operand of an element of at most four bytes is an int32. -/
@[cil_step high] theorem step_memory_spanIndexOfAnyExcept_eq (width : Nat) (value : CIL.W32)
    (view : SpanView) (rest : List Value) :
    modelStep (some (.memory (.spanIndexOfAnyExcept width))) body pc frame
      (.scalar (.i32 value) :: .bufferSpan view :: rest) memory = do
      let _ ← checkedAt view.reference 0 (view.validate memory)
      if view.width != width then .error .invalidState else
      let element ← searchElement width (.i32 value)
      let bytes ← checkedAt view.reference (view.length * width) (view.bytes memory)
      return .next (pc + 1) (.scalar (.i32
        (indexOfAnyExcept (byteElements width view.length bytes) element)) :: rest)
        frame memory := by
  memory_step_proof
#print axioms step_memory_spanIndexOfAnyExcept_eq

/-- The same search with the int64 operand of an eight-byte element. -/
@[cil_step high] theorem step_memory_spanIndexOfAnyExcept_i64_eq (width : Nat) (value : CIL.W64)
    (view : SpanView) (rest : List Value) :
    modelStep (some (.memory (.spanIndexOfAnyExcept width))) body pc frame
      (.scalar (.i64 value) :: .bufferSpan view :: rest) memory = do
      let _ ← checkedAt view.reference 0 (view.validate memory)
      if view.width != width then .error .invalidState else
      let element ← searchElement width (.i64 value)
      let bytes ← checkedAt view.reference (view.length * width) (view.bytes memory)
      return .next (pc + 1) (.scalar (.i32
        (indexOfAnyExcept (byteElements width view.length bytes) element)) :: rest)
        frame memory := by
  memory_step_proof
#print axioms step_memory_spanIndexOfAnyExcept_i64_eq

/-- A validated span of `width`-byte elements steps to the search result over its bytes.
    `operand` gives the bytes of the value, and `loaded` the bytes `SpanView.bytes` returns. -/
theorem step_memory_spanIndexOfAnyExcept_of_bytes {view : SpanView} {width : Nat}
    {value : CIL.W32} {bytes element : List (BitVec 8)}
    (valid : view.validate memory = .ok ()) (elementWidth : view.width = width)
    (operand : searchElement width (.i32 value) = .ok element)
    (loaded : view.bytes memory = .ok bytes) (rest : List Value) :
    modelStep (some (.memory (.spanIndexOfAnyExcept width))) body pc frame
      (.scalar (.i32 value) :: .bufferSpan view :: rest) memory =
      .ok (.next (pc + 1) (.scalar (.i32
        (indexOfAnyExcept (byteElements width view.length bytes) element)) :: rest)
        frame memory) := by
  rw [step_memory_spanIndexOfAnyExcept_eq]
  simp only [valid, elementWidth, operand, loaded, checkedAt, bne_self_eq_false,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, Bool.false_eq_true,
    ite_false]
#print axioms step_memory_spanIndexOfAnyExcept_of_bytes

/-- The bytes of a valid view span its whole extent. -/
theorem SpanView.bytes_length {memory : Memory} {view : SpanView} {bytes : List (BitVec 8)}
    (valid : view.validate memory = .ok ()) (loaded : view.bytes memory = .ok bytes) :
    bytes.length = view.length * view.width := by
  unfold SpanView.bytes at loaded
  split at loaded
  · rename_i located
    cases loaded
    unfold SpanView.validate at valid
    simp only [located, Bind.bind, Except.bind] at valid
    split at valid <;> try contradiction
    split at valid <;> try contradiction
    simp only [beq_iff_eq] at valid
    split at valid
    · simp_all
    · contradiction
  · exact read_length loaded
#print axioms SpanView.bytes_length

/-- Below 2^31 elements, the search result is negative exactly when every one equals `value`. -/
theorem indexOfAnyExcept_toInt_neg_iff [BEq α] [LawfulBEq α] {elements : List α} {value : α}
    (bounded : elements.length < 2 ^ 31) :
    (indexOfAnyExcept elements value).toInt < 0 ↔ ∀ element ∈ elements, element = value := by
  unfold indexOfAnyExcept
  split
  · rename_i index found
    obtain ⟨inside, differs, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    have small : index < 2 ^ 31 := Nat.lt_trans inside bounded
    constructor
    · intro negative
      simp only [BitVec.toInt, BitVec.toNat_ofNat] at negative
      split at negative <;> omega
    · intro every
      have same := every _ (List.getElem_mem inside)
      simp [same] at differs
  · rename_i missing
    simp only [List.findIdx?_eq_none_iff, bne_eq_false_iff_eq] at missing
    exact ⟨fun _ => missing, fun _ => by decide⟩
#print axioms indexOfAnyExcept_toInt_neg_iff

/-- `byteElements` gives exactly `count` elements. -/
theorem byteElements_length (width count : Nat) (bytes : List (BitVec 8)) :
    (byteElements width count bytes).length = count := by
  induction count generalizing bytes with
  | zero => rfl
  | succ count ih => simp [byteElements, ih]
#print axioms byteElements_length

/-- The one-byte elements of a byte list are its bytes. -/
theorem byteElements_one (bytes : List (BitVec 8)) :
    byteElements 1 bytes.length bytes = bytes.map fun byte => [byte] := by
  induction bytes with
  | nil => rfl
  | cons first rest ih => simp [byteElements, ih]
#print axioms byteElements_one

/-- On a validated span, the search result is negative exactly when every element equals
    `element`. -/
theorem indexOfAnyExcept_toInt_neg_iff_of_bytes {memory : Memory} {view : SpanView}
    {bytes element : List (BitVec 8)} (valid : view.validate memory = .ok ()) :
    (indexOfAnyExcept (byteElements view.width view.length bytes) element).toInt < 0 ↔
      ∀ candidate ∈ byteElements view.width view.length bytes, candidate = element := by
  apply indexOfAnyExcept_toInt_neg_iff
  rw [byteElements_length]
  unfold SpanView.validate at valid
  simp only [Bind.bind, Except.bind] at valid
  split at valid <;> try contradiction
  split at valid <;> first | contradiction | assumption
#print axioms indexOfAnyExcept_toInt_neg_iff_of_bytes

/-- On a validated byte span whose bytes `SpanView.bytes` returns, the search result is negative
    exactly when every byte of the span equals `value`. -/
theorem indexOfAnyExcept_toInt_neg_iff_of_byte {memory : Memory} {view : SpanView}
    {bytes : List (BitVec 8)} {value : BitVec 8} (valid : view.validate memory = .ok ())
    (byteWidth : view.width = 1) (loaded : view.bytes memory = .ok bytes) :
    (indexOfAnyExcept (byteElements 1 view.length bytes) [value]).toInt < 0 ↔
      ∀ byte ∈ bytes, byte = value := by
  have whole : view.length = bytes.length := by
    rw [SpanView.bytes_length valid loaded, byteWidth, Nat.mul_one]
  have every := indexOfAnyExcept_toInt_neg_iff_of_bytes (bytes := bytes) (element := [value]) valid
  rw [byteWidth, whole, byteElements_one] at every
  rw [whole, byteElements_one]
  simpa using every
#print axioms indexOfAnyExcept_toInt_neg_iff_of_byte

/-- `Reverse` on a byte span validates the view and leaves a span of at most one byte untouched.
    It reads a longer span whole and writes the bytes back in reverse order. -/
@[cil_step high] theorem step_memory_spanReverse_eq (view : SpanView) (rest : List Value) :
    modelStep (some (.memory .spanReverse)) body pc frame (.bufferSpan view :: rest) memory = do
      let _ ← checkedAt view.reference 0 (view.validate memory)
      if view.width != 1 || !view.writable then .error .invalidState else
      if view.length ≤ 1 then return .next (pc + 1) rest frame memory else
      let .address target := view.reference | .error .invalidState
      let bytes ← checkedAt view.reference view.length (read memory target view.length 1)
      let result ← checkedAt view.reference view.length
        (writeIndexed memory target bytes.reverse 1)
      return .next (pc + 1) rest frame result := by
  obtain ⟨reference, length, width, writable⟩ := view
  cases reference <;> memory_step_proof
#print axioms step_memory_spanReverse_eq

/-- A validated writable byte span of two or more bytes steps to its bytes in reverse order.
    `loaded` reads the span whole and `stored` writes the reversed bytes over it. -/
theorem step_memory_spanReverse_of_bytes {view : SpanView} {target : Reference}
    {bytes : List (BitVec 8)} {result : Memory}
    (valid : view.validate memory = .ok ()) (byteWidth : view.width = 1)
    (writable : view.writable = true) (long : 1 < view.length)
    (located : view.reference = .address target)
    (loaded : read memory target view.length 1 = .ok bytes)
    (stored : writeIndexed memory target bytes.reverse 1 = .ok result) (rest : List Value) :
    modelStep (some (.memory .spanReverse)) body pc frame (.bufferSpan view :: rest) memory =
      .ok (.next (pc + 1) rest frame result) := by
  have short : ¬ view.length ≤ 1 := by omega
  rw [step_memory_spanReverse_eq]
  simp only [valid, byteWidth, writable, short, located, loaded, stored, checkedAt,
    bne_self_eq_false, Bool.not_true, Bool.or_self, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure, Bool.false_eq_true, ite_false]
#print axioms step_memory_spanReverse_of_bytes

/-- `bigMul64` stores the low 64 bits of the product through `low` and pushes the high 64. -/
@[cil_step high] theorem step_memory_bigMul64_eq (low : ManagedReference) (right left : CIL.W64)
    (rest : List Value) :
    modelStep (some (.memory (.bigMul64 false))) body pc frame
      (.reference low :: .scalar (.i64 right) :: .scalar (.i64 left) :: rest) memory = do
      let stored ← storeValue memory low (.i64 (left * right))
      return .next (pc + 1)
        (.scalar (.i64 (CIL.WideMultiply.high64 left right)) :: rest) frame stored := by
  memory_step_proof

/-- Signed `bigMul64` stores the same low word and pushes the signed high 64 bits. -/
@[cil_step high] theorem step_memory_bigMul64_signed_eq (low : ManagedReference)
    (right left : CIL.W64) (rest : List Value) :
    modelStep (some (.memory (.bigMul64 true))) body pc frame
      (.reference low :: .scalar (.i64 right) :: .scalar (.i64 left) :: rest) memory = do
      let stored ← storeValue memory low (.i64 (left * right))
      return .next (pc + 1)
        (.scalar (.i64 (CIL.WideMultiply.signedHigh64 left right)) :: rest) frame stored := by
  memory_step_proof

/-- `Math.DivRem(int, int, out int)` divides first, then stores the remainder's four bytes. -/
@[cil_step high] theorem step_memory_divRemOut32_eq (destination : ManagedReference)
    (right left : CIL.W32) (rest : List Value) :
    modelStep (some (.memory (.divRemOut 32))) body pc frame
      (.reference destination :: .scalar (.i32 right) :: .scalar (.i32 left) :: rest) memory = do
      match CIL.divRemBits true left right with
      | .error fault => .error (.arithmetic fault)
      | .ok (quotient, remainder) => do
        let address ← referenceAt destination
        let stored ← checkedAt destination 4
          (write memory address (numberBytes remainder.toNat 4) ordinaryAccessAlignment)
        return .next (pc + 1) (.scalar (.i32 quotient) :: rest) frame stored := by
  cases outcome : CIL.divRemBits true left right <;>
    read_memory_operands <;>
    simp only [staticInstruction, memoryInstruction, wideArithmeticInstruction,
      CIL.MemoryOp.argumentCount, unspecifiedOperands, List.take, List.any, Value.hasUnspecified,
      Bool.or_false, Bool.false_eq_true, ite_false, cil_guard, outcome, bind_assoc, pure_bind] <;>
    rfl

/-- `Math.DivRem(long, long, out long)` divides first, then stores the remainder's eight bytes. -/
@[cil_step high] theorem step_memory_divRemOut64_eq (destination : ManagedReference)
    (right left : CIL.W64) (rest : List Value) :
    modelStep (some (.memory (.divRemOut 64))) body pc frame
      (.reference destination :: .scalar (.i64 right) :: .scalar (.i64 left) :: rest) memory = do
      match CIL.divRemBits true left right with
      | .error fault => .error (.arithmetic fault)
      | .ok (quotient, remainder) => do
        let address ← referenceAt destination
        let stored ← checkedAt destination 8
          (write memory address (numberBytes remainder.toNat 8) ordinaryAccessAlignment)
        return .next (pc + 1) (.scalar (.i64 quotient) :: rest) frame stored := by
  cases outcome : CIL.divRemBits true left right <;>
    read_memory_operands <;>
    simp only [staticInstruction, memoryInstruction, wideArithmeticInstruction,
      CIL.MemoryOp.argumentCount, unspecifiedOperands, List.take, List.any, Value.hasUnspecified,
      Bool.or_false, Bool.false_eq_true, ite_false, cil_guard, outcome, bind_assoc, pure_bind] <;>
    rfl

/-- A zero-byte copy touches no memory, even through null references; otherwise overlapping
    source and destination regions are rejected. -/
@[cil_step high] theorem step_memory_copyBlock_eq (alignment : Nat) (count : CIL.W32)
    (source destination : ManagedReference) (rest : List Value) :
    step body (.cpblk alignment) pc args frame
      (.scalar (.i32 count) :: .reference source :: .reference destination :: rest) memory =
      if count.toNat = 0 then .ok (.next (pc + 1) rest frame memory) else do
        let src ← referenceAt source
        let dst ← referenceAt destination
        if src.allocation = dst.allocation && src.offset < dst.offset + count.toNat &&
            dst.offset < src.offset + count.toNat then
          .error (.unsupported "Overlapping block copy")
        else
          let bytes ← checkedAt source count.toNat (read memory src count.toNat alignment)
          let written ← checkedAt destination count.toNat (write memory dst bytes alignment)
          return .next (pc + 1) rest frame written := by
  change (if unspecifiedOperands 3 _ then _ else do
    let (memory, values) ← copyBlockBytes alignment _ memory
    return FrameAction.next (pc + 1) values frame memory) = _
  memory_step_proof

/-- A zero-byte initialization touches no memory; otherwise, after a write access check, every
    byte becomes the low byte of `value`. -/
@[cil_step high] theorem step_memory_initBlock_eq (alignment : Nat) (count value : CIL.W32)
    (destination : ManagedReference) (rest : List Value) :
    step body (.initblk alignment) pc args frame
      (.scalar (.i32 count) :: .scalar (.i32 value) :: .reference destination :: rest) memory =
      if count.toNat = 0 then .ok (.next (pc + 1) rest frame memory) else do
        let dst ← referenceAt destination
        let _ ← checkedAt destination count.toNat (access memory dst count.toNat alignment true)
        let written ← checkedAt destination count.toNat
          (write memory dst (List.replicate count.toNat (value.setWidth 8)) alignment)
        return .next (pc + 1) rest frame written := by
  change (if unspecifiedOperands 3 _ then _ else do
    let (memory, values) ← initBlockBytes alignment _ memory
    return FrameAction.next (pc + 1) values frame memory) = _
  memory_step_proof

-- Vector loads and stores, one equation per stored value shape.
@[cil_step high] theorem step_memory_load128_eq (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory .load128)) body pc frame (.reference r :: rest) memory = do
      let value ← loadValue memory r 16
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

@[cil_step high] theorem step_memory_load256_eq (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory .load256)) body pc frame (.reference r :: rest) memory = do
      let value ← loadValue memory r 32
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

@[cil_step high] theorem step_memory_load512_eq (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory .load512)) body pc frame (.reference r :: rest) memory = do
      let value ← loadValue memory r 64
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

@[cil_step high] theorem step_memory_load128_readOnly_eq
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory .load128)) body pc frame (.readOnlyReference r :: rest) memory = do
      let value ← loadValue memory r 16
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

@[cil_step high] theorem step_memory_load256_readOnly_eq
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory .load256)) body pc frame (.readOnlyReference r :: rest) memory = do
      let value ← loadValue memory r 32
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

@[cil_step high] theorem step_memory_load512_readOnly_eq
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory .load512)) body pc frame (.readOnlyReference r :: rest) memory = do
      let value ← loadValue memory r 64
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

@[cil_step high] theorem step_memory_store128_eq (bits : BitVec 128) (r : ManagedReference)
    (rest : List Value) :
    modelStep (some (.memory .store128)) body pc frame
      (.scalar (.v128 bits) :: .reference r :: rest) memory = do
      let stored ← storeValue memory r (.v128 bits)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

@[cil_step high] theorem step_memory_store128_snapshot_eq (bytes : List (BitVec 8 × Bool))
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory .store128)) body pc frame
      (.scalar (.snapshot .vector128 bytes) :: .reference r :: rest) memory = do
      let stored ← storeValue memory r (.snapshot .vector128 bytes)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

@[cil_step high] theorem step_memory_store256_eq (bits : BitVec 256) (r : ManagedReference)
    (rest : List Value) :
    modelStep (some (.memory .store256)) body pc frame
      (.scalar (.v256 bits) :: .reference r :: rest) memory = do
      let stored ← storeValue memory r (.v256 bits)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

@[cil_step high] theorem step_memory_store256_snapshot_eq (bytes : List (BitVec 8 × Bool))
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory .store256)) body pc frame
      (.scalar (.snapshot .vector256 bytes) :: .reference r :: rest) memory = do
      let stored ← storeValue memory r (.snapshot .vector256 bytes)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

@[cil_step high] theorem step_memory_store512_eq (bits : BitVec 512) (r : ManagedReference)
    (rest : List Value) :
    modelStep (some (.memory .store512)) body pc frame
      (.scalar (.v512 bits) :: .reference r :: rest) memory = do
      let stored ← storeValue memory r (.v512 bits)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

@[cil_step high] theorem step_memory_store512_snapshot_eq (bytes : List (BitVec 8 × Bool))
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory .store512)) body pc frame
      (.scalar (.snapshot .vector512 bytes) :: .reference r :: rest) memory = do
      let stored ← storeValue memory r (.snapshot .vector512 bytes)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

-- Vector transfer equations normalize the memory operation after unlinked call resolution.
/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector128Load_eq
    {elementSize : Nat}
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector128 elementSize false false))) body pc frame
      (.reference r :: rest) memory = do
      let value ← loadValue memory r 16
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

#print axioms step_memory_vector128Load_eq

/-- The load call on a writable reference uses the checked transfer. -/
theorem step_call_vector128Load_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector128 elementSize false false)))
    (r : ManagedReference) (rest : List Value) :
    step body (.call method {}) pc args frame (.reference r :: rest)
      memory = do
      let value ← loadValue memory r 16
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector128Load_eq

#print axioms step_call_vector128Load_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector128Load_readOnly_eq
    {elementSize : Nat}
    (r : ManagedReference)
    (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector128 elementSize false false))) body pc frame
      (.readOnlyReference r :: rest) memory = do
      let value ← loadValue memory r 16
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

#print axioms step_memory_vector128Load_readOnly_eq

/-- The load call on a readonly reference uses the checked transfer. -/
theorem step_call_vector128Load_readOnly_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector128 elementSize false false)))
    (r : ManagedReference)
    (rest : List Value) :
    step body (.call method {}) pc args frame
      (.readOnlyReference r :: rest) memory = do
      let value ← loadValue memory r 16
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector128Load_readOnly_eq

#print axioms step_call_vector128Load_readOnly_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector128LoadAt_eq
    {elementSize : Nat}
    (offset : CIL.W64) (r : ManagedReference)
    (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector128 elementSize false true))) body pc frame
      (.scalar (.i64 offset) :: .reference r :: rest) memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let value ← loadValue memory (.address moved) 16
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

#print axioms step_memory_vector128LoadAt_eq

/-- The offset load call on a writable reference uses the checked transfer. -/
theorem step_call_vector128LoadAt_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector128 elementSize false true)))
    (offset : CIL.W64) (r : ManagedReference)
    (rest : List Value) :
    step body (.call method {}) pc args frame
      (.scalar (.i64 offset) :: .reference r :: rest) memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let value ← loadValue memory (.address moved) 16
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector128LoadAt_eq

#print axioms step_call_vector128LoadAt_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector128LoadAt_readOnly_eq
    {elementSize : Nat}
    (offset : CIL.W64)
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector128 elementSize false true))) body pc frame
      (.scalar (.i64 offset) :: .readOnlyReference r :: rest) memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let value ← loadValue memory (.address moved) 16
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

#print axioms step_memory_vector128LoadAt_readOnly_eq

/-- The offset load call on a readonly reference uses the checked transfer. -/
theorem step_call_vector128LoadAt_readOnly_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector128 elementSize false true)))
    (offset : CIL.W64)
    (r : ManagedReference) (rest : List Value) :
    step body (.call method {}) pc args frame
      (.scalar (.i64 offset) :: .readOnlyReference r :: rest) memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let value ← loadValue memory (.address moved) 16
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector128LoadAt_readOnly_eq

#print axioms step_call_vector128LoadAt_readOnly_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector128Store_eq
    {elementSize : Nat}
    (bits : BitVec 128) (r : ManagedReference)
    (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector128 elementSize true false))) body pc frame
      (.reference r :: .scalar (.v128 bits) :: rest) memory = do
      let stored ← storeValue memory r (.v128 bits)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

#print axioms step_memory_vector128Store_eq

/-- The store call on defined vector bits uses the checked transfer. -/
theorem step_call_vector128Store_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector128 elementSize true false)))
    (bits : BitVec 128) (r : ManagedReference)
    (rest : List Value) :
    step body (.call method {}) pc args frame
      (.reference r :: .scalar (.v128 bits) :: rest) memory = do
      let stored ← storeValue memory r (.v128 bits)
      return .next (pc + 1) rest frame stored := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector128Store_eq

#print axioms step_call_vector128Store_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector128Store_snapshot_eq
    {elementSize : Nat}
    (bytes : List (BitVec 8 × Bool))
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector128 elementSize true false))) body pc frame
      (.reference r :: .scalar (.snapshot .vector128 bytes) :: rest) memory = do
      let stored ← storeValue memory r (.snapshot .vector128 bytes)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

#print axioms step_memory_vector128Store_snapshot_eq

/-- The store call on a vector snapshot uses the checked transfer. -/
theorem step_call_vector128Store_snapshot_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector128 elementSize true false)))
    (bytes : List (BitVec 8 × Bool))
    (r : ManagedReference) (rest : List Value) :
    step body (.call method {}) pc args frame
      (.reference r :: .scalar (.snapshot .vector128 bytes) :: rest) memory = do
      let stored ← storeValue memory r (.snapshot .vector128 bytes)
      return .next (pc + 1) rest frame stored := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector128Store_snapshot_eq

#print axioms step_call_vector128Store_snapshot_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector128StoreAt_eq
    {elementSize : Nat}
    (offset : CIL.W64) (bits : BitVec 128)
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector128 elementSize true true))) body pc frame
      (.scalar (.i64 offset) :: .reference r :: .scalar (.v128 bits) :: rest) memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let stored ← storeValue memory (.address moved) (.v128 bits)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

#print axioms step_memory_vector128StoreAt_eq

/-- The offset store call on defined vector bits uses the checked transfer. -/
theorem step_call_vector128StoreAt_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector128 elementSize true true)))
    (offset : CIL.W64) (bits : BitVec 128)
    (r : ManagedReference) (rest : List Value) :
    step body (.call method {}) pc args frame
      (.scalar (.i64 offset) :: .reference r :: .scalar (.v128 bits) :: rest) memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let stored ← storeValue memory (.address moved) (.v128 bits)
      return .next (pc + 1) rest frame stored := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector128StoreAt_eq

#print axioms step_call_vector128StoreAt_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector128StoreAt_snapshot_eq
    {elementSize : Nat}
    (offset : CIL.W64)
    (bytes : List (BitVec 8 × Bool)) (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector128 elementSize true true))) body pc frame
      (.scalar (.i64 offset) :: .reference r :: .scalar (.snapshot .vector128 bytes) :: rest)
      memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let stored ← storeValue memory (.address moved) (.snapshot .vector128 bytes)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

#print axioms step_memory_vector128StoreAt_snapshot_eq

/-- The offset store call on a vector snapshot uses the checked transfer. -/
theorem step_call_vector128StoreAt_snapshot_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector128 elementSize true true)))
    (offset : CIL.W64)
    (bytes : List (BitVec 8 × Bool)) (r : ManagedReference) (rest : List Value) :
    step body (.call method {}) pc args frame
      (.scalar (.i64 offset) :: .reference r :: .scalar (.snapshot .vector128 bytes) :: rest)
      memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let stored ← storeValue memory (.address moved) (.snapshot .vector128 bytes)
      return .next (pc + 1) rest frame stored := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector128StoreAt_snapshot_eq

#print axioms step_call_vector128StoreAt_snapshot_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector256Load_eq
    {elementSize : Nat}
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector256 elementSize false false))) body pc frame
      (.reference r :: rest) memory = do
      let value ← loadValue memory r 32
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

#print axioms step_memory_vector256Load_eq

/-- The load call on a writable reference uses the checked transfer. -/
theorem step_call_vector256Load_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector256 elementSize false false)))
    (r : ManagedReference) (rest : List Value) :
    step body (.call method {}) pc args frame (.reference r :: rest)
      memory = do
      let value ← loadValue memory r 32
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector256Load_eq

#print axioms step_call_vector256Load_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector256Load_readOnly_eq
    {elementSize : Nat}
    (r : ManagedReference)
    (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector256 elementSize false false))) body pc frame
      (.readOnlyReference r :: rest) memory = do
      let value ← loadValue memory r 32
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

#print axioms step_memory_vector256Load_readOnly_eq

/-- The load call on a readonly reference uses the checked transfer. -/
theorem step_call_vector256Load_readOnly_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector256 elementSize false false)))
    (r : ManagedReference)
    (rest : List Value) :
    step body (.call method {}) pc args frame
      (.readOnlyReference r :: rest) memory = do
      let value ← loadValue memory r 32
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector256Load_readOnly_eq

#print axioms step_call_vector256Load_readOnly_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector256LoadAt_eq
    {elementSize : Nat}
    (offset : CIL.W64) (r : ManagedReference)
    (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector256 elementSize false true))) body pc frame
      (.scalar (.i64 offset) :: .reference r :: rest) memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let value ← loadValue memory (.address moved) 32
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

#print axioms step_memory_vector256LoadAt_eq

/-- The offset load call on a writable reference uses the checked transfer. -/
theorem step_call_vector256LoadAt_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector256 elementSize false true)))
    (offset : CIL.W64) (r : ManagedReference)
    (rest : List Value) :
    step body (.call method {}) pc args frame
      (.scalar (.i64 offset) :: .reference r :: rest) memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let value ← loadValue memory (.address moved) 32
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector256LoadAt_eq

#print axioms step_call_vector256LoadAt_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector256LoadAt_readOnly_eq
    {elementSize : Nat}
    (offset : CIL.W64)
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector256 elementSize false true))) body pc frame
      (.scalar (.i64 offset) :: .readOnlyReference r :: rest) memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let value ← loadValue memory (.address moved) 32
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  memory_step_proof

#print axioms step_memory_vector256LoadAt_readOnly_eq

/-- The offset load call on a readonly reference uses the checked transfer. -/
theorem step_call_vector256LoadAt_readOnly_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector256 elementSize false true)))
    (offset : CIL.W64)
    (r : ManagedReference) (rest : List Value) :
    step body (.call method {}) pc args frame
      (.scalar (.i64 offset) :: .readOnlyReference r :: rest) memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let value ← loadValue memory (.address moved) 32
      return .next (pc + 1) (.scalar value :: rest) frame memory := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector256LoadAt_readOnly_eq

#print axioms step_call_vector256LoadAt_readOnly_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector256Store_eq
    {elementSize : Nat}
    (bits : BitVec 256) (r : ManagedReference)
    (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector256 elementSize true false))) body pc frame
      (.reference r :: .scalar (.v256 bits) :: rest) memory = do
      let stored ← storeValue memory r (.v256 bits)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

#print axioms step_memory_vector256Store_eq

/-- The store call on defined vector bits uses the checked transfer. -/
theorem step_call_vector256Store_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector256 elementSize true false)))
    (bits : BitVec 256) (r : ManagedReference)
    (rest : List Value) :
    step body (.call method {}) pc args frame
      (.reference r :: .scalar (.v256 bits) :: rest) memory = do
      let stored ← storeValue memory r (.v256 bits)
      return .next (pc + 1) rest frame stored := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector256Store_eq

#print axioms step_call_vector256Store_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector256Store_snapshot_eq
    {elementSize : Nat}
    (bytes : List (BitVec 8 × Bool))
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector256 elementSize true false))) body pc frame
      (.reference r :: .scalar (.snapshot .vector256 bytes) :: rest) memory = do
      let stored ← storeValue memory r (.snapshot .vector256 bytes)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

#print axioms step_memory_vector256Store_snapshot_eq

/-- The store call on a vector snapshot uses the checked transfer. -/
theorem step_call_vector256Store_snapshot_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector256 elementSize true false)))
    (bytes : List (BitVec 8 × Bool))
    (r : ManagedReference) (rest : List Value) :
    step body (.call method {}) pc args frame
      (.reference r :: .scalar (.snapshot .vector256 bytes) :: rest) memory = do
      let stored ← storeValue memory r (.snapshot .vector256 bytes)
      return .next (pc + 1) rest frame stored := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector256Store_snapshot_eq

#print axioms step_call_vector256Store_snapshot_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector256StoreAt_eq
    {elementSize : Nat}
    (offset : CIL.W64) (bits : BitVec 256)
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector256 elementSize true true))) body pc frame
      (.scalar (.i64 offset) :: .reference r :: .scalar (.v256 bits) :: rest) memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let stored ← storeValue memory (.address moved) (.v256 bits)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

#print axioms step_memory_vector256StoreAt_eq

/-- The offset store call on defined vector bits uses the checked transfer. -/
theorem step_call_vector256StoreAt_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector256 elementSize true true)))
    (offset : CIL.W64) (bits : BitVec 256)
    (r : ManagedReference) (rest : List Value) :
    step body (.call method {}) pc args frame
      (.scalar (.i64 offset) :: .reference r :: .scalar (.v256 bits) :: rest) memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let stored ← storeValue memory (.address moved) (.v256 bits)
      return .next (pc + 1) rest frame stored := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector256StoreAt_eq

#print axioms step_call_vector256StoreAt_eq

/-- The resolved vector transfer retains the checked memory operation's result. -/
@[cil_step high] private theorem step_memory_vector256StoreAt_snapshot_eq
    {elementSize : Nat}
    (offset : CIL.W64)
    (bytes : List (BitVec 8 × Bool)) (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.vectorUnsafe .vector256 elementSize true true))) body pc frame
      (.scalar (.i64 offset) :: .reference r :: .scalar (.snapshot .vector256 bytes) :: rest)
      memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let stored ← storeValue memory (.address moved) (.snapshot .vector256 bytes)
      return .next (pc + 1) rest frame stored := by
  memory_step_proof

#print axioms step_memory_vector256StoreAt_snapshot_eq

/-- The offset store call on a vector snapshot uses the checked transfer. -/
theorem step_call_vector256StoreAt_snapshot_eq {method : Extraction.MethodRef}
    {elementSize : Nat}
    (link : body.linkAt pc = none)
    (found : Extraction.runtimeModel body.environment .call method =
      some (.memory (.vectorUnsafe .vector256 elementSize true true)))
    (offset : CIL.W64)
    (bytes : List (BitVec 8 × Bool)) (r : ManagedReference) (rest : List Value) :
    step body (.call method {}) pc args frame
      (.scalar (.i64 offset) :: .reference r :: .scalar (.snapshot .vector256 bytes) :: rest)
      memory = do
      let address ← referenceAt r
      let moved ← checkedAt r 0
        (add memory address elementSize (BitVec.ofInt 64 (offset.toNat : Int)))
      let stored ← storeValue memory (.address moved) (.snapshot .vector256 bytes)
      return .next (pc + 1) rest frame stored := by
  rw [step_call_model body pc args frame memory link found rfl]
  apply step_memory_vector256StoreAt_snapshot_eq

#print axioms step_call_vector256StoreAt_snapshot_eq

-- References, pointer arithmetic and bit casts.
@[cil_step high] theorem step_memory_asRef_eq (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory .asRef)) body pc frame (.reference r :: rest) memory = do
      let value ← formValue memory r
      return .next (pc + 1) (value :: rest) frame memory := by
  memory_step_proof

/-- `Unsafe.As` / `Unsafe.AsRef` on a read-only reference preserves the read-only restriction. -/
@[cil_step high] theorem step_memory_asRef_readOnly_eq (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory .asRef)) body pc frame (.readOnlyReference r :: rest) memory = do
      let _ ← formValue memory r
      return .next (pc + 1) (.readOnlyReference r :: rest) frame memory := by
  memory_step_proof

/-- Adding a signed 32-bit byte offset preserves the reference checks. -/
@[cil_step high] theorem step_add_reference_i32_eq (offset : CIL.W32)
    (reference : ManagedReference) (rest : List Value) :
    step body .add pc args frame
      (.scalar (.i32 offset) :: .reference reference :: rest) memory = do
      let address ← referenceAt reference
      let result ← checkedAt reference 0
        (add memory address 1 (BitVec.ofInt 64 offset.toInt))
      return .next (pc + 1) (.reference (.address result) :: rest) frame memory := by
  change (if unspecifiedOperands 2 _ then _ else do
    let (memory, values) ← referenceAddInstruction 1 true _ memory
    return FrameAction.next (pc + 1) values frame memory) = _
  memory_step_proof
#print axioms step_add_reference_i32_eq

/-- Adding a signed 64-bit byte offset preserves the reference checks. -/
@[cil_step high] theorem step_add_reference_i64_eq (offset : CIL.W64)
    (reference : ManagedReference) (rest : List Value) :
    step body .add pc args frame
      (.scalar (.i64 offset) :: .reference reference :: rest) memory = do
      let address ← referenceAt reference
      let result ← checkedAt reference 0
        (add memory address 1 (BitVec.ofInt 64 offset.toInt))
      return .next (pc + 1) (.reference (.address result) :: rest) frame memory := by
  change (if unspecifiedOperands 2 _ then _ else do
    let (memory, values) ← referenceAddInstruction 1 true _ memory
    return FrameAction.next (pc + 1) values frame memory) = _
  memory_step_proof
#print axioms step_add_reference_i64_eq

/-- Commuting the scalar and reference preserves byte-offset execution. -/
@[cil_step high] theorem step_add_commuted_eq (offset : CIL.Value)
    (reference : ManagedReference) (rest : List Value) :
    step body .add pc args frame (.reference reference :: .scalar offset :: rest) memory =
      step body .add pc args frame (.scalar offset :: .reference reference :: rest) memory :=
  id rfl
#print axioms step_add_commuted_eq

/-- Adding a signed 32-bit byte offset preserves the reference checks and readonly capability. -/
@[cil_step high] theorem step_add_readOnly_i32_eq (offset : CIL.W32)
    (reference : ManagedReference) (rest : List Value) :
    step body .add pc args frame
      (.scalar (.i32 offset) :: .readOnlyReference reference :: rest) memory = do
      let address ← referenceAt reference
      let result ← checkedAt reference 0
        (add memory address 1 (BitVec.ofInt 64 offset.toInt))
      return .next (pc + 1) (.readOnlyReference (.address result) :: rest) frame memory := by
  change (if unspecifiedOperands 2 _ then _ else do
    let (memory, values) ← referenceAddInstruction 1 true _ memory
    return FrameAction.next (pc + 1) values frame memory) = _
  memory_step_proof
#print axioms step_add_readOnly_i32_eq

/-- Adding a signed 64-bit byte offset preserves the reference checks and readonly capability. -/
@[cil_step high] theorem step_add_readOnly_i64_eq (offset : CIL.W64)
    (reference : ManagedReference) (rest : List Value) :
    step body .add pc args frame
      (.scalar (.i64 offset) :: .readOnlyReference reference :: rest) memory = do
      let address ← referenceAt reference
      let result ← checkedAt reference 0
        (add memory address 1 (BitVec.ofInt 64 offset.toInt))
      return .next (pc + 1) (.readOnlyReference (.address result) :: rest) frame memory := by
  change (if unspecifiedOperands 2 _ then _ else do
    let (memory, values) ← referenceAddInstruction 1 true _ memory
    return FrameAction.next (pc + 1) values frame memory) = _
  memory_step_proof
#print axioms step_add_readOnly_i64_eq

/-- Commuting the scalar and reference preserves byte-offset execution. -/
@[cil_step high] theorem step_add_readOnly_commuted_eq (offset : CIL.Value)
    (reference : ManagedReference) (rest : List Value) :
    step body .add pc args frame
        (.readOnlyReference reference :: .scalar offset :: rest) memory =
      step body .add pc args frame
        (.scalar offset :: .readOnlyReference reference :: rest) memory :=
  id rfl
#print axioms step_add_readOnly_commuted_eq

/-- Adding a sign-extended 32-bit byte offset moves a native table cursor through its checked
    backing storage and keeps the table's identities. -/
@[cil_step high] theorem step_add_table_i32_eq (offset : CIL.W32) (table : CIL.MethodTable)
    (rest : List Value) :
    step body .add pc args frame (.scalar (.i32 offset) :: .methodTable table :: rest) memory = do
      let selected ← checkedAt .null nativeMethodWidth
        (addNativeTable table memory (offset.signExtend 64))
      return .next (pc + 1) (.methodTable selected :: rest) frame memory := by
  memory_step_proof
#print axioms step_add_table_i32_eq

/-- Adding a 64-bit byte offset moves a native table cursor through its checked backing storage
    and keeps the table's identities. -/
@[cil_step high] theorem step_add_table_i64_eq (offset : CIL.W64) (table : CIL.MethodTable)
    (rest : List Value) :
    step body .add pc args frame (.scalar (.i64 offset) :: .methodTable table :: rest) memory = do
      let selected ← checkedAt .null nativeMethodWidth (addNativeTable table memory offset)
      return .next (pc + 1) (.methodTable selected :: rest) frame memory := by
  memory_step_proof
#print axioms step_add_table_i64_eq

/-- Commuting the scalar and the native table preserves execution for every offset value. -/
@[cil_step high] theorem step_add_table_commuted_eq (offset : CIL.Value)
    (table : CIL.MethodTable) (rest : List Value) :
    step body .add pc args frame (.methodTable table :: .scalar offset :: rest) memory =
      step body .add pc args frame (.scalar offset :: .methodTable table :: rest) memory :=
  id rfl
#print axioms step_add_table_commuted_eq

/-- Commuted reference offsets reuse the scalar-first memory step equations. -/
@[cil_step high] theorem step_memory_add_commuted_eq (size : Nat) (signed : Bool)
    (reference : ManagedReference) (offset : CIL.Value) (rest : List Value) :
    modelStep (some (.memory (.add size signed))) body pc frame
      (.reference reference :: .scalar offset :: rest) memory =
    modelStep (some (.memory (.add size signed))) body pc frame
      (.scalar offset :: .reference reference :: rest) memory :=
  id rfl
#print axioms step_memory_add_commuted_eq

-- One equation per `offsetValue` shape, so the offset is a term and needs no side condition.
@[cil_step high] theorem step_memory_add_signed_i32_eq (size : Nat) (offset : CIL.W32)
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.add size true))) body pc frame
      (.scalar (.i32 offset) :: .reference r :: rest) memory = do
      let address ← referenceAt r
      let result ← checkedAt r 0 (add memory address size (BitVec.ofInt 64 offset.toInt))
      return .next (pc + 1) (.reference (.address result) :: rest) frame memory := by
  memory_step_proof

@[cil_step high] theorem step_memory_add_signed_i64_eq (size : Nat) (offset : CIL.W64)
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.add size true))) body pc frame
      (.scalar (.i64 offset) :: .reference r :: rest) memory = do
      let address ← referenceAt r
      let result ← checkedAt r 0 (add memory address size (BitVec.ofInt 64 offset.toInt))
      return .next (pc + 1) (.reference (.address result) :: rest) frame memory := by
  memory_step_proof

@[cil_step high] theorem step_memory_add_unsigned_i64_eq (size : Nat) (offset : CIL.W64)
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.add size false))) body pc frame
      (.scalar (.i64 offset) :: .reference r :: rest) memory = do
      let address ← referenceAt r
      let result ← checkedAt r 0 (add memory address size (BitVec.ofInt 64 (offset.toNat : Int)))
      return .next (pc + 1) (.reference (.address result) :: rest) frame memory := by
  memory_step_proof

/-- Offsetting a readonly reference keeps the restriction and the writable form's checks. -/
@[cil_step high] theorem step_memory_add_readOnly_commuted_eq (size : Nat) (signed : Bool)
    (reference : ManagedReference) (offset : CIL.Value) (rest : List Value) :
    modelStep (some (.memory (.add size signed))) body pc frame
      (.readOnlyReference reference :: .scalar offset :: rest) memory =
    modelStep (some (.memory (.add size signed))) body pc frame
      (.scalar offset :: .readOnlyReference reference :: rest) memory :=
  id rfl
#print axioms step_memory_add_readOnly_commuted_eq

@[cil_step high] theorem step_memory_add_readOnly_signed_i32_eq (size : Nat) (offset : CIL.W32)
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.add size true))) body pc frame
      (.scalar (.i32 offset) :: .readOnlyReference r :: rest) memory = do
      let address ← referenceAt r
      let result ← checkedAt r 0 (add memory address size (BitVec.ofInt 64 offset.toInt))
      return .next (pc + 1) (.readOnlyReference (.address result) :: rest) frame memory := by
  memory_step_proof

@[cil_step high] theorem step_memory_add_readOnly_signed_i64_eq (size : Nat) (offset : CIL.W64)
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.add size true))) body pc frame
      (.scalar (.i64 offset) :: .readOnlyReference r :: rest) memory = do
      let address ← referenceAt r
      let result ← checkedAt r 0 (add memory address size (BitVec.ofInt 64 offset.toInt))
      return .next (pc + 1) (.readOnlyReference (.address result) :: rest) frame memory := by
  memory_step_proof

@[cil_step high] theorem step_memory_add_readOnly_unsigned_i64_eq (size : Nat) (offset : CIL.W64)
    (r : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.add size false))) body pc frame
      (.scalar (.i64 offset) :: .readOnlyReference r :: rest) memory = do
      let address ← referenceAt r
      let result ← checkedAt r 0 (add memory address size (BitVec.ofInt 64 (offset.toNat : Int)))
      return .next (pc + 1) (.readOnlyReference (.address result) :: rest) frame memory := by
  memory_step_proof

-- The operand is any scalar, so the guard stays until the caller's value decides it.
@[cil_step high] theorem step_memory_bitcastValue_eq (source target : CIL.SnapshotShape)
    (value : CIL.Value) (rest : List Value) :
    modelStep (some (.memory (.bitcastValue source target))) body pc frame (.scalar value :: rest) memory =
      if value.hasUnspecified then
        .error (.unsupported "Instruction observes unspecified vector bits")
      else do
        let cast ← bitcastValue source target value
        return .next (pc + 1) (.scalar cast :: rest) frame memory := by
  memory_step_proof

-- A byte reinterpreted as a Boolean must be 0 or 1.
@[cil_step high] theorem step_memory_bitcastByteBool_i32_eq (bits : CIL.W32) (rest : List Value) :
    modelStep (some (.memory .bitcastByteBool)) body pc frame (.scalar (.i32 bits) :: rest) memory =
      if bits.toNat ≤ 1 then .ok (.next (pc + 1) (.scalar (.i32 bits) :: rest) frame memory)
      else .error (.unsupported "Noncanonical Boolean representation") := by
  memory_step_proof

@[cil_step high] theorem step_memory_bitcastByteBool_i8_eq (bits : BitVec 8) (rest : List Value) :
    modelStep (some (.memory .bitcastByteBool)) body pc frame (.scalar (.i8 bits) :: rest) memory =
      if bits.toNat ≤ 1 then
        .ok (.next (pc + 1) (.scalar (.i32 (bits.zeroExtend 32)) :: rest) frame memory)
      else .error (.unsupported "Noncanonical Boolean representation") := by
  memory_step_proof

-- Spans.
/-- A non-negative span length requires a valid view. Only the pointer constructor throws
    for a negative length. -/
@[cil_step high] theorem step_memory_spanFromReference_eq (source : CIL.SpanSource)
    (width : Nat) (writable : Bool)
    (length : CIL.W32) (reference : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.spanFromReference source width writable))) body pc frame
      (.scalar (.i32 length) :: .reference reference :: rest) memory =
      if length.toInt < 0 then .error (negativeSpanLength source)
      else do
        let view : SpanView := ⟨reference, length.toNat, width, writable⟩
        let _ ← checkedAt reference (length.toNat * width) (view.validate memory)
        return .next (pc + 1) (.bufferSpan view :: rest) frame memory := by
  memory_step_proof

/-- A readonly reference retains the same length checks and permits only a readonly view. -/
@[cil_step high] theorem step_memory_spanFromReference_readOnly_eq (source : CIL.SpanSource)
    (width : Nat)
    (length : CIL.W32) (reference : ManagedReference) (rest : List Value) :
    modelStep (some (.memory (.spanFromReference source width false))) body pc frame
      (.scalar (.i32 length) :: .readOnlyReference reference :: rest) memory =
      if length.toInt < 0 then .error (negativeSpanLength source)
      else do
        let view : SpanView := ⟨reference, length.toNat, width, false⟩
        let _ ← checkedAt reference (length.toNat * width) (view.validate memory)
        return .next (pc + 1) (.bufferSpan view :: rest) frame memory := by
  memory_step_proof

@[cil_step high] theorem step_memory_spanReference_eq (r : ManagedReference) (length : Nat)
    (rest : List Value) :
    modelStep (some (.memory .spanReference)) body pc frame (.span r length :: rest) memory = do
      let value ← formValue memory r
      return .next (pc + 1) (value :: rest) frame memory := by
  memory_step_proof

/-- `MemoryMarshal.GetReference` over a writable view returns its start reference, even when
    the view is empty; it validates the view's extent but makes no access. -/
@[cil_step high] theorem step_memory_spanReference_view_eq (reference : ManagedReference)
    (length width : Nat) (rest : List Value) :
    modelStep (some (.memory .spanReference)) body pc frame
      (.bufferSpan ⟨reference, length, width, true⟩ :: rest) memory = do
      let _ ← checkedAt reference 0 (SpanView.validate ⟨reference, length, width, true⟩ memory)
      let value ← formValue memory reference
      return .next (pc + 1) (value :: rest) frame memory := by
  read_memory_operands
  simp only [staticInstruction, memoryInstruction, otherMemoryInstruction,
    CIL.MemoryOp.argumentCount, unspecifiedOperands, List.take, List.any, Value.hasUnspecified,
    Bool.or_false, Bool.false_eq_true, ite_false, cil_guard, bind_assoc, pure_bind]
  all_goals (repeat' split) <;> first
    | exact absurd trivial (by assumption)
    | ((try simp only [*]) <;> rfl)

/-- `MemoryMarshal.GetReference` over a readonly view returns its start reference restricted
    to reads, even when the view is empty; it validates the view's extent but makes no access. -/
@[cil_step high] theorem step_memory_spanReference_readOnlyView_eq (reference : ManagedReference)
    (length width : Nat) (rest : List Value) :
    modelStep (some (.memory .spanReference)) body pc frame
      (.bufferSpan ⟨reference, length, width, false⟩ :: rest) memory = do
      let _ ← checkedAt reference 0 (SpanView.validate ⟨reference, length, width, false⟩ memory)
      let _ ← formValue memory reference
      return .next (pc + 1) (.readOnlyReference reference :: rest) frame memory := by
  read_memory_operands
  simp only [staticInstruction, memoryInstruction, otherMemoryInstruction,
    CIL.MemoryOp.argumentCount, unspecifiedOperands, List.take, List.any, Value.hasUnspecified,
    Bool.or_false, Bool.false_eq_true, ite_false, cil_guard, bind_assoc, pure_bind]
  all_goals (repeat' split) <;> first
    | exact absurd trivial (by assumption)
    | ((try simp only [*]) <;> rfl)

/-- The address of element `index`; an index that is negative or not below `length` throws
    `IndexOutOfRangeException`. -/
@[cil_step high] theorem step_memory_spanItem_eq (width : Nat) (index : CIL.W32)
    (r : ManagedReference) (length : Nat) (rest : List Value) :
    modelStep (some (.memory (.spanItem width))) body pc frame
      (.scalar (.i32 index) :: .span r length :: rest) memory =
      if index.toNat < length then do
        let address ← referenceAt r
        let result ← checkedAt r 0 (add memory address width (BitVec.ofNat 64 index.toNat))
        return .next (pc + 1) (.reference (.address result) :: rest) frame memory
      else .error (.thrown .indexOutOfRange) := by
  memory_step_proof

@[cil_step high] theorem step_memory_spanLength_eq (r : ManagedReference) (length : Nat)
    (rest : List Value) :
    modelStep (some (.memory .spanLength)) body pc frame (.span r length :: rest) memory =
      .ok (.next (pc + 1) (.scalar (.i32 (BitVec.ofNat 32 length)) :: rest) frame memory) := by
  memory_step_proof

/-- A buffer span's length retains its validation obligation and does not read its bytes. -/
@[cil_step high] theorem step_memory_bufferSpanLength_eq (view : SpanView) (rest : List Value) :
    modelStep (some (.memory .spanLength)) body pc frame (.bufferSpan view :: rest) memory = do
      let _ ← checkedAt view.reference 0 (view.validate memory)
      return .next (pc + 1)
        (.scalar (.i32 (BitVec.ofNat 32 view.length)) :: rest) frame memory := by
  memory_step_proof
#print axioms step_memory_bufferSpanLength_eq

/-- A suffix slice checks the view's type against the call's and the starting index, and
    preserves the span's storage and capability. -/
@[cil_step high] theorem step_memory_bufferSpanSlice_eq (width : Nat) (writable : Bool)
    (view : SpanView) (start : CIL.W32) (rest : List Value) :
    modelStep (some (.memory (.spanSlice width writable false))) body pc frame
      (.scalar (.i32 start) :: .bufferSpan view :: rest) memory = do
      if view.width == width && view.writable == writable then pure ()
        else .error .invalidState
      if start.toNat ≤ view.length then pure ()
        else .error (.thrown .argumentOutOfRange)
      let sliced ← checkedAt view.reference 0
        (view.slice memory start.toNat (view.length - start.toNat))
      return .next (pc + 1) (.bufferSpan sliced :: rest) frame memory := by
  memory_step_proof
#print axioms step_memory_bufferSpanSlice_eq

/-- A counted slice retains the type check, both range checks and the checked
    view-construction result. -/
@[cil_step high] theorem step_memory_bufferSpanSliceCount_eq (width : Nat) (writable : Bool)
    (view : SpanView) (start length : CIL.W32) (rest : List Value) :
    modelStep (some (.memory (.spanSlice width writable true))) body pc frame
      (.scalar (.i32 length) :: .scalar (.i32 start) :: .bufferSpan view :: rest) memory = do
      if view.width == width && view.writable == writable then pure ()
        else .error .invalidState
      if start.toNat ≤ view.length && length.toNat ≤ view.length - start.toNat then pure ()
        else .error (.thrown .argumentOutOfRange)
      let sliced ← checkedAt view.reference 0 (view.slice memory start.toNat length.toNat)
      return .next (pc + 1) (.bufferSpan sliced :: rest) frame memory := by
  memory_step_proof
#print axioms step_memory_bufferSpanSliceCount_eq

/-- Buffer indexing keeps width, bounds and memory checks before returning a restricted address. -/
@[cil_step high] theorem step_memory_bufferSpanItem_eq (view : SpanView)
    (width : Nat) (index : CIL.W32) (rest : List Value) :
    modelStep (some (.memory (.spanItem width))) body pc frame
      (.scalar (.i32 index) :: .bufferSpan view :: rest) memory = do
      if width == view.width then pure () else .error .invalidState
      if index.toNat < view.length then pure ()
        else .error (.thrown .indexOutOfRange)
      let reference ← checkedAt view.reference width (view.element memory index.toNat)
      return .next (pc + 1)
        ((if view.writable then .reference (.address reference)
          else .readOnlyReference (.address reference)) :: rest) frame memory := by
  memory_step_proof
#print axioms step_memory_bufferSpanItem_eq

set_option hygiene false in
/-- Closes a span operation's step through a home: a failed read of the slot faults both sides
    alike, and a read view leaves the step on that view. -/
local macro "home_step_proof" : tactic => `(tactic| (
  cases viewed : spanView frame memory (.spanHome slot) with
  | error fault =>
    simp only [modelStep_memory, viewOperandCount, viewOperands, spanFieldOperandCount,
      spanFieldOperands, spanFieldOperand, cil_guard, viewed,
      CIL.MemoryOp.argumentCount, unspecifiedOperands, List.take, List.any, Value.hasUnspecified,
      CIL.Value.hasUnspecified, Bool.or_false, Bool.false_eq_true, ite_false, ite_true,
      Bind.bind, Except.bind]
    try simp only [spanView, Pure.pure, Except.pure]
  | ok result =>
    obtain ⟨view, rfl⟩ := spanView_home_view viewed
    simp only [modelStep_memory, viewOperandCount, viewOperands, spanFieldOperandCount,
      spanFieldOperands, spanFieldOperand, cil_guard, viewed,
      CIL.MemoryOp.argumentCount, unspecifiedOperands, List.take, List.any, Value.hasUnspecified,
      CIL.Value.hasUnspecified, Bool.or_false, Bool.false_eq_true, ite_false, ite_true,
      Bind.bind, Except.bind]
    try simp only [spanView, Pure.pure, Except.pure]))

/-- `get_Length` through a home steps on the view its slot holds; any other slot faults. -/
@[cil_step high] theorem step_memory_spanLength_home_eq (slot : Nat) (rest : List Value) :
    modelStep (some (.memory .spanLength)) body pc frame (.spanHome slot :: rest) memory =
      match spanView frame memory (.spanHome slot) with
      | .ok (.bufferSpan view) =>
        modelStep (some (.memory .spanLength)) body pc frame (.bufferSpan view :: rest) memory
      | .ok _ => .error .invalidState
      | .error fault => .error fault := by
  home_step_proof
#print axioms step_memory_spanLength_home_eq

/-- `ToArray` through a home steps on the view its slot holds; any other slot faults. -/
@[cil_step high] theorem modelStep_spanToArray_home (element : CIL.ArrayElement) (slot : Nat)
    (rest : List Value) :
    modelStep (some (.spanToArray element)) body pc frame (.spanHome slot :: rest) memory =
      match spanView frame memory (.spanHome slot) with
      | .ok (.bufferSpan view) =>
        modelStep (some (.spanToArray element)) body pc frame (.bufferSpan view :: rest) memory
      | .ok _ => .error .invalidState
      | .error fault => .error fault := by
  cases viewed : spanView frame memory (.spanHome slot) with
  | error fault =>
    simp only [modelStep, observedCall, runModel, CIL.RuntimeModel.observerCount, viewOperands,
      viewed, unspecifiedOperands, List.take, List.any, Value.hasUnspecified, Bool.or_false,
      Bool.false_eq_true, ite_false, Bind.bind, Except.bind]
  | ok result =>
    obtain ⟨view, rfl⟩ := spanView_home_view viewed
    simp only [modelStep, observedCall, runModel, spanToArrayInstruction,
      CIL.RuntimeModel.observerCount, viewOperands, viewed, unspecifiedOperands, List.take,
      List.any, Value.hasUnspecified, Bool.or_false, Bool.false_eq_true, ite_false, Bind.bind,
      Except.bind]
    try simp only [spanView, Pure.pure, Except.pure]
#print axioms modelStep_spanToArray_home
/-- `GetReference` through a home steps on the view its slot holds; any other slot faults. -/
@[cil_step high] theorem step_memory_spanReference_home_eq (slot : Nat) (rest : List Value) :
    modelStep (some (.memory .spanReference)) body pc frame (.spanHome slot :: rest) memory =
      match spanView frame memory (.spanHome slot) with
      | .ok (.bufferSpan view) =>
        modelStep (some (.memory .spanReference)) body pc frame (.bufferSpan view :: rest) memory
      | .ok _ => .error .invalidState
      | .error fault => .error fault := by
  home_step_proof
#print axioms step_memory_spanReference_home_eq

/-- An indexed element read through a home steps on the view its slot holds; any other slot
    faults. -/
@[cil_step high] theorem step_memory_spanItem_home_eq (width : Nat) (index : CIL.W32)
    (slot : Nat) (rest : List Value) :
    modelStep (some (.memory (.spanItem width))) body pc frame
      (.scalar (.i32 index) :: .spanHome slot :: rest) memory =
      match spanView frame memory (.spanHome slot) with
      | .ok (.bufferSpan view) => modelStep (some (.memory (.spanItem width))) body pc frame
        (.scalar (.i32 index) :: .bufferSpan view :: rest) memory
      | .ok _ => .error .invalidState
      | .error fault => .error fault := by
  home_step_proof
#print axioms step_memory_spanItem_home_eq

/-- A suffix slice through a home steps on the view its slot holds; any other slot faults. -/
private theorem spanSlice_home_view (width : Nat) (writable : Bool) (start : CIL.W32)
    (slot : Nat) (rest : List Value) :
    modelStep (some (.memory (.spanSlice width writable false))) body pc frame
      (.scalar (.i32 start) :: .spanHome slot :: rest) memory =
      match spanView frame memory (.spanHome slot) with
      | .ok (.bufferSpan view) =>
        modelStep (some (.memory (.spanSlice width writable false))) body pc frame
          (.scalar (.i32 start) :: .bufferSpan view :: rest) memory
      | .ok _ => .error .invalidState
      | .error fault => .error fault := by
  home_step_proof
#print axioms spanSlice_home_view

/-- A counted slice through a home steps on the view its slot holds; any other slot faults. -/
private theorem spanSliceCount_home_view (width : Nat) (writable : Bool)
    (start length : CIL.W32) (slot : Nat) (rest : List Value) :
    modelStep (some (.memory (.spanSlice width writable true))) body pc frame
      (.scalar (.i32 length) :: .scalar (.i32 start) :: .spanHome slot :: rest) memory =
      match spanView frame memory (.spanHome slot) with
      | .ok (.bufferSpan view) =>
        modelStep (some (.memory (.spanSlice width writable true))) body pc frame
          (.scalar (.i32 length) :: .scalar (.i32 start) :: .bufferSpan view :: rest) memory
      | .ok _ => .error .invalidState
      | .error fault => .error fault := by
  home_step_proof
#print axioms spanSliceCount_home_view

set_option hygiene false in
/-- Closes a slice's step through a home from its step on the view the slot holds: a read view
    fixes the slot's span type, which the call's type is compared with. -/
local macro "home_slice_proof" homeView:ident bufferView:ident : tactic => `(tactic| (
  rw [$homeView:ident]
  cases viewed : spanView frame memory (.spanHome slot) with
  | error fault => rfl
  | ok result =>
    obtain ⟨view, rfl⟩ := spanView_home_view viewed
    simp only [spanView_home_slot viewed, $bufferView:ident, Bind.bind, Except.bind, Pure.pure,
      Except.pure]
    split
    · rename_i typed
      simp only [Bool.and_eq_true, beq_iff_eq] at typed
      simp only [typed.1, typed.2, ite_true]
    · rename_i typed
      simp only [Bool.and_eq_true, beq_iff_eq] at typed
      repeat' split
      all_goals first | rfl | exact absurd ⟨‹_›, ‹_›⟩ typed))

/-- A slice from a start through a home of the call's span type steps on the view its slot
    holds; a home of another span type and any other slot fault. -/
@[cil_step high] theorem step_memory_spanSlice_home_eq (width : Nat) (writable : Bool)
    (start : CIL.W32) (slot : Nat) (rest : List Value) :
    modelStep (some (.memory (.spanSlice width writable false))) body pc frame
      (.scalar (.i32 start) :: .spanHome slot :: rest) memory =
      match spanView frame memory (.spanHome slot) with
      | .ok (.bufferSpan view) => match frame.locals[slot]? with
        | some (.span homeWidth homeWritable _) =>
          if homeWidth = width then if homeWritable = writable then do
            if start.toNat ≤ view.length then pure ()
              else .error (.thrown .argumentOutOfRange)
            let sliced ← checkedAt view.reference 0
              (view.slice memory start.toNat (view.length - start.toNat))
            return .next (pc + 1) (.bufferSpan sliced :: rest) frame memory
          else .error .invalidState else .error .invalidState
        | _ => .error .invalidState
      | .ok _ => .error .invalidState
      | .error fault => .error fault := by
  home_slice_proof spanSlice_home_view step_memory_bufferSpanSlice_eq
#print axioms step_memory_spanSlice_home_eq

/-- A counted slice through a home of the call's span type steps on the view its slot holds; a
    home of another span type and any other slot fault. -/
@[cil_step high] theorem step_memory_spanSliceCount_home_eq (width : Nat) (writable : Bool)
    (start length : CIL.W32) (slot : Nat) (rest : List Value) :
    modelStep (some (.memory (.spanSlice width writable true))) body pc frame
      (.scalar (.i32 length) :: .scalar (.i32 start) :: .spanHome slot :: rest) memory =
      match spanView frame memory (.spanHome slot) with
      | .ok (.bufferSpan view) => match frame.locals[slot]? with
        | some (.span homeWidth homeWritable _) =>
          if homeWidth = width then if homeWritable = writable then do
            if start.toNat ≤ view.length && length.toNat ≤ view.length - start.toNat then pure ()
              else .error (.thrown .argumentOutOfRange)
            let sliced ← checkedAt view.reference 0
              (view.slice memory start.toNat length.toNat)
            return .next (pc + 1) (.bufferSpan sliced :: rest) frame memory
          else .error .invalidState else .error .invalidState
        | _ => .error .invalidState
      | .ok _ => .error .invalidState
      | .error fault => .error fault := by
  home_slice_proof spanSliceCount_home_view step_memory_bufferSpanSliceCount_eq
#print axioms step_memory_spanSliceCount_home_eq

/-- A span search through a home steps on the view its slot holds; any other slot faults. -/
@[cil_step high] theorem step_memory_spanIndexOfAnyExcept_home_eq (width : Nat)
    (value : CIL.W32) (slot : Nat) (rest : List Value) :
    modelStep (some (.memory (.spanIndexOfAnyExcept width))) body pc frame
      (.scalar (.i32 value) :: .spanHome slot :: rest) memory =
      match spanView frame memory (.spanHome slot) with
      | .ok (.bufferSpan view) =>
        modelStep (some (.memory (.spanIndexOfAnyExcept width))) body pc frame
          (.scalar (.i32 value) :: .bufferSpan view :: rest) memory
      | .ok _ => .error .invalidState
      | .error fault => .error fault := by
  home_step_proof
#print axioms step_memory_spanIndexOfAnyExcept_home_eq

/-- The same step through a home with the int64 operand of an eight-byte element. -/
@[cil_step high] theorem step_memory_spanIndexOfAnyExcept_i64_home_eq (width : Nat)
    (value : CIL.W64) (slot : Nat) (rest : List Value) :
    modelStep (some (.memory (.spanIndexOfAnyExcept width))) body pc frame
      (.scalar (.i64 value) :: .spanHome slot :: rest) memory =
      match spanView frame memory (.spanHome slot) with
      | .ok (.bufferSpan view) =>
        modelStep (some (.memory (.spanIndexOfAnyExcept width))) body pc frame
          (.scalar (.i64 value) :: .bufferSpan view :: rest) memory
      | .ok _ => .error .invalidState
      | .error fault => .error fault := by
  home_step_proof
#print axioms step_memory_spanIndexOfAnyExcept_i64_home_eq

/-- A reversal through a home steps on the view its slot holds; any other slot faults. -/
@[cil_step high] theorem step_memory_spanReverse_home_eq (slot : Nat) (rest : List Value) :
    modelStep (some (.memory .spanReverse)) body pc frame (.spanHome slot :: rest) memory =
      match spanView frame memory (.spanHome slot) with
      | .ok (.bufferSpan view) => modelStep (some (.memory .spanReverse)) body pc frame
        (.bufferSpan view :: rest) memory
      | .ok _ => .error .invalidState
      | .error fault => .error fault := by
  home_step_proof
#print axioms step_memory_spanReverse_home_eq

-- Array length: `ldlen` validates the array's view first, then faults on the null array.
/-- `ldlen` of an array validates its view, then throws on the null array and pushes the length
    of any other as a native integer. -/
theorem step_ldlen_array_eq (view : ArrayView) (rest : List Value) :
    step body .ldlen pc args frame (.array view :: rest) memory = do
      let _ ← checkedAt view.reference 0 (view.validate memory)
      if view.reference == .null then .error (.thrown .nullReference) else
        return .next (pc + 1) (.scalar (.i64 (BitVec.ofNat 64 view.length)) :: rest) frame
          memory := by
  rw [step_ldlen_eq]
  simp only [instructionStep, instruction, elementInstruction, cil_guard, unspecifiedOperands,
    List.take, List.any, Value.hasUnspecified, Bool.or_false, Bool.false_eq_true, ite_false,
    bind_assoc, bind_ite, pure_bind]
  all_goals first | rfl | (split <;> rfl)
#print axioms step_ldlen_array_eq

/-- `ldlen` of a non-null array pushes its length as a native integer once its view validates. -/
@[cil_step high] theorem step_ldlen_address_eq (array : Reference) (length : Nat)
    (element : CIL.ArrayElement) (rest : List Value) :
    step body .ldlen pc args frame (.array ⟨.address array, length, element⟩ :: rest) memory = do
      let _ ← checkedAt (.address array) 0
        (ArrayView.validate ⟨.address array, length, element⟩ memory)
      return .next (pc + 1) (.scalar (.i64 (BitVec.ofNat 64 length)) :: rest) frame memory := by
  rw [step_ldlen_array_eq]
  rfl
#print axioms step_ldlen_address_eq

/-- `ldlen` of the null array throws `NullReferenceException` once its view validates. -/
@[cil_step high] theorem step_ldlen_null_eq (length : Nat) (element : CIL.ArrayElement)
    (rest : List Value) :
    step body .ldlen pc args frame (.array ⟨.null, length, element⟩ :: rest) memory =
      checkedAt .null 0 (ArrayView.validate ⟨.null, length, element⟩ memory) >>= fun _ =>
        .error (.thrown .nullReference) := by
  rw [step_ldlen_array_eq]
  rfl
#print axioms step_ldlen_null_eq

-- Null references; `isNullRef` makes no access, so it answers for expired references too.
@[cil_step high] theorem step_memory_nullRef_eq (stack : List Value) :
    modelStep (some (.memory .nullRef)) body pc frame stack memory =
      .ok (.next (pc + 1) (.reference .null :: stack) frame memory) := by
  memory_step_proof

@[cil_step high] theorem step_memory_isNullRef_null_eq (rest : List Value) :
    modelStep (some (.memory .isNullRef)) body pc frame (.reference .null :: rest) memory =
      .ok (.next (pc + 1) (.scalar (.i32 1) :: rest) frame memory) := by
  memory_step_proof

@[cil_step high] theorem step_memory_isNullRef_address_eq (r : Reference) (rest : List Value) :
    modelStep (some (.memory .isNullRef)) body pc frame (.reference (.address r) :: rest) memory =
      .ok (.next (pc + 1) (.scalar (.i32 0) :: rest) frame memory) := by
  memory_step_proof

end MemoryEquations

#print axioms step_memory_bigMul64_eq
#print axioms step_memory_bigMul64_signed_eq
#print axioms step_memory_divRemOut32_eq
#print axioms step_memory_divRemOut64_eq
#print axioms step_memory_copyBlock_eq
#print axioms step_memory_initBlock_eq
#print axioms step_memory_load128_eq
#print axioms step_memory_load256_eq
#print axioms step_memory_load512_eq
#print axioms step_memory_load128_readOnly_eq
#print axioms step_memory_load256_readOnly_eq
#print axioms step_memory_load512_readOnly_eq
#print axioms step_memory_store128_eq
#print axioms step_memory_store128_snapshot_eq
#print axioms step_memory_store256_eq
#print axioms step_memory_store256_snapshot_eq
#print axioms step_memory_store512_eq
#print axioms step_memory_store512_snapshot_eq
#print axioms step_memory_vector128Load_eq
#print axioms step_memory_vector128Load_readOnly_eq
#print axioms step_memory_vector128LoadAt_eq
#print axioms step_memory_vector128LoadAt_readOnly_eq
#print axioms step_memory_vector128Store_eq
#print axioms step_memory_vector128Store_snapshot_eq
#print axioms step_memory_vector128StoreAt_eq
#print axioms step_memory_vector128StoreAt_snapshot_eq
#print axioms step_memory_asRef_eq
#print axioms step_memory_asRef_readOnly_eq
#print axioms step_memory_add_signed_i32_eq
#print axioms step_memory_add_signed_i64_eq
#print axioms step_memory_add_unsigned_i64_eq
#print axioms step_memory_add_readOnly_signed_i32_eq
#print axioms step_memory_add_readOnly_signed_i64_eq
#print axioms step_memory_add_readOnly_unsigned_i64_eq
#print axioms step_memory_bitcastValue_eq
#print axioms step_memory_bitcastByteBool_i32_eq
#print axioms step_memory_bitcastByteBool_i8_eq
#print axioms step_memory_spanFromReference_eq
#print axioms step_memory_spanFromReference_readOnly_eq
#print axioms step_memory_spanReference_eq
#print axioms step_memory_spanReference_view_eq
#print axioms step_memory_spanReference_readOnlyView_eq
#print axioms step_memory_spanItem_eq
#print axioms step_memory_spanLength_eq
#print axioms step_memory_nullRef_eq
#print axioms step_memory_isNullRef_null_eq
#print axioms step_memory_isNullRef_address_eq

end CIL.Safety
