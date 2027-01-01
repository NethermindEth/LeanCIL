import CIL.Safety.Execution
import CIL.Safety.ObjectSteps
import CIL.Safety.SymbolicExecution
import CIL.Extraction.Translation

/-! # Supplied-array operations retain null, bounds, initialization and authority checks -/

namespace Tests.PrimitiveArrays
open CIL.Safety

private def rawArray (opcode : Nat) (operand : CIL.Extraction.RawOperand := .none) :
    CIL.Extraction.RawInstruction := ⟨0, opcode, operand⟩

/-- The element type `System.Int32`. -/
private def int32 : CIL.Extraction.TypeExpr := .primitive .int32

/-- The struct `Record`, at layout index 0. -/
private def record : CIL.Extraction.TypeExpr := .aggregate "Record" 0

/-- The element type `System.UInt32`. -/
private def uint32 : CIL.Extraction.TypeExpr := .primitive .uint32

/-- A static method without arguments; the stack transfers below read none of its fields. -/
private def holder : CIL.Extraction.RawMethod := {
  token := 0x06000001, owner := "Scope::Fixture", hasThis := false, explicitThis := false,
  callingConvention := 0, attributes := 0, implementation := 0, returnType := .void,
  parameters := [], locals := [], initLocals := true, maxStack := 3, genericParameters := [],
  code := [] }

/-- The stack kinds the raw array instruction `opcode` leaves on `stack`. -/
private def transfer (opcode : Nat) (stack : List CIL.Extraction.ScalarKind) :
    Option (List CIL.Extraction.ScalarKind) :=
  CIL.Extraction.scalarTransfer holder (rawArray opcode) stack

/-- Array equality accepts only the null literal on the other side. Unsigned greater-than
    tests presence with the literal on top, and no comparison admits array ordering. -/
theorem array_null_operands :
    let array := CIL.Extraction.ScalarKind.array .signed32
    transfer 65025 [array, .nullObject] = some [.word32] ∧
    transfer 65027 [.nullObject, array] = some [.word32] ∧
    transfer 65027 [array, .nullObject] = none ∧
    transfer 65025 [array, array] = none ∧
    transfer 65025 [.object, array] = none ∧
    transfer 65025 [.reference, array] = none ∧
    transfer 65025 [.word32, array] = none ∧
    transfer 65029 [.nullObject, array] = none ∧
    CIL.Extraction.scalarOpMatches none (rawArray 65025) [array, array] .ceq = false ∧
    CIL.Extraction.scalarOpMatches none (rawArray 45 (.target 2)) [.other] (.brtrue 2) = false :=
  by decide +kernel
#print axioms array_null_operands

/-- Short and long array branches consume their arguments and preserve the encoded target.
    Neither two value arrays nor an ordered comparison can use an equality branch. -/
theorem array_null_branches :
    let array := CIL.Extraction.ScalarKind.array .signed32
    let accepts := fun opcode stack emitted =>
      let raw := rawArray opcode (.target 2)
      CIL.Extraction.scalarTransfer holder raw stack == some [] &&
        CIL.Extraction.scalarOpMatches none raw stack emitted
    ([44, 57].all fun opcode => accepts opcode [array] (.brfalse 2)) = true ∧
    ([45, 58].all fun opcode => accepts opcode [array] (.brtrue 2)) = true ∧
    ([[array, .nullObject], [.nullObject, array]].all fun stack =>
      [46, 59].all (fun opcode => accepts opcode stack (.beq 2)) &&
      [51, 64].all (fun opcode => accepts opcode stack (.bne_un 2))) = true ∧
    transfer 51 [array, array] = none ∧
    transfer 53 [.nullObject, array] = none := by decide +kernel

#print axioms array_null_branches

/-- A typed load cannot claim an element token differing from the supplied array type, and emits
    exactly the element type its token names. -/
theorem wrong_element_token :
    CIL.Extraction.scalarTransfer holder (rawArray 163 (.type uint32))
      [.word32, .array .signed32] = none ∧
    CIL.Extraction.scalarTransfer holder (rawArray 163 (.type int32))
      [.word32, .array .signed32] = some [.word32] ∧
    CIL.Extraction.scalarOpMatches none (rawArray 163 (.type uint32)) [.word32, .array .unsigned32]
      (.ldelem_any int32) = false ∧
    CIL.Extraction.scalarOpMatches none (rawArray 163 (.type uint32)) [.word32, .array .unsigned32]
      (.ldelem_any uint32) = true := by decide +kernel
#print axioms wrong_element_token

/-- Equal physical widths do not make native and fixed-width array accesses interchangeable. -/
theorem native_element_mismatch :
    transfer 151 [.word32, .array .nativeInt] = some [.native] ∧
    transfer 151 [.word32, .array .signed64] = none ∧
    transfer 150 [.word32, .array .nativeInt] = none := by decide +kernel
#print axioms native_element_mismatch

/-- A native-width array store requires a native stack value, not an int64 claim. -/
theorem native_store_mismatch :
    transfer 155 [.native, .word32, .array .nativeInt] = some [] ∧
    transfer 155 [.word64, .word32, .array .nativeInt] = none := by decide +kernel
#print axioms native_store_mismatch

/-- Unsupported floating-point loads cannot certify an integer load via equal stack effects. -/
theorem float_load_forgery :
    CIL.Extraction.scalarEmissionMatches none none (rawArray 152) [.word32, .array .signed32]
      (.ldelem .i4) = false ∧
    CIL.Extraction.scalarEmissionMatches none none (rawArray 152) [.word32, .array .signed32]
      (.ldelem_any int32) = false := by decide +kernel
#print axioms float_load_forgery

/-- An ordinary int64 is not a valid array index in raw CIL stack evidence. -/
theorem invalid_index_kind :
    transfer 148 [.word32, .array .signed32] = some [.word32] ∧
    transfer 148 [.native, .array .signed32] = some [.word32] ∧
    transfer 148 [.word64, .array .signed32] = none := by decide +kernel
#print axioms invalid_index_kind

private def memory : Memory := {
  allocations := fun identity =>
    if identity == 0 then some ⟨.managedHeap, ⟨16, 8, []⟩, true, [16]⟩
    else if identity == 1 then some ⟨.managedHeap, ⟨0, 8, []⟩, true, [0]⟩ else none
  cells := fun _ offset => ⟨if offset == 0 then 255 else 0, true⟩
  views := [⟨0, 0, 16, true, true⟩]
  nextIdentity := 2 }

private def words : ArrayView := ⟨.address ⟨0, 0⟩, 4, .signed32⟩
private def bytes : ArrayView := ⟨.address ⟨0, 0⟩, 16, .signed8⟩
private def noAuthority : Memory := { memory with views := [] }
private def uninitialized : Memory := { memory with cells := fun _ _ => ⟨0, false⟩ }

/-- A non-null empty array needs no read permission. Malformed views and non-null object
    operands never establish a Boolean result. -/
theorem array_null_validation :
    arrayNullTest noAuthority true ⟨.address ⟨1, 0⟩, 0, .signed32⟩ .null = .ok true ∧
    arrayNullTest noAuthority false ⟨.null, 0, .signed32⟩ .null = .ok true ∧
    (arrayNullTest memory true { words with length := 5 } .null).isOk = false ∧
    arrayNullTest memory false words (.address ⟨0, 0⟩) = .error .invalidState := by
  exact ⟨rfl, rfl, rfl, rfl⟩
#print axioms array_null_validation

/-- The next instruction and resulting stack of a successful null test at pc 0. -/
private def nullStep (op : CIL.Instruction) (stack : List Value) :
    Option (Nat × List Value) :=
  let body : CIL.Method := { returnsValue := false, locals := [], code := [op, .ret, .ret] }
  match step body op 0 [] ⟨0, [], [], 0, []⟩ stack noAuthority with
  | .ok (.next next values ..) => some (next, values)
  | _ => none

/-- Equality is symmetric. The `cgt.un` presence test takes the array on the left. -/
private def arrayTests (view : ArrayView) (present : Bool) : Bool :=
  let array := Value.array view
  let literal := Value.object .null
  let jump := fun (taken : Bool) => some (if taken then 2 else 1, ([] : List Value))
  let result := fun (holds : Bool) => some (1, [Value.scalar (.i32 (if holds then 1 else 0))])
  nullStep (.brtrue 2) [array] == jump present &&
    nullStep (.brfalse 2) [array] == jump (!present) &&
    nullStep .cgt_un [literal, array] == result present &&
    [[array, literal], [literal, array]].all fun stack =>
      nullStep .ceq stack == result (!present) &&
      nullStep (.beq 2) stack == jump (!present) &&
      nullStep (.bne_un 2) stack == jump present

/-- Null and live views take opposite branches even at length zero. A non-null object
    and a value array cannot be compared. -/
theorem array_null_steps :
    arrayTests ⟨.null, 0, .signed32⟩ false = true ∧
    arrayTests ⟨.address ⟨1, 0⟩, 0, .signed32⟩ true = true ∧
    arrayTests words true = true ∧
    nullStep .cgt_un [.array words, .object .null] = none ∧
    nullStep .ceq [.array words, .array words] = none ∧
    nullStep .ceq [.object (.address ⟨0, 0⟩), .array words] = none := by
  decide +kernel

#print axioms array_null_steps

/-- Distinct high-bit bytes distinguish load widths, byte order and narrow sign extension. -/
private def numericMemory : Memory :=
  { memory with cells := fun _ offset =>
      { bits := BitVec.ofNat 8 (128 + offset), initialized := true } }

/-- Every admitted numeric suffix, including distinct signed and unsigned encodings. -/
private def numericKinds : List CIL.NumericKind := [.i1, .u1, .i2, .u2, .i4, .u4, .i8, .i]

/-- The `ldind` of a kind. -/
private def numericLoad (kind : CIL.NumericKind) : MemoryStep := instruction (.ldind kind)

/-- Every suffix loads its exact value, with sign or zero extension for the narrow kinds. -/
theorem numeric_kind_load_values :
    numericKinds.map (fun kind =>
      (numericLoad kind [.reference (.address { allocation := 0, offset := 0 })]
        numericMemory).map Prod.snd) =
    [.ok [.scalar (.i32 0xFFFFFF80)], .ok [.scalar (.i32 0x80)],
      .ok [.scalar (.i32 0xFFFF8180)], .ok [.scalar (.i32 0x8180)],
      .ok [.scalar (.i32 0x83828180)], .ok [.scalar (.i32 0x83828180)],
      .ok [.scalar (.i64 0x8786858483828180)],
      .ok [.scalar (.i64 0x8786858483828180)]] := rfl
#print axioms numeric_kind_load_values

/-- The `stind` of a kind. -/
private def numericStore (kind : CIL.NumericKind) : MemoryStep := instruction (.stind kind)

/-- Each store keeps the low bytes in little-endian order and preserves the following bytes. -/
theorem numeric_kind_store_bytes :
    ([(.i1, .i32 0x44332211), (.u1, .i32 0x44332211),
      (.i2, .i32 0x44332211), (.u2, .i32 0x44332211),
      (.i4, .i32 0x44332211), (.u4, .i32 0x44332211),
      (.i8, .i64 0x8877665544332211), (.i, .i64 0x8877665544332211)] :
      List (Prod CIL.NumericKind CIL.Value)).map (fun (kind, value) => do
        let (stored, _) <- numericStore kind
          [.scalar value, .reference (.address { allocation := 0, offset := 0 })] numericMemory
        checkedAt (.address { allocation := 0, offset := 0 }) 8
          (read stored { allocation := 0, offset := 0 } 8 1)) =
    [.ok [0x11, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87],
      .ok [0x11, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87],
      .ok [0x11, 0x22, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87],
      .ok [0x11, 0x22, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87],
      .ok [0x11, 0x22, 0x33, 0x44, 0x84, 0x85, 0x86, 0x87],
      .ok [0x11, 0x22, 0x33, 0x44, 0x84, 0x85, 0x86, 0x87],
      .ok [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88],
      .ok [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88]] := rfl
#print axioms numeric_kind_store_bytes

/-- Length is native-sized and does not read array data or require read authority. -/
theorem length_without_authority :
    elementInstruction .ldlen [.array words] noAuthority =
      .ok (noAuthority, [.scalar (.i64 4)]) := rfl
#print axioms length_without_authority

/-- A non-null empty array has length zero. -/
theorem empty_length :
    elementInstruction .ldlen [.array ⟨.address ⟨1, 0⟩, 0, .signed32⟩] memory =
      .ok (memory, [.scalar (.i64 0)]) := rfl
#print axioms empty_length

/-- Null is distinct from an empty array and raises the named runtime exception. -/
theorem null_length :
    elementInstruction .ldlen [.array ⟨.null, 0, .signed32⟩] memory =
      .error (.thrown .nullReference) := rfl
#print axioms null_length

/-- The raw null literal has the same runtime array-null behavior. -/
theorem literal_null_length :
    elementInstruction .ldlen [.object .null] memory =
      .error (.thrown .nullReference) := rfl
#print axioms literal_null_length

/-- A null byref, as `Unsafe.NullRef` produces, is not an array and has no length. -/
theorem byref_null_not_array :
    elementInstruction .ldlen [.reference .null] memory = .error .invalidState := rfl
#print axioms byref_null_not_array

/-- Narrow signed loads extend the stored byte. -/
theorem signed_byte_read :
    typedElementInstruction (.value .signed8) false [.scalar (.i32 0), .array bytes] memory =
      .ok (memory, [.scalar (.i32 4294967295)]) := rfl
#print axioms signed_byte_read

/-- The unsigned encoding reads the same byte without sign extension. -/
theorem unsigned_byte_read :
    typedElementInstruction (.value .unsigned8) false [.scalar (.i32 0), .array bytes] memory =
      .ok (memory, [.scalar (.i32 255)]) := rfl
#print axioms unsigned_byte_read

/-- Native indices are accepted without truncating them to int32. -/
theorem native_index :
    typedElementInstruction (.value .signed32) false [.scalar (.i64 0), .array words] memory =
      .ok (memory, [.scalar (.i32 255)]) := rfl
#print axioms native_index

/-- Index equal to length is outside the array even if its address could be a sentinel. -/
theorem end_index_rejected :
    typedElementInstruction (.value .signed32) false [.scalar (.i32 4), .array words] memory =
      .error (.thrown .indexOutOfRange) := rfl
#print axioms end_index_rejected

/-- Negative int32 indexes are out of bounds. -/
theorem negative_index_rejected :
    typedElementInstruction (.value .signed32) false
      [.scalar (.i32 4294967295), .array words] memory =
      .error (.thrown .indexOutOfRange) := rfl
#print axioms negative_index_rejected

/-- A high native index cannot wrap into the array. -/
theorem high_native_index_rejected :
    typedElementInstruction (.value .signed32) false
      [.scalar (.i64 18446744073709551615), .array words] memory =
      .error (.thrown .indexOutOfRange) := rfl
#print axioms high_native_index_rejected

/-- Null is checked before index bounds. -/
theorem null_before_bounds :
    typedElementInstruction (.value .signed32) false
      [.scalar (.i32 4294967295), .array ⟨.null, 0, .signed32⟩] memory =
      .error (.thrown .nullReference) := rfl
#print axioms null_before_bounds

/-- Array shape does not grant read authority. -/
theorem unreadable_rejected :
    typedElementInstruction (.value .signed32) false [.scalar (.i32 0), .array words] noAuthority =
      .error (.memory .unreadable (.address ⟨0, 0⟩) 4) := rfl
#print axioms unreadable_rejected

/-- An array value cannot make uninitialized data readable. -/
theorem uninitialized_rejected :
    typedElementInstruction (.value .signed32) false
      [.scalar (.i32 0), .array words] uninitialized =
      .error (.memory .uninitialized (.address ⟨0, 0⟩) 4) := rfl
#print axioms uninitialized_rejected

/-- Writes need authority even though the array itself has no readonly-view flag. -/
theorem unwritable_rejected :
    typedElementInstruction (.value .signed32) true
      [.scalar (.i32 7), .scalar (.i32 1), .array words]
      noAuthority = .error (.memory .unwritable (.address ⟨0, 4⟩) 4) := rfl
#print axioms unwritable_rejected

/-- The selected element is initialized by a store without reading its previous contents. -/
theorem store_initializes_element :
    (do
      let (updated, _) ← typedElementInstruction (.value .signed32) true
        [.scalar (.i32 305419896), .scalar (.i32 1), .array words] uninitialized
      typedElementInstruction (.value .signed32) false [.scalar (.i32 1), .array words] updated :
        ExecutionResult (Memory × List Value)).map Prod.snd = .ok [.scalar (.i32 305419896)] := rfl
#print axioms store_initializes_element

/-- Bytes on both sides of the updated element retain their initial values. -/
theorem store_preserves_neighbors :
    (typedElementInstruction (.value .signed32) true
      [.scalar (.i32 7), .scalar (.i32 1), .array words] memory).map
        (fun (updated, _) => (updated.cells 0 0, updated.cells 0 8)) =
      .ok (memory.cells 0 0, memory.cells 0 8) := rfl
#print axioms store_preserves_neighbors

/-- A typed access to an element of no inline storage faults: a class element is an ill-typed
    state, and a by-ref-like struct or floating-point element is unsupported. -/
theorem typed_shapes_refused :
    typedElementInstruction (.reference int32) false [.scalar (.i32 0), .array words] memory =
      .error .invalidState ∧
    typedElementInstruction (.unsupported CIL.ElementShape.byRefLikeElement) false
      [.scalar (.i32 0), .array words] memory =
      .error (.unsupported CIL.ElementShape.byRefLikeElement) ∧
    typedElementInstruction (.unsupported CIL.ElementShape.unsupportedType) true
      [.scalar (.i32 0), .scalar (.i32 0), .array words] memory =
      .error (.unsupported CIL.ElementShape.unsupportedType) := ⟨rfl, rfl, rfl⟩
#print axioms typed_shapes_refused

/-- A valid array cannot be read using an unrelated element width. -/
theorem wrong_width_rejected :
    typedElementInstruction (.value .signed64) false [.scalar (.i32 0), .array words] memory =
      .error .invalidState := rfl
#print axioms wrong_width_rejected

/-- Invalid backing extents fail as model errors, not as expected runtime exceptions. -/
theorem invalid_extent_rejected :
    elementInstruction .ldlen [.array { words with length := 5 }] memory =
      .error (.memory .outsideAllocation (.address ⟨0, 0⟩) 0) := rfl
#print axioms invalid_extent_rejected

/-- Array homes preserve the element identity and shape across local stores and loads. -/
theorem array_local_round_trip :
    (do
      let (slot, updated) ← storeLocal memory (.array .signed32 none) (.array words)
      loadLocal updated slot) = .ok (.array words) := rfl
#print axioms array_local_round_trip

/-- A null literal stored in a typed array home becomes that array type's null value. -/
theorem null_local_round_trip :
    (do
      let (slot, updated) ← storeLocal memory (.array .signed32 none) (.object .null)
      loadLocal updated slot) = .ok (.array ⟨.null, 0, .signed32⟩) := rfl
#print axioms null_local_round_trip

/-- The maximum modeled payload initializes without enumerating its elements. -/
theorem allocation_maximum_constant_initialization :
    (match allocateArray memory .unsigned8 maxArrayLength with
     | .ok (view, result) => view.length == maxArrayLength &&
         (result.cells memory.nextIdentity (maxArrayLength - 1)).initialized &&
         (result.cells memory.nextIdentity (maxArrayLength - 1)).bits == 0
     | .error _ => false) = true := by decide +kernel
#print axioms allocation_maximum_constant_initialization

/-- Counts above the array ceiling fail before allocation. A native count too large for
an Int32 fails at the preceding conversion. -/
theorem allocation_extent_exceptions :
    newArray memory .signed32 (.i32 (maxArrayLength + 1)) = .error (.thrown .outOfMemory) ∧
    newArray memory .unsigned8 (.i64 0x7fffffff) = .error (.thrown .outOfMemory) ∧
    newArray memory .unsigned8 (.i64 0x80000000) = .error (.thrown .overflow) := ⟨rfl, rfl, rfl⟩
#print axioms allocation_extent_exceptions

/-- A forged allocator watermark is rejected instead of establishing an allocation exception. -/
theorem allocation_identity_reuse_is_not_exception :
    (match newArray { memory with nextIdentity := 0 } .signed32 (.i32 2) with
     | .error fault => fault == .memory .identityReuse .null 8
     | .ok _ => false) = true := by decide +kernel
#print axioms allocation_identity_reuse_is_not_exception

/-- Native negative lengths retain the CLI overflow exception. -/
theorem native_negative_array_length :
    (match newArray memory .signed32 (.i64 (2^63)) with
     | .error fault => fault == .thrown .overflow
     | .ok _ => false) = true := by decide +kernel
#print axioms native_negative_array_length

/-- Unsupported element extents cannot claim an expected exception through their length. -/
theorem unsupported_allocation_is_not_exception :
    (match newArray memory (.aggregate "Record" (2^16)) (.i32 (-1)) with
     | .error fault => fault == .unsupported "Unsupported array element allocation"
     | .ok _ => false) = true := by decide +kernel
#print axioms unsupported_allocation_is_not_exception

/-- A zero-width composite cannot form an array even when its length is zero. -/
theorem zero_width_allocation_rejected :
    (newArray memory (.aggregate "Record" 0) (.i32 0)).isOk = false := rfl
#print axioms zero_width_allocation_rejected

/-- Maximum supported component size and count stay bounded without materializing cells. -/
theorem composite_maximum_constant_initialization :
    (match allocateArray memory (.aggregate "Record" (2^16 - 1)) maxArrayLength with
     | .ok (view, result) => view.length == maxArrayLength &&
         (view.validate result).isOk &&
         (result.cells memory.nextIdentity (maxArrayLength * (2^16 - 1) - 1)).initialized &&
         (result.cells memory.nextIdentity 0).bits == 0
     | .error _ => false) = true := by decide +kernel
#print axioms composite_maximum_constant_initialization

/-- Ref-like containment is accepted only when the enclosing struct is also ref-like. -/
theorem byref_like_layout_containment :
    let child : CIL.Extraction.RawLayout :=
      { identity := "Child", explicit := false, packing := 0, declaredSize := 0,
        fields := [], byRefLike := true }
    let parent : CIL.Extraction.RawLayout :=
      { identity := "Parent", explicit := false, packing := 0, declaredSize := 0,
        fields := [⟨.aggregate 0, none⟩] }
    (CIL.Extraction.computeLayouts [child, { parent with byRefLike := true }]).isSome = true ∧
      CIL.Extraction.computeLayouts [child, parent] = none := by decide +kernel
#print axioms byref_like_layout_containment

/-- Native length operands certify, while raw int64 stack kinds do not. -/
theorem allocation_native_kind :
    CIL.Extraction.scalarOpMatches none
      (rawArray 141 (.type (.primitive .int32)))
      [.native] (.newarr int32) = true ∧
    CIL.Extraction.scalarOpMatches none
      (rawArray 141 (.type (.primitive .int32)))
      [.word64] (.newarr int32) = false := by decide +kernel
#print axioms allocation_native_kind

/-- `newarr` carries the raw token itself: another element type, even one of equal width, or
    the same struct under another identity or layout index, does not match it. -/
theorem allocation_token_mismatch :
    CIL.Extraction.scalarOpMatches none (rawArray 141 (.type int32)) [.word32]
      (.newarr (.primitive .uint32)) = false ∧
    CIL.Extraction.scalarOpMatches none (rawArray 141 (.type record)) [.word32]
      (.newarr (.aggregate "Other" 0)) = false ∧
    CIL.Extraction.scalarOpMatches none (rawArray 141 (.type record)) [.word32]
      (.newarr (.aggregate "Record" 1)) = false ∧
    CIL.Extraction.scalarOpMatches none (rawArray 141 (.type record)) [.word32]
      (.newarr record) = true := by decide +kernel
#print axioms allocation_token_mismatch

/-- Checked layouts holding one 5-byte struct under the identity `Record`. -/
private def recordEnvironment : CIL.LayoutEnvironment :=
  { rawLayouts :=
      [{ identity := "Record", explicit := false, packing := 0, declaredSize := 0, fields := [] }]
    layouts := #[⟨⟨5, []⟩, 1, []⟩] }

/-- `newarr` of two `Record` elements in a body over `recordEnvironment`. -/
@[cil_code] def aggregating : CIL.Method :=
  { returnsValue := true, locals := [], environment := recordEnvironment,
    code := [.ldc_i4 2, .newarr record, .ret] }

/-- A struct array takes its stride from the body's checked layout, not from the instruction;
    without a layout entry for the struct the allocation is outside the model. -/
theorem aggregate_stride_from_environment :
    (match invoke [aggregating] 8 0 [] memory with
     | .ok (after, [.array view]) => view.elementType == .aggregate "Record" 5 &&
         view.length == 2 && (view.validate after).isOk
     | _ => false) = true ∧
    invoke [{ aggregating with environment := { recordEnvironment with layouts := #[] } }]
        8 0 [] memory = .error ⟨0, 1, .unsupported CIL.ElementShape.outsideLayouts⟩ :=
  ⟨by decide +kernel, rfl⟩
#print axioms aggregate_stride_from_environment

/-- A `newarr` step reduces through the body's element shape to a value allocation of the
    checked stride. -/
theorem aggregate_allocation_step (frame : Frame) (rest : List Value) :
    step aggregating (.newarr record) 1 [] frame (.scalar (.i32 2) :: rest) memory = do
      let (view, allocated) ← newArray memory (.aggregate "Record" 5) (.i32 2)
      return .next 2 (.array view :: rest) frame allocated := by
  simp only [cil_step, bind_assoc, pure_bind, Nat.reduceAdd]
#print axioms aggregate_allocation_step

end Tests.PrimitiveArrays
