import CIL.Extraction.Features
import CIL.Extraction.AtomicFields
import CIL.Extraction.UnsafeOffsets
import CIL.Extraction.UnsafeTransferModels
import CIL.Extraction.SpanModels
import CIL.Extraction.GuardModels
import CIL.Extraction.Prefixes
import CIL.Extraction.RuntimeModels
import CIL.Resolution

/-!
# Scalar flow

CIL arithmetic opcodes are untyped: `add` adds two `int32`s, two `int64`s or a native int
and an `int32`. The emitted instruction set is explicit about width, so extraction must
pick the right encoding from the operand types. `ScalarFlowValid` checks those choices: it
tracks the kind of every stack slot at every reachable pc (taken from the feature
certificate), recomputes each transfer from raw metadata and signatures, and requires each
covered arithmetic, conversion, constant and compare-branch opcode to emit exactly the
encoding its operand kinds imply.

External call signatures are compared byte by byte; byte literals below are ASCII.
-/

namespace CIL.Extraction

attribute [local instance high] numberMemDecidable conditionDecidable

/-- The evaluation-stack kind of a value, as far as scalar encodings care. -/
inductive ScalarKind where
  | word32 | word64 | native | reference | nullObject | other
  /-- A class instance reference of an admitted object type. -/
  | object
  /-- A class reference loaded from a field of an `opaqueFieldType` other than a shared array
      pool, of a class the model does not name: only a store into such a field, a type test or a
      null test takes it. -/
  | opaque
  | array (element : ArrayElement)
  | enumSpan (element : ArrayElement) (writable : Bool) (reference : Bool)
  /-- A byte memory or the address of its home, distinct from a span with the same access. -/
  | byteMemory (writable : Bool) (reference : Bool)
  | methodPointer (signature : ManagedSignature)
  | methodTable (signature : ManagedSignature)
  | nativeMethodTable (signature : ManagedSignature)
  deriving DecidableEq, Repr

/-- The claimed stack kinds (top first) at each raw pc; `none` where the pc is unreachable. -/
abbrev ScalarCertificate := List (Option (List ScalarKind))

/-- Small integers widen to `word32`. An enum takes the stack kind of its integer storage. -/
def scalarType : TypeExpr → ScalarKind
  | .enum _ storage => if storage.width == 8 then .word64 else .word32
  | .pointer .void => .other
  | .byref element => match scalarType element with
      | .enumSpan identity writable _ => .enumSpan identity writable true
      | .byteMemory writable _ => .byteMemory writable true
      | _ => .reference
  | .pointer _ => .reference
  | .array (.object ..) => .object
  | .array element => match managedSignature element with
    | some signature => .methodTable signature
    | none => (arrayElementType element).map ScalarKind.array |>.getD .other
  | type@(.functionPointer ..) => (managedSignature type).map ScalarKind.methodPointer |>.getD .other
  | .object .. => .object
  | type@(.apply (.objectConstructor ..) _) =>
    if (arrayPoolElement type).isSome || (listElement type).isSome then .object else .other
  | type@(.apply _ (.primitive .byte)) =>
    match type.byteMemoryAccess? with
    | some writable => .byteMemory writable false
    | none => .other
  | type@(.apply _ element@(.enum ..)) =>
    match spanStorage type, arrayElementType element with
    | some (.span _ writable), some identity => .enumSpan identity writable false
    | _, _ => .other
  | .primitive type => match type with
    | .intPtr | .uintPtr => .native
    | .int64 | .uint64 => .word64
    | .boolean | .char | .sbyte | .byte | .int16 | .uint16 | .int32 | .uint32 => .word32
    | .single | .double => .other
  -- CoreLib defines its own primitives; a runtime-scope atom has no storage.
  | .atom scope name _ =>
    if scope != coreLibraryScope then .other
    else if name ∈ ["System.IntPtr", "System.UIntPtr"] then .native
    else if name ∈ ["System.Int64", "System.UInt64"] then .word64
    else if name ∈ ["System.Boolean", "System.Char", "System.SByte", "System.Byte", "System.Int16",
      "System.UInt16", "System.Int32", "System.UInt32"] then .word32 else .other
  | _ => .other

/-- The stack kind of the receiver of an instance method declared by `owner`: an object
    reference for a class, an instantiated generic class or `System.Object`, a byref for a value
    type. A `constrained.` call passes its receiver by address, so the instantiated interface it
    names takes a byref. -/
def receiverKind (owner : TypeExpr) (constrained : Bool := false) : ScalarKind :=
  match owner with
  | .object .. => .object
  | _ => if owner == .atom runtimeScope "System.Object" .classType ||
        (arrayPoolElement owner).isSome || (listElement owner).isSome ||
        !constrained && owner.objectApplication then .object
    else scalarType (.byref owner)

private def numeric (kind : ScalarKind) : Bool := kind ∈ [.word32, .word64, .native]

/-- A value of kind `value` may be stored in a slot of kind `home`; `word64` and `native`
    share one representation on the admitted 64-bit targets. -/
private def storageCompatible (value home : ScalarKind) : Bool :=
  value == home || (value == .nullObject &&
    (match home with | .array _ | .methodTable _ | .object => true | _ => false)) ||
    value ∈ [.word64, .native] && home ∈ [.word64, .native]

/-- Two-operand arithmetic: `add` through `xor`, the overflow-checked forms, and `ceq`
    through `clt.un`. Shifts are handled separately. -/
private def scalarBinary : Nat → Bool
  | 88 | 89 | 90 | 91 | 92 | 93 | 94 | 95 | 96 | 97 | 214 | 215 | 216 | 217 | 218 | 219
  | 65025 | 65026 | 65027 | 65028 | 65029 => true
  | _ => false

/-- `ceq`, `cgt`, `cgt.un`, `clt` and `clt.un`, which push an `int32`. -/
private def comparison (opcode : Nat) : Bool := 65025 <= opcode && opcode <= 65029

/-- Integer conversions, plain and overflow-checked; floating-point conversions are not covered. -/
private def conversion : Nat → Bool
  | 103 | 104 | 105 | 106 | 109 | 110 | 130 | 131 | 132 | 133 | 134 | 135 | 136 | 137 | 138 | 139
  | 179 | 180 | 181 | 182 | 183 | 184 | 185 | 186 | 209 | 210 | 211 | 212 | 213 | 224 => true
  | _ => false

/-- Two-operand conditional branches, short and long forms (`beq` through `blt.un`). -/
private def compareBranch (opcode : Nat) : Bool :=
  (46 <= opcode && opcode <= 55) || (59 <= opcode && opcode <= 68)

/-- `bne.un` and the unsigned orderings; CoreCLR widens a mixed int32 operand by provenance. -/
private def unsignedBranch (opcode : Nat) : Bool :=
  (51 <= opcode && opcode <= 55) || (64 <= opcode && opcode <= 68)

/-- Raw array opcodes in the supported integer, element-address and class reference subset. -/
private def arrayCovered (opcode : Nat) : Bool :=
  (142 ≤ opcode && opcode ≤ 151) ||
    (155 ≤ opcode && opcode ≤ 159) || opcode ∈ [154, 162, 163, 164]

/-- Null is a permitted array operand, but arbitrary opaque/reference values are not. -/
private def arrayOperand : ScalarKind → Option (Option ArrayElement)
  | .array element => some (some element)
  | .nullObject => some none
  | _ => none

/-- The stack after `ldlen`, `ldelem.ref` and `stelem.ref` on an array of class references, which
    is an object; a null array reaches the same operations, which throw for it. -/
private def referenceArrayStep (instruction : RawInstruction) (stack : List ScalarKind) :
    Option (List ScalarKind) :=
  if instruction.operand != .none then none else
  match instruction.opcode, stack with
  | 142, .object :: tail => some (.native :: tail)
  | 154, index :: array :: tail =>
    if index ∈ [.word32, .native] && array ∈ [.object, .nullObject] then some (.object :: tail)
    else none
  | 162, value :: index :: array :: tail =>
    if value ∈ [.object, .nullObject] && index ∈ [.word32, .native] &&
        array ∈ [.object, .nullObject] then some tail
    else none
  | _, _ => none

/-- Exact array stack transition, including primitive tokens and element types. -/
private def arrayStep (instruction : RawInstruction) (stack : List ScalarKind) :
    Option (List ScalarKind) := do
  if let some after := referenceArrayStep instruction stack then return after
  let opcode := instruction.opcode
  if opcode == 142 then
    let array :: tail := stack | none
    let _ ← arrayOperand array
    if instruction.operand == .none then return .native :: tail else none
  let store := (155 ≤ opcode && opcode ≤ 159) || opcode == 164
  let (value, input) := if store then (stack.head?, stack.drop 1) else (none, stack)
  let index :: array :: tail := input | none
  if index ∉ [.word32, .native] then none else pure ()
  let element ← arrayOperand array
  if opcode == 143 then
    let .type token := instruction.operand | none
    let expected ← arrayElementType token
    if element.isSome && element != some expected then none else
      return .reference :: tail
  if opcode ∈ [163, 164] then
    let .type token := instruction.operand | none
    let expected ← arrayElementType token
    if element.isSome && element != some expected then none else pure ()
    if expected.composite then
      if store then
        if value == some .other then return tail else none
      else return .other :: tail
  let (width, native) : Nat × Bool ←
    if opcode ∈ [163, 164] then do
      let .type token := instruction.operand | none
      let expected ← arrayElementType token
      if element.isSome && element != some expected then none else
        pure (expected.width, expected.native)
    else do
      if instruction.operand != .none then none else pure ()
      let (width, native) ← match opcode with
        | 144 | 145 | 156 => some (1, false) | 146 | 147 | 157 => some (2, false)
        | 148 | 149 | 158 => some (4, false) | 150 | 159 => some (8, false)
        | 151 | 155 => some (8, true)
        | _ => none
      if let some actual := element then
        if actual.composite then none else pure ()
        if actual.width != width || actual.native != native then none else pure ()
      pure (width, native)
  let kind := if native then ScalarKind.native else if width == 8 then .word64 else .word32
  if store then
    if value == some kind then return tail else none
  else return kind :: tail

/-- Array operations cannot be introduced through an unrelated stack-effect-only encoding. -/
private def arrayEmission : Instruction → Bool
  | .newarr _ => true
  | .ldlen | .ldelem _ | .ldelem_ref | .stelem _ | .stelem_ref | .ldelem_any _ | .stelem_any _
  | .ldelema .. => true
  | _ => false

/-- The emitted array operation agrees exactly with its independently decoded raw opcode: a
    decoded opcode emits its decoding after `previous`, the raw instruction before it, and a
    typed one the operation its element gives. -/
private def arrayMatches (previous : Option RawInstruction) (instruction : RawInstruction)
    (stack : List ScalarKind) (emitted : Instruction) (skipEncoding : Bool) : Bool :=
  if instruction.opcode == 141 then
    match instruction.operand, stack, emitted with
    | .type token, length :: _, .newarr element => length ∈ [.word32, .native] && token == element
    | _, _, _ => false
  else
    Instruction.valueOpcode instruction.opcode &&
      (skipEncoding || valueEncodingMatches previous instruction emitted)
/-- Opcodes whose emitted encoding the scalar check fixes: integer constants, arithmetic,
    shifts, `neg`, `not`, conversions and compare-branches. -/
def scalarCovered (opcode : Nat) : Bool :=
  opcode == 141 || arrayCovered opcode || (21 <= opcode && opcode <= 33) ||
    scalarBinary opcode || conversion opcode ||
    compareBranch opcode || opcode ∈ [20, 44, 45, 57, 58, 98, 99, 100, 101, 102]

/-- The emitted operation each covered non-branch opcode must produce. -/
private def scalarEncodingMatches (opcode : Nat) (emitted : Instruction) : Bool :=
  match opcode, emitted with
  -- Arithmetic, division and remainder.
  | 88, .add | 89, .sub | 90, .mul => true
  | 91, .div | 92, .div_un | 93, .rem | 94, .rem_un => true
  -- Bitwise, shifts, `neg` and `not`.
  | 95, .and | 96, .or | 97, .xor | 98, .shl | 99, .shr | 100, .shr_un
  | 101, .neg | 102, .not => true
  -- Conversions, wrapping and overflow-checked.
  | 103, .conv_i1 | 104, .conv_i2 | 105, .conv_i4 | 106, .conv_i8 | 109, .conv_u4
  | 110, .conv_u8 => true
  | 130, .conv_ovf_un .i1 | 131, .conv_ovf_un .i2 | 132, .conv_ovf_un .i4
  | 133, .conv_ovf_un .i8 | 134, .conv_ovf_un .u1 | 135, .conv_ovf_un .u2
  | 136, .conv_ovf_un .u4 | 137, .conv_ovf_un .u8 | 138, .conv_ovf_un .i
  | 139, .conv_ovf_un .u => true
  | 179, .conv_ovf .i1 | 180, .conv_ovf .u1 | 181, .conv_ovf .i2 | 182, .conv_ovf .u2
  | 183, .conv_ovf .i4 | 184, .conv_ovf .u4 | 185, .conv_ovf .i8 | 186, .conv_ovf .u8 => true
  | 209, .conv_u2 | 210, .conv_u1 | 211, .conv_i | 224, .conv_u => true
  | 212, .conv_ovf .i | 213, .conv_ovf .u => true
  -- Overflow-checked arithmetic and comparisons.
  | 214, .add_ovf | 215, .add_ovf_un | 216, .mul_ovf | 217, .mul_ovf_un
  | 218, .sub_ovf | 219, .sub_ovf_un => true
  | 65025, .ceq | 65026, .cgt | 65027, .cgt_un | 65028, .clt | 65029, .clt_un => true
  | _, _ => false

/-- The emitted branch each compare-branch opcode must produce, keeping its target. -/
private def branchEncodingMatches (opcode target : Nat) (emitted : Instruction) : Bool :=
  (comparisonBranchIndex opcode).any fun index => match index, emitted with
  | 0, .beq actual | 1, .bge actual | 2, .bgt actual | 3, .ble actual | 4, .blt actual
  | 5, .bne_un actual | 6, .bge_un actual | 7, .bgt_un actual | 8, .ble_un actual
  | 9, .blt_un actual => actual == target
  | _, _ => false

/-- One operand is a native int and the other an `int32`. -/
private def mixedNative (left right : ScalarKind) : Bool :=
  (left == .native && right == .word32) || (left == .word32 && right == .native)

/-- Operand kinds a two-operand opcode accepts: equal numeric kinds, or native with `int32`. -/
private def compatibleBinary (left right : ScalarKind) : Bool :=
  numeric left && numeric right && (left == right || mixedNative left right)

/-- Value arrays and opaque fields admit equality with null in either order. For `cgt.un`
    the null literal must be on top of the stack. -/
private def nullOnlyComparison (opcode : Nat) (left right : ScalarKind) : Bool :=
  match left, right with
  | .array _, .nullObject | .opaque, .nullObject => opcode ∈ [46, 51, 59, 64, 65025, 65027]
  | .nullObject, .array _ | .nullObject, .opaque => opcode ∈ [46, 51, 59, 64, 65025]
  | _, _ => false

/-- Object references and null support equality, and `cgt.un` against null tests presence;
    only managed references support unsigned ordering. -/
private def referenceComparison (opcode : Nat) (left right : ScalarKind) : Bool :=
  (left == right &&
    ((opcode ∈ [46, 51, 59, 64, 65025] && left ∈ [.reference, .nullObject]) ||
      (opcode ∈ [52, 53, 54, 55, 65, 66, 67, 68, 65027, 65029] && left == .reference))) ||
    (opcode ∈ [46, 51, 59, 64, 65025] && left ∈ [.object, .nullObject] &&
      right ∈ [.object, .nullObject]) ||
    (opcode == 65027 && left == .object && right == .nullObject) ||
    nullOnlyComparison opcode left right

/-- The operand of a zero or null test in an emitted conditional branch. -/
private def truthOperand (value : ScalarKind) : Bool :=
  numeric value || value ∈ [.reference, .nullObject, .object, .opaque] || (value matches .array _)

/-- The constant an `ldc` instruction must emit; an out-of-range operand has none. -/
private def literal (instruction : RawInstruction) : Option Instruction :=
  match instruction.opcode, instruction.operand with
  | 21, .none => some (.ldc_i4 (BitVec.ofInt 32 (-1)))
  | 31, .integer value =>
    if -128 <= value && value < 128 then some (.ldc_i4 (BitVec.ofInt 32 value)) else none
  | 32, .integer value =>
    if -(2^31) <= value && value < 2^31 then some (.ldc_i4 (BitVec.ofInt 32 value)) else none
  | 33, .integer value =>
    if -(2^63) <= value && value < 2^63 then some (.ldc_i8 (BitVec.ofInt 64 value)) else none
  | opcode, .none =>
    if 22 <= opcode && opcode <= 30 then some (.ldc_i4 (BitVec.ofNat 32 (opcode - 22))) else none
  | _, _ => none

/-- Pointer addition admits an int32 or native byte offset on either side of the reference. -/
private def referenceAddition : ScalarKind → ScalarKind → Bool
  | .reference, offset | offset, .reference => offset ∈ [.word32, .native]
  | _, _ => false

/-- A covered opcode after `previous`, the raw instruction before it, emits exactly the
    encoding its operand kinds imply. -/
def scalarOpMatches (previous : Option RawInstruction) (instruction : RawInstruction)
    (stack : List ScalarKind) (emitted : Instruction) (skipEncoding := false) : Bool :=
  if instruction.opcode == 141 || arrayCovered instruction.opcode || arrayEmission emitted then
    arrayMatches previous instruction stack emitted skipEncoding
  else if instruction.opcode == 20 then
    instruction.operand == .none && match emitted with | .ldnull => true | _ => false
  else if instruction.opcode ∈ [44, 45, 57, 58] then
    match instruction.operand, stack, emitted with
    | .target target, value :: _, .brfalse actual =>
      instruction.opcode ∈ [44, 57] && target == actual && truthOperand value
    | .target target, value :: _, .brtrue actual =>
      instruction.opcode ∈ [45, 58] && target == actual && truthOperand value
    | _, _, _ => false
  else if 21 <= instruction.opcode && instruction.opcode <= 33 then
    match literal instruction, emitted with
    | some (.ldc_i4 expected), .ldc_i4 actual => expected == actual
    | some (.ldc_i8 expected), .ldc_i8 actual => expected == actual
    | _, _ => false
  else if compareBranch instruction.opcode then match instruction.operand, stack with
    | .target target, right :: left :: _ =>
        (compatibleBinary left right || referenceComparison instruction.opcode left right) &&
        !(mixedNative left right && unsignedBranch instruction.opcode) &&
        branchEncodingMatches instruction.opcode target emitted
    | _, _ => false
  else if instruction.operand != .none then false
  else if instruction.opcode == 88 &&
      (stack[0]? == some .reference || stack[1]? == some .reference) then
    match stack, emitted with
    | right :: left :: _, .add => referenceAddition left right
    | _, _ => false
  else if instruction.opcode == 89 && (stack.drop 1).head? == some .reference then
    match stack.head?, emitted with
    | some kind, .sub => kind ∈ [.word32, .native, .reference]
    | _, _ => false
  else if scalarBinary instruction.opcode then match stack with
    | right :: left :: _ =>
        (compatibleBinary left right || referenceComparison instruction.opcode left right) &&
        scalarEncodingMatches instruction.opcode emitted
    | _ => false
  else if instruction.opcode ∈ [98, 99, 100] then match stack with
    | right :: left :: _ =>
      numeric left && right ∈ [.word32, .native] &&
        scalarEncodingMatches instruction.opcode emitted
    | _ => false
  else match stack with
    | value :: _ => numeric value && scalarEncodingMatches instruction.opcode emitted
    | _ => false

/-- Operations computing a scalar from operands or a literal; only a covered encoding may
    emit one. -/
private def scalarEmission : Instruction → Bool
  | .ldc_i4 _ | .ldc_i8 _ | .add | .sub | .mul | .and | .or | .xor | .shl
  | .shr | .shr_un | .neg | .not | .ceq | .clt | .clt_un | .cgt | .cgt_un | .conv_i1
  | .conv_i2 | .conv_i4 | .conv_i8 | .conv_u1 | .conv_u2 | .conv_u4 | .conv_u8 | .conv_u
  | .conv_i | .conv_ovf _ | .conv_ovf_un _
  | .div | .div_un | .rem | .rem_un | .add_ovf | .add_ovf_un | .sub_ovf | .sub_ovf_un
  | .mul_ovf | .mul_ovf_un
  | .beq _ | .bge _ | .bgt _ | .ble _ | .blt _ | .bne_un _ | .bge_un _ | .bgt_un _
  | .ble_un _ | .blt_un _ => true
  | _ => false

/-- An instance field instruction, or an emitted field instruction. -/
private def instanceFieldSite (instruction : RawInstruction) (emitted : Instruction) : Bool :=
  (instruction.opcode ∈ [123, 124, 125] && match instruction.operand with
    | .field _ _ _ _ false => true
    | _ => false) ||
  match emitted with
  | .ldfld _ | .ldflda _ | .stfld _ => true
  | _ => false

/-- Whether the raw operand names an instance field of a class or a generic class instance. -/
private def classOwned (instruction : RawInstruction) : Bool :=
  match instruction.operand with
  | .field owner _ _ _ false => owner matches .object .. || owner.objectApplication
  | _ => false

/-- The kinds a class instance field holding references stores: an opaque reference or null in
    a generic class instance other than a shared array pool or a list, also an object in
    `System.Object`, an object or null otherwise. -/
private def storedReferences (type : TypeExpr) : List ScalarKind :=
  if (arrayPoolElement type).isSome || (listElement type).isSome then [.object, .nullObject]
  else if type.objectApplication then [.opaque, .nullObject]
  else if opaqueFieldType type then [.opaque, .object, .nullObject]
  else [.object, .nullObject]

/-- `ldfld` and `stfld` of a class instance field emit the instruction the raw one
    decodes to after `previous`, naming the field its operand names, on an object or null
    receiver. An address requires a struct field or a selected atomic operand. A stored class
    or class array must be an object or null, a stored value array one
    of the field's element, and a stored integer of the field's stack kind (`word32` up to 4
    bytes, `word64` or `native` for 8), so `classFieldStore` never meets a word of the other
    width; the step resolves the slot and faults on a field type without one. -/
private def classFieldMatches (previous : Option RawInstruction) (instruction : RawInstruction)
    (stack : List ScalarKind) (emitted : Instruction) (skipEncoding atomic : Bool) : Bool :=
  (skipEncoding || valueEncodingMatches previous instruction emitted) && match emitted, stack with
  | .ldfld _, receiver :: _ => receiver ∈ [.object, .nullObject]
  | .ldflda field, receiver :: _ =>
    ((field.type matches .aggregate ..) || (atomic && atomicField field)) &&
      receiver ∈ [.object, .nullObject]
  | .stfld field, value :: receiver :: _ =>
    receiver ∈ [.object, .nullObject] &&
      (!referenceFieldType field.type || value ∈ storedReferences field.type) &&
      (valueArrayFieldElement field.type).all (fun declared => value == .array declared) &&
      ((objectFieldShape field.type).isNone || storageCompatible value (scalarType field.type))
  | _, _ => false

/-- `ldfld`, `ldflda` and `stfld` of a struct instance field emit the instruction the raw one
    decodes to after `previous`, naming the field its operand names. A load reads through a
    reference or from a struct value, an address and a store go through a reference, and a stored
    value has the field's stack kind; the step takes the offset and width from the layouts. -/
private def structFieldMatches (previous : Option RawInstruction) (instruction : RawInstruction)
    (stack : List ScalarKind) (emitted : Instruction) (skipEncoding : Bool) : Bool :=
  (skipEncoding || valueEncodingMatches previous instruction emitted) && match emitted, stack with
  | .ldfld _, receiver :: _ => receiver ∈ [.reference, .other]
  | .ldflda _, receiver :: _ => receiver == .reference
  | .stfld field, value :: receiver :: _ =>
    receiver == .reference && storageCompatible value (scalarType field.type)
  | _, _ => false

/-- Only `ldstr` loads a literal, and only its own text; inside a folded throw it emits nothing.
    A load of `String.Empty` loads the empty literal. -/
private def stringLiteralMatches (role : Option FoldRole) (instruction : RawInstruction)
    (emitted : Instruction) : Bool :=
  match instruction.opcode, instruction.operand, emitted with
  | 114, .text _, .nop => role ∈ [some .head, some .interior]
  | 114, .text text, .ldstr actual => role == none && text == actual
  | 126, _, .ldstr actual => role == none && actual == "" && emptyStringLoad instruction
  | _, _, _ => false

/-- The decoded `readonly.` rule at one site after `previous`: `readonly.` and `ldelema` emit
    their decoding, so an `ldelema` is read-only exactly when `readonly.` precedes it. -/
def readOnlyDecodedMatches (previous : Option RawInstruction) (instruction : RawInstruction)
    (emitted : Instruction) (skipEncoding := false) : Bool :=
  !(instruction.opcode == 143 || instruction.opcode == 65054) ||
    (skipEncoding || valueEncodingMatches previous instruction emitted)

/-- Covered opcodes emit exactly their encoding, and a class type test only from the raw
    `castclass` or `isinst` of the same class on an object. Elsewhere only a decided type test's
    word or the exact endianness field may emit a scalar operation. `previous` is
    the raw instruction before `instruction`, `none` at the first pc. A `no.` prefix has no
    scalar emission, and `readonly.` must agree with the decoded address. Only the field sites
    in `atomicAddresses` may set `atomic`. -/
def scalarEmissionMatches (role : Option FoldRole)
    (previous : Option RawInstruction) (instruction : RawInstruction)
    (stack : List ScalarKind) (emitted : Instruction) (skipEncoding := false)
    (atomic := false) : Bool :=
  if instruction.opcode == 0xFE19 || invalidPredecessor previous instruction then false
  else if role matches some (.interpolation _) then emitted matches .nop
  else if role matches some .freshString then emitted matches .newString
  else if role matches some .consumed then emitted matches .pop
  -- A site its fold owns decodes to the `nop` the fold fixes, which has no encoding.
  else if (role matches some .head | some .interior) && emitted matches .nop then true
  else if (emitted matches .ldobj _ | .stobj _ | .initobj _ | .cpobj _ | .sizeof _) ||
      objectOpcode instruction.opcode then
    skipEncoding || valueEncodingMatches previous instruction emitted
  else if !readOnlyDecodedMatches previous instruction emitted skipEncoding then false
  else if role matches some .typeHead | some .typeOperand | some (.typeBranch _) | some (.result _) then
    skipEncoding || valueEncodingMatches previous instruction emitted
  else if let some (opcode, type) := typeTestSource emitted then
    match instruction.operand, stack with
    | .type target, value :: _ =>
      instruction.opcode == opcode && type == target && value ∈ [.object, .opaque, .nullObject]
    | _, _ => false
  else if instruction.opcode == 77 && (stack.head?).any
      (fun kind => match kind with | .nativeMethodTable _ => true | _ => false) then
    match stack, emitted with
    | .nativeMethodTable _ :: _, .ldind .i => true
    | _, _ => false
  else if instruction.opcode == 88 && (match stack with
      | .nativeMethodTable _ :: _ | _ :: .nativeMethodTable _ :: _ => true | _ => false) then
    instruction.operand == .none && match stack, emitted with
    | offset :: .nativeMethodTable _ :: _, .add
    | .nativeMethodTable _ :: offset :: _, .add => offset ∈ [.word32, .native]
    | _, _ => false
  else if emitted matches .ldftn .. then instruction.opcode == 65030
  else if emitted matches .calli .. then instruction.opcode == 41
  else if arrayEmission emitted then arrayMatches previous instruction stack emitted skipEncoding
  else if instruction.opcode == 114 ||
      (match emitted with | .ldstr _ => true | _ => false) then
    stringLiteralMatches role instruction emitted
  else if instanceFieldSite instruction emitted then
    if classOwned instruction then
      classFieldMatches previous instruction stack emitted skipEncoding atomic
    else structFieldMatches previous instruction stack emitted skipEncoding
  else if scalarCovered instruction.opcode then
    scalarOpMatches previous instruction stack emitted skipEncoding
  else !scalarEmission emitted || match role, emitted with
    | _, .ldc_i4 bits => platformField instruction == some bits
    | _, _ => false

/-- The result kind of a conversion opcode: `conv.i`/`conv.u` forms give native ints,
    `conv.i8`/`conv.u8` forms give `int64`, the rest `int32`. -/
private def resultKind (opcode : Nat) : ScalarKind :=
  if opcode ∈ [211, 212, 213, 138, 139, 224] then .native
  else if opcode ∈ [106, 110, 133, 137, 185, 186] then .word64 else .word32

/-- The UTF-8 bytes of `text`. -/
private def signatureBytes (text : String) : List UInt8 := text.toByteArray.data.toList

/-- Splits at every occurrence of `separator`; the fuel bounds the walk by the text length. -/
private def splitTextBytes (separator : List UInt8) :
    Nat → List UInt8 → List UInt8 → List (List UInt8)
  | 0, current, tail => [current.reverse ++ tail]
  | _ + 1, current, [] => [current.reverse]
  | remaining + 1, current, text@(c :: tail) =>
    if separator.isPrefixOf text then
      current.reverse :: splitTextBytes separator remaining [] (text.drop separator.length)
    else splitTextBytes separator remaining (c :: current) tail

/-- `splitTextBytes` by the recursors of the fuel and of the text, for the kernel. -/
private noncomputable def evaluateSplit (separator : List UInt8) (fuel : Nat) :
    List UInt8 → List UInt8 → List (List UInt8) :=
  Nat.rec (fun current tail => [current.reverse ++ tail])
    (fun _ split current text => List.rec [current.reverse]
      (fun unit tail _ => Bool.rec (resume (split (unit :: current) tail))
        (current.reverse :: split [] ((unit :: tail).drop (measured separator)))
        (startsWithUnits separator (unit :: tail))) text) fuel

/-- The recursor form splits at the same places; compiled code runs `splitTextBytes`. -/
@[csimp] private theorem evaluateSplit_eq : evaluateSplit = splitTextBytes := by
  funext separator fuel
  induction fuel with
  | zero => rfl
  | succ remaining ih =>
    funext current text
    cases text with
    | nil => rfl
    | cons unit tail =>
      rw [splitTextBytes, ← ih, ← startsWithUnits_eq, ← measured_eq]
      change (Bool.rec _ _ (startsWithUnits separator (unit :: tail)) : List (List UInt8)) = _
      cases startsWithUnits separator (unit :: tail) <;> rfl

#print axioms evaluateSplit_eq

private def splitBytes (text separator : List UInt8) : List (List UInt8) :=
  evaluateSplit separator (measured text + 1) [] text

/-- Replaces every occurrence of `pattern`, scanning left to right without overlap. -/
private def replaceTextBytes (pattern replacement : List UInt8) : Nat → List UInt8 → List UInt8
  | 0, text => text
  | _ + 1, [] => []
  | remaining + 1, text@(c :: tail) =>
    if startsWithUnits pattern text then
      replacement +++ replaceTextBytes pattern replacement remaining (text.drop (measured pattern))
    else c :: replaceTextBytes pattern replacement remaining tail

private def replaceBytes (text pattern replacement : List UInt8) : List UInt8 :=
  replaceTextBytes pattern replacement (measured text + 1) text

private def joinBytes (separator : List UInt8) : List (List UInt8) → List UInt8
  | [] => []
  | [text] => text
  | text :: tail => text ++ separator ++ joinBytes separator tail

/-- A type as it is spelled inside a method signature string: no scope, `!!n` for a
    method type parameter, `&` and `*` suffixes, and `<...>` for generic arguments. -/
private def scalarTypeBytes : TypeExpr → Option (List UInt8)
  | .void => some (signatureBytes "System.Void")
  | .primitive type => some (signatureBytes type.display)
  | .atom _ name _ | .spelledModified _ name => some (signatureBytes name)
  | .object _ name | .constructor _ name | .objectConstructor _ name => signatureBytes <$> name.signatureName?
  | type@(.aggregate ..) => signatureBytes <$> spanElementName type
  -- Enum names cannot contain generic owner arguments.
  | .enum identity _ => signatureBytes <$> enumSignatureName? identity
  | .parameter index => some (signatureBytes ("!!" ++ toString index))
  | .functionPointer .. | .signatureParameter .. | .modified .. | .ownerParameter _ => none
  -- `&` and `*`.
  | .byref element => (· ++ [38]) <$> scalarTypeBytes element
  | .pointer element => (· ++ [42]) <$> scalarTypeBytes element
  | .array element => (· ++ [91, 93]) <$> scalarTypeBytes element
  -- `Name<A>`, or `Name<A,B>` when the constructor already ends in `>`.
  | .apply constructor argument => do
    let name ← scalarTypeBytes constructor
    let element ← scalarTypeBytes argument
    return if name.reverse.head? == some 62 then
        name.take (name.length - 1) ++ [44] ++ element ++ [62]
      else name ++ [60] ++ element ++ [62]

/-- Splits a parameter list at top-level commas (44), tracking `<` (60) and `>` (62) depth;
    rejects empty entries and unbalanced brackets. -/
private def parameterTokens (depth : Nat) (current : List UInt8) :
    List UInt8 → Option (List (List UInt8))
  | [] => if depth != 0 then none else if current.isEmpty then some [] else some [current.reverse]
  | 44 :: [] => none
  | 44 :: tail =>
    if depth == 0 then
      if current.isEmpty then none else (current.reverse :: ·) <$> parameterTokens 0 [] tail
    else parameterTokens depth (44 :: current) tail
  | 60 :: tail => parameterTokens (depth + 1) (60 :: current) tail
  | 62 :: tail => if depth == 0 then none else parameterTokens (depth - 1) (62 :: current) tail
  | c :: tail => parameterTokens depth (c :: current) tail

/-- A signature token spells `type`, or is a type-parameter reference `!n` (33) standing for
    a non-scalar type, possibly under `&` (38) or `*` (42). -/
private def parameterTypeMatches (token : List UInt8) (type : TypeExpr) : Bool :=
  if scalarTypeBytes type == some token then true
  else match type with
    | .byref element => startsWithUnits [33] token && !startsWithUnits [33, 33] token &&
        token.reverse.head? == some 38 && scalarType element == .other
    | .pointer element => startsWithUnits [33] token && !startsWithUnits [33, 33] token &&
        token.reverse.head? == some 42 && scalarType element == .other
    | _ => startsWithUnits [33] token && !startsWithUnits [33, 33] token &&
        scalarType type == .other

/-- Substitutes the site's method type arguments for `!!n` and, when the declaring type is
    generic, its type arguments for `!n`. -/
private def normalizeExternalIdentity (site : CallSite) (identity : List UInt8) :
    Option (List UInt8) := do
  let normalized ← site.typeArguments.zipIdx.reverse.foldlM (fun text (type, index) => do
    let name ← scalarTypeBytes type
    return replaceBytes text (signatureBytes ("!!" ++ toString index)) name) identity
  let owner ← scalarTypeBytes site.declaringType
  -- Split the owner at `<` to recover its generic arguments.
  match splitBytes owner [60] with
  | [] | [_] => return normalized
  | _ :: tail =>
    let suffix := joinBytes [60] tail
    if suffix.reverse.head? != some 62 then none else
      let arguments ← parameterTokens 0 [] (suffix.take (measured suffix - 1))
      return arguments.zipIdx.reverse.foldl (fun text (name, index) =>
        replaceBytes text (signatureBytes ("!" ++ toString index)) name) normalized

/-- Parentheses, `(` (40) and `)` (41), are balanced from `depth`. -/
private def balancedParentheses : Nat → List UInt8 → Bool
  | depth, [] => depth == 0
  | depth, 40 :: tail => balancedParentheses (depth + 1) tail
  | 0, 41 :: _ => false
  | depth + 1, 41 :: tail => balancedParentheses depth tail
  | depth, _ :: tail => balancedParentheses depth tail

/-- `balancedParentheses` by the recursor of the text, for the kernel. -/
private noncomputable def evaluateBalance (depth : Nat) (text : List UInt8) : Bool :=
  List.rec (fun depth => Nat.beq depth 0)
    (fun unit _ rest depth => Bool.rec
      (Bool.rec (resume (rest depth)) (Nat.rec false (fun outer _ => resume (rest outer)) depth)
        (Nat.beq unit.toBitVec.toFin.val 41))
      (resume (rest (Nat.succ depth))) (Nat.beq unit.toBitVec.toFin.val 40)) text depth

/-- The recursor form accepts the same texts; compiled code runs `balancedParentheses`. -/
@[csimp] private theorem evaluateBalance_eq : evaluateBalance = balancedParentheses := by
  funext depth text
  induction text generalizing depth with
  | nil => cases depth <;> rfl
  | cons unit tail ih =>
    change (Bool.rec (Bool.rec (evaluateBalance depth tail)
      (Nat.rec false (fun outer _ => evaluateBalance outer tail) depth)
        (Nat.beq unit.toBitVec.toFin.val 41))
      (evaluateBalance (Nat.succ depth) tail)
      (Nat.beq unit.toBitVec.toFin.val 40) : Bool) = _
    cases opening : Nat.beq unit.toBitVec.toFin.val 40 with
    | true =>
      cases (UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true opening) : unit = 40)
      cases depth <;> exact ih _
    | false =>
      have notOpening : unit ≠ 40 := fun equal => by subst equal; cases opening
      cases closing : Nat.beq unit.toBitVec.toFin.val 41 with
      | true =>
        cases (UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true closing) : unit = 41)
        cases depth with
        | zero => rfl
        | succ outer => exact ih outer
      | false =>
        have notClosing : unit ≠ 41 := fun equal => by subst equal; cases closing
        change evaluateBalance depth tail = _
        rw [ih]
        cases depth <;> simp [balancedParentheses, notOpening, notClosing]

#print axioms evaluateBalance_eq

/-- The parameter list in an external identity's signature names exactly the site's
    parameter types. -/
private def externalParametersMatch (site : CallSite) (identity : String) : Bool :=
  ((do
    let original := identity.toByteArray.data.toList
    if !evaluateBalance 0 original then none else
    let _ :: rest := splitBytes original [40] | none
    let rawTail ← rest.getLast?
    let tail ← normalizeExternalIdentity site rawTail
    if !evaluateBalance 1 tail || tail.reverse.head? != some 41 then none else
      let tokens ← parameterTokens 0 [] (tail.take (measured tail - 1))
      return tokens.length == site.parameterTypes.length &&
        (tokens.zip site.parameterTypes).all fun (token, type) =>
          parameterTypeMatches token type) : Option Bool).getD false

/-- The site's parameter types agree with its count and, for an external target, with the
    signature in its identity. -/
private def callParametersMatch (site : CallSite) : Bool :=
  site.parameterCount == site.parameterTypes.length && match site.target with
    | .managed _ => true
    | .external identity => externalParametersMatch site identity

/-- The result kind of an external call, trusted only when the return type at the start
    of the identity's signature (after `::`, before a space) spells the site's return type. -/
private def externalResult (site : CallSite) (identity : String) : ScalarKind :=
  if scalarType site.returnType == .other then .other else
  match normalizeExternalIdentity site identity.toByteArray.data.toList with
  | none => .other
  | some normalized =>
    let signature := (splitBytes normalized [58, 58])[1]?.getD []
    match site.returnType with
    | .primitive type =>
      if startsWithUnits (signatureBytes type.display +++ [32]) signature then
        scalarType site.returnType
      else .other
    | .atom _ name _ =>
      if startsWithUnits (signatureBytes name +++ [32]) signature then scalarType site.returnType
      else .other
    | .byref _ =>
      if ((splitBytes signature [32])[0]?.getD []).reverse.head? == some 38 then
        match scalarType site.returnType with
        | kind@(.byteMemory ..) => kind
        | _ => .reference
      else .other
    | .enum identity _ =>
      let name := (enumSignatureName? identity).map signatureBytes |>.getD []
      if !name.isEmpty && startsWithUnits (name +++ [32]) signature then scalarType site.returnType
      else .other
    | .apply .. | .array _ =>
      match scalarTypeBytes site.returnType with
      | some name => if startsWithUnits (name +++ [32]) signature then scalarType site.returnType
          else .other
      | none => .other
    | _ => .other

/-- The kind a call pushes. `String.Create` pushes the string it creates. -/
private def callResult (site : CallSite) : ScalarKind :=
  if pointerDisplacementSite site || spanReferenceResult site then .reference
  else if (stringCreateCallback? site.method).isSome then .object
  else match site.target with
    | .managed _ => scalarType site.returnType
    | .external identity => externalResult site identity

/-- What a scalar site reads about the body's local slots: the declared type of each slot, and
    whether a `calli` consumes the slot as a native method pointer. -/
structure ScalarLocals where
  typeAt : Nat → Option TypeExpr
  pointer : Nat → Bool

/-- The local slots as the raw metadata lists state them, scanned at each site. -/
def ScalarLocals.ofLists (raw : RawMethod) (context : NativeDispatchContext) : ScalarLocals :=
  ⟨(raw.locals[·]?), context.pointerLocals.contains⟩

/-- The local slots read from a `FlowIndex` of the declared types and a `Std.TreeSet` of the
    pointer locals, each built once per body. -/
def ScalarLocals.indexed (raw : RawMethod) (context : NativeDispatchContext) : ScalarLocals :=
  ⟨(FlowIndex.ofList raw.locals).get?, (Std.TreeSet.ofList context.pointerLocals compare).contains⟩

/-- Indexes built once per body answer every local slot query exactly as the metadata lists do. -/
theorem ScalarLocals.indexed_eq (raw : RawMethod) (context : NativeDispatchContext) :
    ScalarLocals.indexed raw context = ScalarLocals.ofLists raw context := by
  have typeAt : (FlowIndex.ofList raw.locals).get? = (raw.locals[·]?) :=
    funext (FlowIndex.get?_ofList raw.locals)
  have pointer : (Std.TreeSet.ofList context.pointerLocals compare).contains =
      context.pointerLocals.contains := by
    funext index
    rw [Std.TreeSet.contains_ofList]
  rw [ScalarLocals.indexed, ScalarLocals.ofLists, typeAt, pointer]

#print axioms ScalarLocals.indexed_eq

/-- Contextual callable kinds retain the independently derived native home identity; `pointer`
    holds the locals a `calli` consumes. -/
private def dispatchScalar (context : NativeDispatchContext) (type : TypeExpr)
    (index : Option Nat := none) (pointer : Nat → Bool := context.pointerLocals.contains) :
    ScalarKind :=
  match nativeDispatchStorage context type index pointer with
  | some (.methodTable signature) => .nativeMethodTable signature
  | some (.methodPointer signature) => .methodPointer signature
  | _ => scalarType type

/-- The kind of argument `index`, counting `this` as argument 0. -/
private def argumentKind (raw : RawMethod)
    (context : NativeDispatchContext) (index : Nat) : Option ScalarKind :=
  if raw.hasThis && index == 0 then some (if raw.objectReceiver then .object else .reference)
  else dispatchScalar context <$> raw.parameters[index - (if raw.hasThis then 1 else 0)]?

/-- Only a direct static getter may return a generic singleton as a typed object.
    The static decoder checks the matching slot and the exact field operand. -/
private def singletonGetter (raw : RawMethod) : Bool :=
  if !raw.returnType.objectApplication then false else
  match raw.code, raw.staticFields with
  | [load, ret], [(0, site)] =>
    !raw.hasThis && !raw.explicitThis && raw.parameters.isEmpty && raw.locals.isEmpty &&
      raw.handlers.isEmpty && raw.ownerArgumentCount == 0 && load.opcode == 126 &&
      ret.opcode == 42 && site.rvaSize.isNone && site.descriptor.opaqueValue &&
      managedOwner site.descriptor.field.owner == some (raw.owner, []) &&
      site.descriptor.field.type == raw.returnType
  | _, _ => false

/-- The kind an opcode with a fixed one-value push leaves on the stack, reading local slots
    through `locals`. -/
private def pushedKind (raw : RawMethod)
    (context : NativeDispatchContext) (locals : ScalarLocals)
    (instruction : RawInstruction) : Option ScalarKind := do
  match argumentOperation instruction with
  | some (.load index) => argumentKind raw context index
  | _ =>
    -- `ldloc`.
    if instruction.opcode ∈ [6, 7, 8, 9, 17, 65036] then
      let index ← localIndex instruction
      return dispatchScalar context (← locals.typeAt index) (some index) locals.pointer
    -- `ldarga`, `ldloca`, `ldflda` and `ldsflda`.
    else if instruction.opcode ∈ [18, 65037] then
      let index ← localIndex instruction
      let type ← locals.typeAt index
      -- A class instance's slot is never addressed, so no byref stands in for a receiver.
      if type matches .object .. then none else
      if (nativeDispatchStorage context type (some index) locals.pointer).isSome then none else
        return scalarType (.byref type)
    else if instruction.opcode ∈ [15, 65034] then
      match argumentOperation instruction with
      | some (.address index) =>
        -- An object receiver has no home, so its address is never taken.
        if raw.hasThis && index == 0 then
          if raw.objectReceiver then none else return .reference
        let type ← raw.parameters[index - (if raw.hasThis then 1 else 0)]?
        if type matches .object .. then none else
        if (nativeDispatchStorage context type).isSome then none else
          return scalarType (.byref type)
      | _ => none
    -- `ldflda` of an enum span field pushes the kind its span members take as receiver.
    else if instruction.opcode == 124 then
      let .field _ _ type _ _ := instruction.operand | none
      return scalarType (.byref type)
    else if instruction.opcode == 127 then some .reference
    -- `ldfld` and `ldsfld`.
    else if instruction.opcode == 123 || instruction.opcode == 126 then
      let .field owner _ type _ static := instruction.operand | none
      if instruction.opcode == 126 && type.objectApplication then
        if static && type == raw.returnType && singletonGetter raw then return .object else none
      if instruction.opcode == 123 && !static && owner matches .object .. &&
          opaqueFieldType type && (arrayPoolElement type).isNone &&
          (listElement type).isNone then
        return .opaque
      return scalarType type
    -- `ldind.i`, `ldind.i8`, then `ldind.i1` through `ldind.u4` and `sizeof`.
    else if instruction.opcode == 77 then some .native
    else if instruction.opcode == 76 then some .word64
    else if instruction.opcode ∈ [70, 71, 72, 73, 74, 75, 65052] then some .word32
    else some .other

/-- The stack kinds after `instruction`, with local slots read through `locals`, or `none` if
    its operands have the wrong kinds. `previous` is the raw instruction before it, whose
    `constrained.` prefix passes a call's receiver by address. Standalone sites have no
    native dispatch evidence unless supplied with a context. -/
def scalarTransfer (raw : RawMethod) (instruction : RawInstruction)
    (stack : List ScalarKind) (role : Option FoldRole := none)
    (context : NativeDispatchContext := {})
    (locals : ScalarLocals := .ofLists raw context)
    (previous : Option RawInstruction := none) : Option (List ScalarKind) := do
  let opcode := instruction.opcode
  -- The handler follows its emitted stack effects. A following newobj still checks its input.
  if opcode != 115 && (role matches some (.interpolation _)) then
    -- AppendFormatted<T> reads its value here. The next handler address drops it.
    if let .call site := instruction.operand then
      if let [type] := site.method.methodArguments then
        guard (stack.head? == some (scalarType type))
    return stack
  if role matches some .freshString then return .object :: stack
  if role matches some .consumed then
    let _ :: tail := stack | none
    return tail
  if role matches some (.typeBranch _) then
    let _ :: _ :: tail := stack | none
    return tail
  if role matches some (.result _) then
    let _ :: _ :: tail := stack | none
    return .word32 :: tail
  -- `leave` empties the stack.
  if leaveOpcode opcode then return []
  if opcode == 0x71 || opcode == 0x81 then
    let .type type := instruction.operand | none
    let home := scalarType (.byref type)
    let value := scalarType type
    if opcode == 0x71 then
      let address :: rest := stack | none
      if address == home then return value :: rest else none
    else
      let stored :: address :: rest := stack | none
      if address == home && storageCompatible stored value then return rest else none
  -- A folded parameter name must come from an actual string parameter, never the receiver.
  if role matches some (.parameterName _) then
    let some (.load index) := argumentOperation instruction | none
    let receiver := raw.hasThis.toNat
    guard (index >= receiver && raw.parameters[index - receiver]? == some messageParameter)
    return .other :: stack
  -- A literal outside a folded throw is an object.
  if opcode == 114 && role == none then
    let .text _ := instruction.operand | none
    return .object :: stack
  -- The two loads in a checked delegate fold are erased before execution.
  -- They retain their raw stack kinds and never read a bound singleton slot.
  if opcode == 126 && (role matches some .head | some .interior) then
    let .field _ _ type _ true := instruction.operand | none
    return scalarType type :: stack
  -- Only a cached delegate's fold takes an instance target's address.
  -- Its signature omits the receiver, and no indirect call enters such a target.
  if opcode == 65030 then
    let .call site := instruction.operand | none
    let signature : ManagedSignature :=
      ⟨callableType site.returnType, site.parameterTypes.map callableType⟩
    if site.hasThis then
      if role == some .argument then return .methodPointer signature :: stack else none
    else if managedSignature signature.typeExpr != some signature then none else
      return .methodPointer signature :: stack
  -- A cached delegate's test pops the delegate it loaded; only that fold has an interior branch.
  if (opcode == 45 || opcode == 58) && role == some .interior then
    let .other :: tail := stack | none
    return tail
  -- A cached delegate's construction takes its receiver and the address the fold keeps.
  if opcode == 115 && role == some .interior then
    if let .call site := instruction.operand then
      if site.method == delegateConstructor site.declaringType then
        let .methodPointer _ :: _ :: tail := stack | none
        return scalarType site.declaringType :: tail
  if opcode == 41 then
    let .indirectCall result parameters false false 0 := instruction.operand | none
    let signature : ManagedSignature := ⟨callableType result, parameters.map callableType⟩
    let .methodPointer actual :: values := stack | none
    if actual != signature || managedSignature signature.typeExpr != some signature then none else
    let expected := parameters.reverse.map scalarType
    if expected.length > values.length ||
        !(values.take expected.length == expected) then none else
      return (if result == .void then [] else [scalarType result]) ++ values.drop expected.length
  if opcode == 77 then
    if let .nativeMethodTable signature :: rest := stack then return .methodPointer signature :: rest
  if opcode == 88 then
    match stack with
    | offset :: .nativeMethodTable signature :: rest
    | .nativeMethodTable signature :: offset :: rest =>
      if offset ∈ [.word32, .native] then return .nativeMethodTable signature :: rest else none
    | _ => pure ()
  if opcode == 142 then
    if let .methodTable _ :: rest := stack then return .native :: rest
  if opcode == 151 || opcode == 163 then
    if let index :: .methodTable signature :: rest := stack then
      if index ∉ [.word32, .native] || (opcode == 163 &&
          (match instruction.operand with
           | .type type => managedSignature type != some signature | _ => true)) then none else
        return .methodPointer signature :: rest
  if opcode == 141 then
    let .type token := instruction.operand | none
    let length :: tail := stack | none
    if length ∉ [.word32, .native] then none else
    -- An array of class references is itself an object reference.
    if token matches .object .. then return .object :: tail else
    let element ← arrayElementType token
    return .array element :: tail
  if arrayCovered opcode then return (← arrayStep instruction stack)
  -- `castclass` and `isinst` of a class leave an object reference.
  if opcode == 116 || opcode == 117 then
    match instruction.operand, stack with
    | .type (.object ..), value :: tail =>
      if value ∈ [.object, .opaque, .nullObject] then return .object :: tail
    | _, _ => pure ()
  if opcode == 20 then
    if instruction.operand == .none then return .nullObject :: stack else none
  if opcode ∈ [44, 45, 57, 58] then
    let value :: tail := stack | none
    if truthOperand value then return tail
    else none
  if compareBranch opcode then
    let right :: left :: tail := stack | none
    if compatibleBinary left right || referenceComparison opcode left right then return tail else none
  if opcode == 65039 then
    match stack with
    | [kind] => if kind ∈ [.word32, .native] then return [.reference] else none
    | _ => none
  -- Constants.
  if 21 <= opcode && opcode <= 33 then
    let _ ← literal instruction
    return (if opcode == 33 then .word64 else .word32) :: stack
  -- Arithmetic, shifts, `neg`, `not` and conversions.
  if scalarBinary opcode then
    let right :: left :: tail := stack | none
    if (opcode == 88 && referenceAddition left right) ||
        (opcode == 89 && left == .reference && right ∈ [.word32, .native]) then
      return .reference :: tail
    if opcode == 89 && left == .reference && right == .reference then
      return .native :: tail
    if !(compatibleBinary left right || referenceComparison opcode left right) then none else
      return (if comparison opcode then .word32
        else if mixedNative left right then .native else left) :: tail
  if opcode ∈ [98, 99, 100] then
    let right :: left :: tail := stack | none
    if !numeric left || right ∉ [.word32, .native] then none else return left :: tail
  if opcode == 101 || opcode == 102 || conversion opcode then
    let value :: tail := stack | none
    -- The span pointer fold keeps the local's reference, never a numeric address.
    if opcode == 224 && role == some .interior then
      if value == .reference then return stack else none
    if !numeric value then none else
      return (if conversion opcode then resultKind opcode else value) :: tail
  -- Stores to locals and arguments must fit the slot.
  if opcode ∈ [10, 11, 12, 13, 19, 65038] then
    let index ← localIndex instruction
    let type ← locals.typeAt index
    let value :: tail := stack | none
    if storageCompatible value (dispatchScalar context type (some index) locals.pointer) then
      return tail
    else none
  if let some (.store index) := argumentOperation instruction then
    let expected ← argumentKind raw context index
    let value :: tail := stack | none
    if storageCompatible value expected then return tail else none
  -- `dup`.
  if opcode == 37 then
    let value :: tail := stack | none
    return value :: value :: tail
  -- `call` and `newobj`: the operands must have the signature's kinds.
  if opcode == 40 || opcode == 111 || opcode == 115 then
    let .call site := instruction.operand | none
    -- Block helpers consume allocation-relative references in their void-pointer slots.
    let pointerModel := if opcode == 40 && site.parameterTypes.head? == some (.pointer .void)
      then runtimeModel {} .call site.method else none
    let expected := if pointerModel matches some (.memory (.copyBlock _)) then
        [.word32, .reference, .reference] else
      if pointerModel matches some (.memory (.initBlock _)) then
        [.word32, .word32, .reference] else
      if opcode == 40 && site.parameterTypes.head? == some (.pointer .void) &&
          unsafeTransferEntries.any (fun entry => entry.name == site.method.name &&
            entry.bindsSite site) then
        site.parameterTypes.tail.reverse.map scalarType ++ [.reference]
      else
      -- AsRef takes a formed reference even at its void-pointer overload.
      if opcode == 40 && site.method.name == name!"AsRef" &&
          site.declaringType == unsafeOwner &&
          site.parameterTypes == [.pointer .void] then [.reference] else
      if opcode == 40 && site.method.name == nullGuardEntry.name &&
          site.method.owner == nullGuardEntry.owner && nullGuardEntry.bindsSite site
        then [.object, .object] else
      if opcode == 40 && pointerDisplacementSite site then [.word32, .reference] else
      if (opcode == 115 || opcode == 40) && spanPointerConstructor site
      then [.word32, .reference] ++
        (if opcode == 40 then [scalarType (.byref site.declaringType)] else []) else
      site.parameterTypes.reverse.map scalarType ++
        (if opcode != 115 && site.hasThis then
          [receiverKind site.declaringType (previous.any (·.opcode == 0xFE16))] else [])
    -- Folded string operands carry the placeholder kind up to the exact constructor call.
    let folded := opcode == 115 && role == some .interior
    let inputs := if folded then
        stack.map (fun kind => if kind == .nullObject then .other else kind)
      else stack
    let expected := if folded then
        expected.map (fun kind => if kind == .object then .other else kind)
      else expected
    let pops := expected.length
    if !callParametersMatch site || pops > stack.length || !((inputs.take pops).zip expected).all (fun (value, home) =>
        value == home || (value == .nullObject &&
          (match home with | .array _ | .methodTable _ | .object => true | _ => false))) ||
        site.returnsValue != (site.returnType != .void) then none else
      let result := callResult site
      -- A mismatched external signature must never erase a memory tag to the span kind.
      if site.returnsValue && (scalarType site.returnType matches .byteMemory ..) &&
          result != scalarType site.returnType then none else
      return (if opcode == 115 then [scalarType site.declaringType]
        else if site.returnsValue then [result] else []) ++ stack.drop pops
  -- `ret` leaves exactly the return value, of a compatible kind.
  if opcode == 42 then
    if raw.returnType == .void then
      if stack.isEmpty then return [] else none
    else match stack with
      | [value] =>
        let expected :=
          if singletonGetter raw then ScalarKind.object else scalarType raw.returnType
        if storageCompatible value expected then return [] else none
      | _ => none
  -- Everything else by its fixed stack effect.
  let (pops, pushes) ← rawStackEffect opcode
  if pops > stack.length then none else
    if pushes == 0 then return stack.drop pops
    else if pushes == 1 then
      return (← pushedKind raw context locals instruction) :: stack.drop pops
    else none

/-- A `stloc` of a 64-bit or native value into a 32-bit local, emitted as a store to that
    same local, whose type `locals` gives. The checked interpreter rejects that store, so the
    site needs no successor. -/
def scalarStoreFault (raw : RawMethod) (instruction : RawInstruction)
    (stack : List ScalarKind) (emitted : Instruction)
    (locals : ScalarLocals := .ofLists raw {}) : Bool :=
  ((do
    if instruction.opcode ∉ [10, 11, 12, 13, 19, 65038] then none else
    let index ← localIndex instruction
    let type ← locals.typeAt index
    let value :: _ := stack | none
    return scalarType type == .word32 && value ∈ [.word64, .native] &&
      match emitted with
      | .stloc actual => actual == index
      | _ => false) : Option Bool).getD false

/-- A `readonly.` site requires the raw instruction after it, `next`, to be `ldelema` (143), so a
    `readonly.` that ends the body is refused. This is the rule that only `ldelema` follows
    `readonly.`: a reachable `readonly.` falls through to the instruction after it, which
    `PrefixEntryFree` keeps every branch out of. Within the scalar check, `invalidPredecessor`
    at the follower and the successor rule refuse the same sites. -/
def readOnlyPrefixMatches (next : Option RawInstruction) (instruction : RawInstruction) : Bool :=
  instruction.opcode != 65054 || next.any (prefixTakes instruction)

/-- Unbound non-hole sites outside a fold, or at a type fold role, which the decoder emits as the
    raw value decoding, can reuse the raw value decoder's comparison. -/
private def decodedValueSite (raw : RawInstruction) (role : Option FoldRole)
    (emitted : Instruction) : Bool :=
  !boundSite raw && (match role with
    | none | some .typeHead | some .typeOperand | some (.result _) | some (.typeBranch _) => true
    | _ => false) && !(emitted matches .unadmitted _)

/-- The stack kinds a handler starts with: the caught object for a catch, nothing for a
    finally. -/
def _root_.CIL.ExceptionClause.entryKinds (clause : ExceptionClause) : List ScalarKind :=
  match clause.kind with
  | .catch _ => [.object]
  | .finally => []

/-- A reachable `stack` at `pc` fits the exception clauses of `raw`: a handler starting there is
    entered with its entry kinds and a protected range starting there with an empty stack. -/
def scalarClauseFits (raw : RawMethod) (pc : Nat) (stack : List ScalarKind) : Bool :=
  raw.handlers.all fun clause =>
    (clause.handlerStart != pc || stack == clause.entryKinds) &&
      (clause.tryStart != pc || stack.isEmpty)

/-- One pc of the certificate: an unreachable pc must emit a hole; a reachable one must
    agree with the feature stack depth, fit the exception clauses (`scalarClauseFits`), satisfy
    the indirect access rule and the `readonly.` rule (`readOnlyPrefixMatches`) over the raw
    instructions `rawAt` gives, emit the right encoding after the raw instruction before it,
    and give every successor, which must be reachable,
    exactly the resulting stack kinds, with local slots read through `locals`. A
    `decodedValueSite` skips the raw value comparison, which the decoded code equation implies. -/
private def checkScalarSite (raw : RawMethod)
    (atomic : Option (Std.TreeSet Nat))
    (context : NativeDispatchContext) (locals : ScalarLocals) (rawAt : Nat → Option RawInstruction)
    (successor : List ScalarKind → Nat → Bool) :
    (RawInstruction × Option FoldRole) × Nat → Option FeatureState → Option (List ScalarKind) →
      Instruction → Bool
  | _, none, none, .unadmitted _ => true
  | ((instruction, role), pc), some feature, some stack, emitted =>
    let skipEncoding := decodedValueSite instruction role emitted
    stack.length == feature.stack.length && stack.length <= raw.maxStack &&
      atomic.isSome && scalarClauseFits raw pc stack &&
      indirectSiteWindow rawAt pc instruction emitted skipEncoding &&
      readOnlyPrefixMatches (rawAt (pc + 1)) instruction &&
      scalarEmissionMatches role (rawBefore rawAt pc) instruction stack emitted
        skipEncoding (atomic.any (·.contains pc)) &&
      (scalarStoreFault raw instruction stack emitted locals ||
      match scalarTransfer raw instruction stack role context locals (rawBefore rawAt pc),
          featureSuccessors role pc instruction feature.stack with
      | some after, some successors =>
        successors.all (successor after)
      | _, _ => false)
  | _, _, _, _ => false

/-- The scalar certificate covers exactly the feature-reachable pcs, starts with an empty
    stack, and passes every site check. Translation supplies the checked field addresses. -/
def ScalarFlowValid (raw : RawMethod) (features : FeatureCertificate)
    (certificate : ScalarCertificate) (code : List Instruction)
    (atomic : Option (Std.TreeSet Nat) := some ∅) : Prop :=
  let context := nativeDispatchContext raw (features.map Option.isSome)
  let locals := ScalarLocals.indexed raw context
  let rawAt := (FlowIndex.ofList raw.code).get?
  raw.code.length = features.length ∧ raw.code.length = certificate.length ∧
    raw.code.length = code.length ∧
  certificate[0]? = some (some []) ∧
  all3Flow (fun lookup instruction (feature, stack) emitted =>
      checkScalarSite raw atomic context locals rawAt
        (fun after target => match lookup target with
          | some (some _, incoming) => incoming == some after
          | _ => false) instruction feature stack emitted)
    (.ofList (features.zip certificate)) 0
    (raw.code.zip (foldRoles raw.code)).zipIdx (features.zip certificate) code = true

instance (raw : RawMethod) (features : FeatureCertificate)
    (certificate : ScalarCertificate)
    (code : List Instruction) (atomic : Option (Std.TreeSet Nat)) :
    Decidable (ScalarFlowValid raw features certificate code atomic) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Pairing feature and scalar states preserves both the reachability and exact stack
    check, including targets missing from either certificate. -/
theorem scalarSuccessor_zip (features : FeatureCertificate)
    (certificate : ScalarCertificate)
    (target : Nat) (after : List ScalarKind) :
    (match (features.zip certificate)[target]? with
      | some (some _, incoming) => incoming == some after
      | _ => false) =
    (match features[target]? with
      | some (some _) => certificate[target]? == some (some after)
      | _ => false) := by
  simp only [List.zip, List.getElem?_zipWith]
  cases features[target]? with
  | none => rfl
  | some feature =>
    cases certificate[target]? with
    | none => cases feature <;> rfl
    | some stack => cases feature <;> cases stack <;> rfl

#print axioms scalarSuccessor_zip

/-- Streaming scalar validation preserves all list-indexed site checks and lengths, with local
    slots read from the metadata lists at each site. -/
theorem ScalarFlowValid_iff_list (raw : RawMethod)
    (features : FeatureCertificate)
    (certificate : ScalarCertificate) (code : List Instruction)
    (atomic : Option (Std.TreeSet Nat) := some ∅) :
    ScalarFlowValid raw features certificate code atomic ↔
      raw.code.length = features.length ∧ raw.code.length = certificate.length ∧
      raw.code.length = code.length ∧ certificate[0]? = some (some []) ∧
      all3 (fun (instruction, feature) stack emitted =>
          checkScalarSite raw atomic
            (nativeDispatchContext raw (features.map Option.isSome))
            (ScalarLocals.ofLists raw (nativeDispatchContext raw (features.map Option.isSome)))
            (fun target => raw.code[target]?)
            (fun after target => match features[target]? with
            | some (some _) => certificate[target]? == some (some after)
            | _ => false)
            instruction feature stack emitted)
        ((raw.code.zip (foldRoles raw.code)).zipIdx.zip features) certificate code =
        true := by
  dsimp only [ScalarFlowValid]
  have rawAt : (FlowIndex.ofList raw.code).get? = (fun target => raw.code[target]?) :=
    funext (FlowIndex.get?_ofList raw.code)
  rw [ScalarLocals.indexed_eq, rawAt,
    all3Flow_eq _ _ _ _ _ _ List.drop_zero.symm]
  simp only [scalarSuccessor_zip]
  by_cases featureLength : raw.code.length = features.length
  · by_cases scalarLength : raw.code.length = certificate.length
    · rw [all3_zip_states _ _ _ _ _ (featureLength.symm.trans scalarLength)]
      simp only [List.length_zipIdx, List.length_zip]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_eq featureLength)
    · simp [scalarLength]
  · simp [featureLength]

#print axioms ScalarFlowValid_iff_list

/-- Where a `decodedValueSite` holds only at the raw value decoding, skipping the raw value
    comparison there leaves it unchanged. -/
private theorem decodedValue_redundant {previous : Option RawInstruction}
    {instruction : RawInstruction} {role : Option FoldRole} {emitted : Instruction}
    (same : decodedValueSite instruction role emitted = true →
      Instruction.ofRaw? previous instruction = some emitted) :
    (decodedValueSite instruction role emitted ||
        valueEncodingMatches previous instruction emitted) =
      valueEncodingMatches previous instruction emitted := by
  cases site : decodedValueSite instruction role emitted
  · rfl
  · rw [Bool.true_or, valueEncodingMatches_iff.mpr (same site)]

#print axioms decodedValue_redundant

/-- At a `decodedValueSite` whose emitted instruction is its value decoding, the skipped raw
    value comparison would succeed, so the scalar check equals the one that compares it. -/
private theorem decodedEmission_eq (role : Option FoldRole) (previous : Option RawInstruction)
    (instruction : RawInstruction) (stack : List ScalarKind) (emitted : Instruction)
    (atomic : Bool)
    (same : decodedValueSite instruction role emitted = true →
      Instruction.ofRaw? previous instruction = some emitted) :
    scalarEmissionMatches role previous instruction stack emitted
        (decodedValueSite instruction role emitted) atomic =
      scalarEmissionMatches role previous instruction stack emitted (atomic := atomic) := by
  have redundant := decodedValue_redundant same
  delta scalarEmissionMatches scalarOpMatches arrayMatches classFieldMatches structFieldMatches
    readOnlyDecodedMatches
  simp only [redundant, Bool.false_or]

#print axioms decodedEmission_eq

/-- An emitted instruction that is the total value decoding and no hole is the partial one. -/
private theorem ofRaw?_of_ofRaw {previous : Option RawInstruction}
    {instruction : RawInstruction} {emitted : Instruction}
    (closed : emitted = Instruction.ofRaw previous instruction)
    (present : ∀ opcode, emitted ≠ .unadmitted opcode) :
    Instruction.ofRaw? previous instruction = some emitted := by
  cases decoded : Instruction.ofRaw? previous instruction with
  | none =>
    simp only [Instruction.ofRaw, decoded] at closed
    exact absurd closed (present _)
  | some value =>
    rw [Instruction.ofRaw_of_ofRaw? decoded] at closed
    rw [closed]

#print axioms ofRaw?_of_ofRaw

/-- Code that is the decoding of the raw body emits, at each live `decodedValueSite`, the raw
    value decoding of its instruction after the raw instruction before it. -/
private theorem decodedSite_same {raw : RawMethod} {code : List Instruction}
    {live : Nat → Bool} {decodeSite : SiteDecoder}
    (same : code = Instruction.ofRawCode none raw.code
      (Instruction.withSiteDecoder (foldRoles raw.code).toArray live decodeSite))
    {pc : Nat} {instruction : RawInstruction} {role : Option FoldRole} {emitted : Instruction}
    (rawAt : raw.code[pc]? = some instruction)
    (roleAt : (foldRoles raw.code)[pc]? = some role) (emittedAt : code[pc]? = some emitted) :
    decodedValueSite instruction role emitted = true →
      Instruction.ofRaw? (rawBefore (raw.code[·]?) pc) instruction = some emitted := by
  intro site
  simp only [decodedValueSite, Bool.and_eq_true, Bool.not_eq_true'] at site
  obtain ⟨⟨unbound, fixed⟩, present⟩ := site
  have notHole : ∀ opcode, emitted ≠ .unadmitted opcode := by
    intro opcode hole
    subst hole
    simp at present
  rw [same] at emittedAt
  cases role with
  | some role =>
    cases role <;> first
      | (simp at fixed; done)
      | exact Instruction.withSiteDecoder_role rawAt roleAt emittedAt (by simp [unbound])
          (by simp) notHole
  | none =>
    rw [Instruction.ofRawCode_getElem? raw.code pc _, Instruction.ofRawAt, rawAt] at emittedAt
    cases active : live pc with
    | false =>
      exact absurd (by simpa [Instruction.withSiteDecoder, active] using
        (Option.some.inj emittedAt).symm) (notHole _)
    | true =>
      have closed : emitted = Instruction.ofClosedValue
          (rawBefore (FlowIndex.ofList raw.code).get? pc) instruction := by
        simpa [Instruction.withSiteDecoder, active, unbound, roleAt, rawBefore,
          FlowIndex.get?_ofList] using (Option.some.inj emittedAt).symm
      have flow : (FlowIndex.ofList raw.code).get? = (fun target => raw.code[target]?) :=
        funext (FlowIndex.get?_ofList raw.code)
      rw [flow] at closed
      unfold Instruction.ofClosedValue at closed
      repeat' split at closed
      all_goals first | exact absurd closed (notHole _) | exact ofRaw?_of_ofRaw closed notHole

#print axioms decodedSite_same

/-- Every reachable pc passes its scalar site check. -/
private theorem ScalarFlowValid.site_at {raw : RawMethod} {features : FeatureCertificate}
    {certificate : ScalarCertificate} {code : List Instruction}
    {atomic : Option (Std.TreeSet Nat)}
    (valid : ScalarFlowValid raw features certificate code atomic)
    {pc : Nat} {instruction : RawInstruction} {role : Option FoldRole} {feature : FeatureState}
    {stack : List ScalarKind} {emitted : Instruction}
    (rawAt : raw.code[pc]? = some instruction)
    (roleAt : (foldRoles raw.code)[pc]? = some role)
    (featureAt : features[pc]? = some (some feature))
    (stackAt : certificate[pc]? = some (some stack)) (emittedAt : code[pc]? = some emitted) :
    checkScalarSite raw atomic
      (nativeDispatchContext raw (features.map Option.isSome))
      (ScalarLocals.indexed raw (nativeDispatchContext raw (features.map Option.isSome)))
      (FlowIndex.ofList raw.code).get?
      (fun after target => match (features.zip certificate)[target]? with
        | some (some _, incoming) => incoming == some after
        | _ => false)
      ((instruction, role), pc) (some feature) (some stack) emitted = true := by
  have pairAt : (raw.code.zip (foldRoles raw.code)).zipIdx[pc]? =
      some ((instruction, role), pc) := by
    simp [List.getElem?_zipIdx, List.getElem?_zip_eq_some, rawAt, roleAt]
  have statesAt : (features.zip certificate)[pc]? = some (some feature, some stack) :=
    List.getElem?_zip_eq_some.mpr ⟨featureAt, stackAt⟩
  have sites := valid.2.2.2.2
  rw [all3Flow_eq _ _ _ _ _ _ List.drop_zero.symm] at sites
  have checked := all3_at sites pairAt statesAt emittedAt
  exact checked

#print axioms ScalarFlowValid.site_at

/-- At every reachable pc of code that is the decoding of the raw body, the emitted
    instruction is the scalar encoding the raw one implies after the raw instruction before it. -/
theorem ScalarFlowValid.instruction_checked {raw : RawMethod}
    {features : FeatureCertificate}
    {certificate : ScalarCertificate} {code : List Instruction}
    {atomic : Option (Std.TreeSet Nat)}
    (valid : ScalarFlowValid raw features certificate code atomic)
    {live : Nat → Bool} {decodeSite : SiteDecoder}
    (codeDecodes : code = Instruction.ofRawCode none raw.code
      (Instruction.withSiteDecoder (foldRoles raw.code).toArray live decodeSite))
    {pc : Nat} {instruction : RawInstruction} {role : Option FoldRole} {feature : FeatureState}
    {stack : List ScalarKind} {emitted : Instruction}
    (rawAt : raw.code[pc]? = some instruction)
    (roleAt : (foldRoles raw.code)[pc]? = some role)
    (featureAt : features[pc]? = some (some feature))
    (stackAt : certificate[pc]? = some (some stack)) (emittedAt : code[pc]? = some emitted) :
    scalarEmissionMatches role (rawBefore (raw.code[·]?) pc) instruction stack emitted
      (atomic := (atomic.any (·.contains pc))) = true := by
  rw [← decodedEmission_eq _ _ _ _ _ _ (decodedSite_same codeDecodes rawAt roleAt emittedAt)]
  have checked := valid.site_at rawAt roleAt featureAt stackAt emittedAt
  simp only [checkScalarSite, Bool.and_eq_true] at checked
  simpa only [rawBefore, FlowIndex.get?_ofList] using checked.1.2

#print axioms ScalarFlowValid.instruction_checked

/-- At every reachable pc of code that is the decoding of the raw body, the indirect access rule
    holds with the raw value comparison the scalar check skips at a `decodedValueSite`. -/
theorem ScalarFlowValid.indirect_checked {raw : RawMethod}
    {features : FeatureCertificate}
    {certificate : ScalarCertificate} {code : List Instruction}
    {atomic : Option (Std.TreeSet Nat)}
    (valid : ScalarFlowValid raw features certificate code atomic)
    {live : Nat → Bool} {decodeSite : SiteDecoder}
    (codeDecodes : code = Instruction.ofRawCode none raw.code
      (Instruction.withSiteDecoder (foldRoles raw.code).toArray live decodeSite))
    {pc : Nat} {instruction : RawInstruction} {role : Option FoldRole} {feature : FeatureState}
    {stack : List ScalarKind} {emitted : Instruction}
    (rawAt : raw.code[pc]? = some instruction)
    (roleAt : (foldRoles raw.code)[pc]? = some role)
    (featureAt : features[pc]? = some (some feature))
    (stackAt : certificate[pc]? = some (some stack)) (emittedAt : code[pc]? = some emitted) :
    indirectSiteWindow (raw.code[·]?) pc instruction emitted = true := by
  have redundant := decodedValue_redundant (decodedSite_same codeDecodes rawAt roleAt emittedAt)
  have checked := valid.site_at rawAt roleAt featureAt stackAt emittedAt
  simp only [checkScalarSite, Bool.and_eq_true] at checked
  have window := checked.1.1.1.2
  have flow : (FlowIndex.ofList raw.code).get? = (fun target => raw.code[target]?) :=
    funext (FlowIndex.get?_ofList raw.code)
  rw [flow] at window
  unfold indirectSiteWindow indirectAccessMatches at window ⊢
  simpa only [redundant, Bool.false_or] using window

#print axioms ScalarFlowValid.indirect_checked

/-- At a reachable pc the certificate's stack passes the raw instruction's scalar transfer, or
    the site is a narrowing store the interpreter rejects, and every successor's certificate
    entry is exactly the transferred stack. -/
theorem ScalarFlowValid.transfer_at {raw : RawMethod} {features : FeatureCertificate}
    {certificate : ScalarCertificate} {code : List Instruction}
    {atomic : Option (Std.TreeSet Nat)}
    (valid : ScalarFlowValid raw features certificate code atomic)
    {pc : Nat} {instruction : RawInstruction} {role : Option FoldRole}
    {feature : Option FeatureState} {stack : List ScalarKind} {emitted : Instruction}
    (rawAt : raw.code[pc]? = some instruction)
    (roleAt : (foldRoles raw.code)[pc]? = some role)
    (featureAt : features[pc]? = some feature)
    (stackAt : certificate[pc]? = some (some stack)) (emittedAt : code[pc]? = some emitted) :
    ∃ state, feature = some state ∧ (scalarStoreFault raw instruction stack emitted = true ∨
      ∃ after successors, scalarTransfer raw instruction stack role
          (nativeDispatchContext raw (features.map Option.isSome))
          (previous := rawBefore (raw.code[·]?) pc) = some after ∧
        featureSuccessors role pc instruction state.stack = some successors ∧
        ∀ target ∈ successors, certificate[target]? = some (some after)) := by
  have sites := ((ScalarFlowValid_iff_list raw features certificate code atomic).mp valid).2.2.2.2
  have pairAt : ((raw.code.zip (foldRoles raw.code)).zipIdx.zip features)[pc]? =
      some (((instruction, role), pc), feature) := by
    simp [List.getElem?_zipIdx, List.getElem?_zip_eq_some, rawAt, roleAt, featureAt]
  have checked := all3_at sites pairAt stackAt emittedAt
  cases feature with
  | none => simp [checkScalarSite] at checked
  | some state =>
    refine ⟨state, rfl, ?_⟩
    simp only [checkScalarSite, Bool.and_eq_true, Bool.or_eq_true] at checked
    rcases checked.2 with fault | transfer
    · exact Or.inl fault
    · right
      split at transfer
      · rename_i after successors transferred successorsAt
        refine ⟨after, successors, transferred, successorsAt, fun target member => ?_⟩
        have reached := List.all_eq_true.mp transfer target member
        split at reached
        · exact beq_iff_eq.mp reached
        · cases reached
      · cases transfer

#print axioms ScalarFlowValid.transfer_at

/-- At a live folded pc of code decoded from a prefix-valid literal, the decoder selects its
    certified instruction. The decoded operation passes the feature and scalar checks at that pc.
    The managed and constrained call certificates bind a direct tail call to its raw operand. -/
theorem fold_decoding_agreement {layouts : Array RawLayout} {raw : RawMethod}
    {constants : Nat → Option W32} {linkAt : Nat → Option Link} {profile : FeatureProfile}
    {features : FeatureCertificate} {reachable : List Bool} {body : Method}
    {scalars : ScalarCertificate} {types : List DispatchType} {methods : List SpecializedMethod}
    {imports : List ImportSlot} {modelled : CallOpcode × MethodRef → Bool}
    (prefixes : rawPrefixesValid raw.returnType raw.code body.code = true)
    (featureFlow : FeatureFlowValid layouts constants linkAt raw profile features reachable
      body.code)
    (scalarFlow : ScalarFlowValid raw features scalars body.code)
    (calls : ManagedCallsValid methods imports modelled (lowerConstrainedRaw types raw)
      reachable body)
    (constrained : ConstrainedCallsValid types methods raw reachable body)
    {live : Nat → Bool} {decodeSite : SiteDecoder}
    (codeDecodes : body.code = Instruction.ofRawCode none raw.code
      (Instruction.withSiteDecoder (foldRoles raw.code).toArray live decodeSite))
    {pc : Nat} {instruction : RawInstruction} {role : FoldRole} {state : FeatureState}
    {stack : List ScalarKind} {emitted : Instruction}
    (rawAt : raw.code[pc]? = some instruction)
    (roleAt : (foldRoles raw.code)[pc]? = some (some role))
    (featureAt : features[pc]? = some (some state)) (stackAt : scalars[pc]? = some (some stack))
    (codeAt : body.code[pc]? = some emitted)
    (supported : match role with
      | .blocked => False
      | .tailCall => ∃ prefixOffset callOffset site token target,
        rawBefore (raw.code[·]?) pc = some ⟨prefixOffset, 0xFE14, .none⟩ ∧
        instruction = ⟨callOffset, 40, .call site⟩ ∧ site.target = .managed token ∧
        body.linkAt pc = some (.direct target)
      | _ => True) :
    let previous := rawBefore (raw.code[·]?) pc
    invalidPredecessor previous instruction = false ∧
      Instruction.ofRole? role previous instruction = some emitted ∧
      ∀ decoded, Instruction.ofRole? role previous instruction = some decoded →
        featureOpMatchesAt layouts raw (some role) instruction decoded previous = true ∧
        scalarEmissionMatches (some role) previous instruction stack decoded = true := by
  have feature := featureFlow.instruction_checked codeDecodes rawAt roleAt featureAt codeAt
  have scalar := scalarFlow.instruction_checked codeDecodes rawAt roleAt featureAt stackAt codeAt
  have bound : Instruction.ofRole? role (rawBefore (raw.code[·]?) pc) instruction =
      some emitted := by
    cases role with
    | argument => exact argument_of_featureOpMatchesAt feature
    | tailCall =>
      obtain ⟨_, _, _, _, _, tailAt, rfl, managed, linked⟩ := supported
      have live : reachable[pc]? = some true := by
        rw [featureFlow.2.2.1]
        simp [List.getElem?_map, featureAt]
      exact (calls.tailCall_target constrained rawAt tailAt codeAt live feature managed linked).1
    | blocked => exact supported.elim
    | head | interior | typeHead | typeOperand | result | raise | typeBranch | interpolation
    | freshString | consumed | parameterName =>
      exact (fixedRole_matches _ _ _ _ _ _ trivial).mp feature
  refine ⟨?_, bound, ?_⟩
  · cases pc with
    | zero => rfl
    | succ index =>
      simp only [rawBefore, Nat.add_one_sub_one, beq_iff_eq, Nat.succ_ne_zero, if_false]
      cases before : raw.code[index]? with
      | none => rfl
      | some modifier =>
        apply rawPrefixesValid_predecessor prefixes before rawAt
        intro hole
        have wrong := Option.some.inj (codeAt.symm.trans hole)
        rw [wrong] at bound
        exact Instruction.ofRole?_ne_unadmitted _ _ _ _ bound
  · intro decoded found
    cases Option.some.inj (bound.symm.trans found)
    exact ⟨feature, scalar⟩

#print axioms fold_decoding_agreement

end CIL.Extraction
