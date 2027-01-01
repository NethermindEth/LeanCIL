import CIL.Safety.InstructionMemory
import CIL.Extraction.RuntimeModels

/-!
# Accesses through an address

The instructions and runtime models that read or write memory through a managed pointer, with the
stack positions of their addresses. The CLR throws `NullReferenceException` at such an access when
the address is null, so `CIL.Safety.raisedException` raises that exception only at an operation
listed here. The list depends on the instruction, the model its call runs and the operands that
decide whether anything is accessed, never on the fault the model reported: the model faults on a
null operand of `Unsafe.ByteOffset`, for which the CLR computes a distance.
`CIL.Safety.NullAccessLemmas` proves that a listed operation raises exactly for a null address.
-/

namespace CIL.Safety

/-- The positions in `stack`, counted from its top, of the addresses `operation` accesses memory
    through. A block operation of zero bytes and a `MemoryMarshal.Write` or `TryWrite` into too
    short a span access nothing. A vector transfer at a nonzero element offset is left out, since
    null moved by it need not lie in the range where the CLR reports a null reference. The match
    has no default, so each new operation is classified. -/
def memoryAddresses (operation : CIL.MemoryOp) (stack : List Value) : List Nat :=
  match operation with
  -- Blocks: the source lies above the destination
  | .copyBlock _ => if zeroCount stack then [] else [1, 2]
  | .initBlock _ => if zeroCount stack then [] else [2]
  -- Typed and vector transfers
  | .pointerTransfer _ _ store => if store then [1] else [0]
  | .vectorUnsafe _ _ _ false => [0]
  | .vectorUnsafe _ _ _ true => match stack with
    | .scalar (.i64 elements) :: _ => if elements = 0 then [1] else []
    | _ => []
  -- Out references
  | .bigMul64 _ | .divRemOut _ => [0]
  | .binaryRead _ _ _ trying | .marshalRead _ trying => if trying then [0] else []
  -- The value written to a span
  | .marshalWrite kind _ => match stack with
    | _ :: .bufferSpan view :: _ => if kind.width ≤ view.length then [0] else []
    | _ => []
  -- Receivers
  | .primitiveCompare .. => [1]
  | .nullable .hasValue .. | .nullable .value .. | .nullable .valueOrDefault .. => [0]
  | .nullable .valueOr .. | .nullable .construct .. => [1]
  | .nullable .create .. => []
  -- Vector loads and stores, which no call reaches
  | .load128 | .load256 | .load512 | .store128 | .store256 | .store512 => []
  -- Views and spans, whose references the model checks when it makes them
  | .observeView _ | .spanReinterpret .. | .spanCopy .. | .spanEqual _ | .spanFill ..
  | .arrayFill .. | .spanIndexOfAnyExcept _ | .spanReverse | .spanCreate | .spanReference
  | .createSpan _ | .spanItem _ | .spanLength | .spanEmpty .. | .spanFromReference ..
  | .spanSingleReference .. | .spanSlice .. | .spanReadOnly | .arraySpan .. | .binaryWrite .. => []
  -- References, bit casts and guards
  | .asRef | .add .. | .byteOffset | .bitcastByteBool | .bitcastValue .. | .nullRef | .isNullRef
  | .throwIfNull | .zeroGuard .. | .comparisonGuard .. => []
where
  /-- Whether the byte count on top of the stack is zero. -/
  zeroCount : List Value → Bool
    | .scalar (.i32 count) :: _ => count = 0
    | _ => false

/-- The positions in `stack` of the addresses the runtime model `model` accesses memory through.
    The match has no default, so each new model is classified. -/
def modelAddresses (model : CIL.RuntimeModel) (stack : List Value) : List Nat :=
  match model with
  | .memory operation => memoryAddresses operation stack
  | .typedTransfer _ store => if store then [1] else [0]
  | .intrinsic .. | .feature _ | .constant _ | .referenceCompare _ | .referenceSubtract | .skipInit
  | .objectConstructor | .typeFromHandle | .typeEquality _ | .spanInPlace _ | .arrayPool ..
  | .list .. | .emptyArray _ | .spanToArray _ | .stackProbe | .stringFill => []

/-- The positions in `stack`, counted from its top, of the addresses `operation` at `pc` of `body`
    accesses memory through. A call accesses what its runtime model does, and one whose pc states a
    link accesses nothing itself. -/
def accessedAddresses (body : CIL.Method) (pc : Nat) (operation : CIL.Instruction)
    (stack : List Value) : List Nat :=
  match operation with
  | .ldind _ | .ldobj _ | .initobj _ | .ldfld _ | .ldflda _ => [0]
  | .stind _ | .stobj _ | .stfld _ => [1]
  | .cpobj _ => [0, 1]
  | .cpblk alignment => memoryAddresses (.copyBlock alignment) stack
  | .initblk alignment => memoryAddresses (.initBlock alignment) stack
  | .call method _ => match body.linkAt pc with
    | none => match CIL.Extraction.runtimeModel body.environment .call method with
      | some model => modelAddresses model stack
      | none => []
    | some _ => []
  | _ => []

/-- Whether `value` is a null managed pointer, writable or read-only. -/
def Value.isNullPointer (value : Value) : Bool :=
  value == .reference .null || value == .readOnlyReference .null

/-- Whether `operation` at `pc` of `body` accesses memory through a null managed pointer on
    `stack`, for which the CLR throws `NullReferenceException`. -/
def accessesNull (body : CIL.Method) (pc : Nat) (operation : CIL.Instruction)
    (stack : List Value) : Bool :=
  (accessedAddresses body pc operation stack).any fun position =>
    stack[position]?.any Value.isNullPointer

end CIL.Safety
