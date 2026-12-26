import CIL.Instructions

/-!
# Runtime models

A runtime model is the meaning the checked interpreter gives a call to an unextracted method.
It is an intrinsic, a checked memory helper, a hardware feature test or a constant.
It is a reference comparison or subtraction, an unaligned typed transfer or `Unsafe.SkipInit`.
It is the `System.Object` constructor or a span constructor run in place on a span local.
It is an array-pool operation, a list operation, a stack probe or a string constructor.
`CIL.Safety.runModel` executes a model.
`MemoryOp.callReached` names the memory operations no opcode emits.
-/

namespace CIL

/-- The opcode of a call site whose target a runtime model can stand for. -/
inductive CallOpcode where
  | call | callvirt | newobj
  deriving DecidableEq, Repr

/-- The order of two references that `Unsafe.AreSame` (`same`), `IsAddressLessThan`
    (`less`: the first below the second) and `IsAddressGreaterThan` (`greater`) test. -/
inductive ReferenceRelation where
  | same | less | greater
  deriving DecidableEq, Repr

/-- Shared-pool access, rental acquisition and return of ownership. -/
inductive ArrayPoolOperation where
  | shared | rent | release
  deriving DecidableEq, Repr

/-- The members of `List<T>` a runtime model stands for: the constructor, with or without an
    initial capacity, then `Count`, `Add`, the indexer's getter and setter, and `Clear`. -/
inductive ListOperation where
  | create (capacity : Bool) | count | add | get | set | clear
  deriving DecidableEq, Repr

/-- Every popped operand of a list operation, the receiver included. -/
def ListOperation.argumentCount : ListOperation → Nat
  | .create capacity => if capacity then 1 else 0
  | .count | .clear => 1
  | .add | .get => 2
  | .set => 3

/-- What a call to a modelled runtime method does. -/
inductive RuntimeModel where
  /-- An intrinsic taking `argc` operands, available only where the profile has it. -/
  | intrinsic (operation : Intrinsic) (argc : Nat)
  /-- A checked memory helper, run as `memoryInstruction` runs `operation`. -/
  | memory (operation : MemoryOp)
  /-- A hardware feature test, answered by the method's profile. -/
  | feature (feature : Feature)
  /-- A constant of the target, such as `IntPtr.Size` or `Unsafe.SizeOf<T>`. -/
  | constant (value : W32)
  /-- `Unsafe.AreSame`, `IsAddressLessThan` or `IsAddressGreaterThan`. -/
  | referenceCompare (relation : ReferenceRelation)
  /-- `Unsafe.SubtractByteOffset`: the reference moved back by a byte offset. -/
  | referenceSubtract
  /-- `Unsafe.ReadUnaligned` (`store` false) or `WriteUnaligned` of a value of `kind`. -/
  | typedTransfer (kind : TransferKind) (store : Bool)
  /-- `Unsafe.SkipInit`: its out reference must form, and nothing is written. -/
  | skipInit
  /-- The `System.Object` constructor, which only consumes its receiver. -/
  | objectConstructor
  /-- `System.Type.GetTypeFromHandle` on a closed metadata type. -/
  | typeFromHandle
  /-- `System.Type.op_Equality` or `op_Inequality` on two runtime types. -/
  | typeEquality (equal : Bool)
  /-- A span constructor called on the home of a span local or homed parameter: `constructor`
      builds the span from the explicit arguments and the slot the home names then holds it. -/
  | spanInPlace (constructor : SpanConstructor)
  /-- An exact shared-array-pool operation on a supported reference-free element type. -/
  | arrayPool (operation : ArrayPoolOperation) (element : ArrayElement)
  /-- A `List<T>` member of the closed class `owner` over reference-free scalar `element`s, whose
      contents live in the memory's collection table. -/
  | list (operation : ListOperation) (owner : Extraction.TypeExpr) (element : ArrayElement)
  /-- `Array.Empty<T>()`: an empty array of a reference-free element type. -/
  | emptyArray (element : ArrayElement)
  /-- `ToArray` on a span of `element`: a fresh array that holds a copy of the span. -/
  | spanToArray (element : ArrayElement)
  /-- `RuntimeHelpers.TryEnsureSufficientExecutionStack`: the next answer the caller supplies,
      since the model has no stack depth to decide it. -/
  | stackProbe
  /-- `new string(char, int)`: a fresh string of the count's copies of the character. -/
  | stringFill
  deriving DecidableEq, Repr

/-- Operands a model observes; the checked interpreter rejects the call when any of them has
    unspecified bits. Intrinsics count none, since they decide themselves which bits they read. -/
def RuntimeModel.observerCount : RuntimeModel → Nat
  | .intrinsic .. | .feature _ | .constant _ | .objectConstructor | .stackProbe => 0
  | .memory operation => operation.argumentCount
  | .spanInPlace constructor => constructor.operation.argumentCount
  | .referenceCompare _ | .referenceSubtract => 2
  | .typedTransfer _ store => if store then 2 else 1
  | .skipInit | .typeFromHandle => 1
  | .typeEquality _ | .stringFill => 2
  | .arrayPool .shared _ => 0
  | .arrayPool .rent _ => 2
  | .arrayPool .release _ => 3
  | .list operation _ _ => operation.argumentCount
  | .emptyArray _ => 0
  | .spanToArray _ => 1

/-- Whether `profile` may run `model`: an intrinsic must be available in it, and every other
    model runs under any profile. -/
def RuntimeModel.available (profile : FeatureProfile) : RuntimeModel → Bool
  | .intrinsic operation _ => operation.available profile
  | _ => true

/-- Whether only a call to a runtime method reaches `operation`, so that no opcode emits it.
    `cpblk` and `initblk` emit the block operations, which calls also reach, so they count as
    opcode meanings. The match has no default, so each new operation is classified. -/
def MemoryOp.callReached : MemoryOp → Bool
  -- Views, spans and their observations
  | .observeView _ | .spanReinterpret .. | .spanCopy .. | .spanEqual _ | .spanFill .. | .arrayFill ..
  | .spanIndexOfAnyExcept _ | .spanReverse
  | .spanCreate | .spanReference | .createSpan _ | .spanItem _ | .spanLength | .spanEmpty ..
  | .spanFromReference .. | .spanSingleReference .. | .spanSlice .. | .spanReadOnly
  | .arraySpan .. => true
  -- Transfers and wide arithmetic
  | .binaryRead .. | .binaryWrite .. | .marshalRead .. | .marshalWrite .. | .pointerTransfer ..
  | .vectorUnsafe .. | .bigMul64 _ | .divRemOut _ => true
  -- References, bit casts and guards
  | .asRef | .add .. | .byteOffset | .bitcastByteBool | .bitcastValue .. | .nullRef | .isNullRef
  | .throwIfNull | .zeroGuard .. | .comparisonGuard .. | .primitiveCompare .. => true
  | .nullable .. => true
  -- Opcode meanings: blocks, vector loads and stores, arrays
  | .copyBlock _ | .initBlock _
  | .load128 | .load256 | .load512 | .store128 | .store256 | .store512 => false

end CIL
