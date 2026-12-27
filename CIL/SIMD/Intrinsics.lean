import CIL.SIMD.Vector
import CIL.ScalarIntrinsics
import CIL.SIMD.AdvSimd
import CIL.SIMD.SSE
import CIL.SIMD.AVX2
import CIL.SIMD.AVX512
import CIL.SIMD.AVX
import CIL.SIMD.BMI1
import CIL.SIMD.BMI2
import CIL.SIMD.ArmBase
import CIL.SIMD.AVX512DQ
import CIL.SIMD.X86Base
import CIL.SIMD.AES
import CIL.SIMD.Sha3

/-!
# Intrinsics

The hardware and runtime intrinsics an extracted method may call, grouped by ISA family,
and `evalIntrinsic`, their meaning on evaluation-stack values. The per-ISA files define the
bit-level operations; whether a profile may call an intrinsic is `Intrinsic.available`, and
`Intrinsic.requiredFeatures` in `CIL/ProfileEquivalence.lean` lists the features each needs.
-/

namespace CIL

/-- Portable vector operations with software semantics on every target.
    `width` is the vector width in bits; lanes are 64 bits unless named otherwise. -/
inductive VectorIntrinsic where
  | add64 (width : Nat) | sub64 (width : Nat) | mul64 (width : Nat)
  | ltu64 (width : Nat) | eq64 (width : Nat)
  | lt64 (width : Nat)
  | equalsAll (width : Nat)
  | band (width : Nat) | bor (width : Nat) | bxor (width : Nat) | bnot (width : Nat)
  | reinterpret (width : Nat) | zero (width : Nat) | ones (width : Nat)
  | create64 (width : Nat) | extract64 (width : Nat) | ashr64 (width : Nat)
  | create32 (width : Nat) | createScalar32 (width : Nat) | createScalar64 (width : Nat)
  | extractMSB64 (width : Nat) | sum64 (width : Nat)
  | eq8 (width : Nat) | extractMSB8 (width : Nat)
  | createScalarUnsafe64 | lower64
  | combine256
  deriving DecidableEq, Repr

/-- ARM AdvSimd intrinsics. -/
inductive AdvSimdIntrinsic where
  | extract64 | reverseElement8 | zipLow64 | zipHigh64
  | extractNarrowingLower64 | multiplyWideningLower32
  deriving DecidableEq, Repr

/-- SSE2 and SSSE3 intrinsics. -/
inductive SSEIntrinsic where
  | shiftLeftBytes | alignBytes | shuffleBytes | multiplyEven32
  deriving DecidableEq, Repr

/-- AVX2 intrinsics on 256-bit vectors. -/
inductive AVX2Intrinsic where
  | permute4x64 | blend32 | add64 | eq64 | signedgt64 | multiplyEven32 | shr64 | shl64
  | band | bor | bxor | andNot | shr64Count | shl64Count | shuffleBytes
  deriving DecidableEq, Repr

/-- AVX-512F intrinsics; the 512-bit comparisons need only AVX-512F, the rest also VL. -/
inductive AVX512Intrinsic where
  | alignRight64 | ternaryLogic | ltu64 | gtu64 | geu64 | ltu512 | gtu512 | permuteVar4x64x2
  deriving DecidableEq, Repr

/-- AVX intrinsics on 256-bit vectors. -/
inductive AVXIntrinsic where
  | moveMask64 | testZ64 | moveMask32 | blend32
  deriving DecidableEq, Repr

/-- BMI1 intrinsics. -/
inductive BMI1Intrinsic where
  | bextr32
  deriving DecidableEq, Repr

/-- BMI2 intrinsics. -/
inductive BMI2Intrinsic where
  | multiplyHigh64
  deriving DecidableEq, Repr

/-- ARM64 base intrinsics. -/
inductive ArmBaseIntrinsic where
  | multiplyHigh64
  deriving DecidableEq, Repr

/-- AVX-512DQ intrinsics. -/
inductive AVX512DQIntrinsic where
  | moveMask64 | mul64 | moveMask512
  deriving DecidableEq, Repr

/-- x64 base intrinsics. -/
inductive X86BaseIntrinsic where
  | divRem64
  deriving DecidableEq, Repr

/-- x86 AES intrinsics on 128-bit byte vectors. -/
inductive AESIntrinsic where
  | encrypt
  deriving DecidableEq, Repr

/-- ARM64 AES intrinsics on 128-bit byte vectors. -/
inductive ArmAESIntrinsic where
  | encrypt | mixColumns
  deriving DecidableEq, Repr

/-- ARM64 SHA3 intrinsics on 128-bit vectors of 64-bit lanes. -/
inductive ArmSha3Intrinsic where
  | xor3 | bitwiseClearXor | rotateLeftBy1AndXor | xorRotateRight
  deriving DecidableEq, Repr

/-- ISA families are explicit; the common family contains portable bit-pattern operations. -/
inductive Intrinsic where
  | scalar (op : ScalarIntrinsic)
  | vector (op : VectorIntrinsic)
  | advSimd (op : AdvSimdIntrinsic)
  | sse (op : SSEIntrinsic)
  | avx2 (op : AVX2Intrinsic)
  | avx512 (op : AVX512Intrinsic)
  | avx (op : AVXIntrinsic)
  | bmi1 (op : BMI1Intrinsic)
  | bmi2 (op : BMI2Intrinsic)
  | armBase64 (op : ArmBaseIntrinsic)
  | avx512DQ (op : AVX512DQIntrinsic)
  | x86Base (op : X86BaseIntrinsic)
  | aes (op : AESIntrinsic)
  | armAes (op : ArmAESIntrinsic)
  | armSha3 (op : ArmSha3Intrinsic)
  deriving DecidableEq, Repr

/-- A `bool` result as the `i32` the evaluation stack holds. -/
private def boolValue (p : Bool) : Value := .i32 (if p then 1 else 0)

/-- A whole-vector operation on two vectors of `width` bits. -/
private def binaryVector (width : Nat) (f : {n : Nat} → BitVec n → BitVec n → BitVec n)
    : List Value → Option Value
  | [.v128 a, .v128 b] => if width == 128 then some (.v128 (f a b)) else none
  | [.v256 a, .v256 b] => if width == 256 then some (.v256 (f a b)) else none
  | [.v512 a, .v512 b] => if width == 512 then some (.v512 (f a b)) else none
  | _ => none

/-- A lanewise 64-bit operation on two vectors of `width` bits. -/
private def binaryLanes (width : Nat) (f : W64 → W64 → W64) : List Value → Option Value
  | [.v128 a, .v128 b] => if width == 128 then some (.v128 (Vector.zip128 f a b)) else none
  | [.v256 a, .v256 b] => if width == 256 then some (.v256 (Vector.zip256 f a b)) else none
  | [.v512 a, .v512 b] => if width == 512 then some (.v512 (Vector.zip512 f a b)) else none
  | _ => none

/-- An 8-bit immediate operand; a larger `i32` is stuck. -/
def immediate (v : Value) : Option (BitVec 8) :=
  match v with
  | .i32 x => if x.toNat < 256 then some (x.setWidth 8) else none
  | _ => none

/-- The defined low lane of a 128-bit vector whose upper lane may be unspecified. -/
def lowLane : Value → Option W64
  | .v128 bits => some (Vector.lane64 bits 0)
  | .v128Low64 low => some low
  | _ => none

/-- The low lanes of 128-bit operands, each of which must have a defined low lane. -/
def lowLanes : List Value → Option (List W64)
  | [] => some []
  | value :: values => match lowLane value, lowLanes values with
    | some lane, some lanes => some (lane :: lanes)
    | _, _ => none

/-- The low lanes of 128-bit operands of which at least one has an unspecified upper lane;
    fully specified operands are left to the whole-vector rules. -/
def partialLowLanes (args : List Value) : Option (List W64) :=
  if args.any Value.hasUnspecified then lowLanes args else none

/-- `^` on vectors with an unspecified upper lane. -/
def partialXor (args : List Value) : Option Value :=
  match partialLowLanes args with
  | some [left, right] => some (.v128Low64 (left ^^^ right))
  | _ => none

/-- EOR3 on vectors with an unspecified upper lane. -/
def partialEor3 (args : List Value) : Option Value :=
  match partialLowLanes args with
  | some [value1, value2, value3] => some (.v128Low64 (value1 ^^^ value2 ^^^ value3))
  | _ => none

/-- BCAX on vectors with an unspecified upper lane. -/
def partialBcax (args : List Value) : Option Value :=
  match partialLowLanes args with
  | some [xor, value, mask] => some (.v128Low64 (xor ^^^ (value &&& ~~~mask)))
  | _ => none

/-- RAX1 on vectors with an unspecified upper lane. -/
def partialRax1 (args : List Value) : Option Value :=
  match partialLowLanes args with
  | some [xor, rol1] => some (.v128Low64 (xor ^^^ rol1.rotateLeft 1))
  | _ => none

/-- XAR on vectors with an unspecified upper lane, with the rotation the runtime allows. -/
def partialXar : List Value → Option Value
  | [left, right, count] => match partialLowLanes [left, right], immediate count with
    | some [left, right], some count =>
      if count.toNat < 64 then some (.v128Low64 ((left ^^^ right).rotateRight count.toNat))
      else none
    | _, _ => none
  | _ => none

/-- The 64-bit lanewise operations on operands with an unspecified upper lane. The low lane is
    the operation on the defined low lanes and the upper lane stays unspecified, so a later read
    or store of it still faults. -/
def evalPartialLanes (op : Intrinsic) (args : List Value) : Option Value :=
  match op with
  | .vector (.bxor 128) => partialXor args
  | .armSha3 .xor3 => partialEor3 args
  | .armSha3 .bitwiseClearXor => partialBcax args
  | .armSha3 .rotateLeftBy1AndXor => partialRax1 args
  | .armSha3 .xorRotateRight => partialXar args
  | _ => none

/-- ARM64 SHA3 on fully specified vectors: EOR3, BCAX, RAX1, and XAR, whose rotation the
    runtime limits to 0 through 63. -/
def evalSha3 (op : ArmSha3Intrinsic) (args : List Value) : Option Value :=
  match op, args with
  | .xor3, [.v128 value1, .v128 value2, .v128 value3] =>
    some (.v128 (Vector.armSha3Xor value1 value2 value3))
  | .bitwiseClearXor, [.v128 xor, .v128 value, .v128 mask] =>
    some (.v128 (Vector.armSha3BitwiseClearXor xor value mask))
  | .rotateLeftBy1AndXor, [.v128 xor, .v128 rol1] =>
    some (.v128 (Vector.armSha3RotateLeftBy1AndXor xor rol1))
  | .xorRotateRight, [.v128 left, .v128 right, i] => do
    let count ← immediate i
    if count.toNat < 64 then some (.v128 (Vector.armSha3XorRotateRight left right count.toNat))
    else none
  | _, _ => none

/-- An intrinsic on its arguments, first argument first. Type, arity and immediate failures
    are explicit. ISA availability is checked during extraction. -/
def evalIntrinsic (op : Intrinsic) (args : List Value) : Option Value := do
  match op, args with
  -- Portable scalar helpers.
  | .scalar operation, xs => evalScalarIntrinsic operation xs
  -- Portable vectors at any width: lanewise arithmetic and comparisons, bitwise operations.
  | .vector (.add64 w), xs => binaryLanes w (· + ·) xs
  | .vector (.sub64 w), xs => binaryLanes w (· - ·) xs
  | .vector (.mul64 w), xs => binaryLanes w (· * ·) xs
  | .vector (.ltu64 w), xs => binaryLanes w (fun a b => Vector.mask64 (a.ult b)) xs
  | .vector (.lt64 w), xs => binaryLanes w (fun a b => Vector.mask64 (a.slt b)) xs
  | .vector (.eq64 w), xs => binaryLanes w (fun a b => Vector.mask64 (a == b)) xs
  | .vector (.eq8 128), [.v128 left, .v128 right] =>
    some (.v128 (Vector.compareEqualBytes left right))
  | .vector (.eq8 256), [.v256 left, .v256 right] =>
    some (.v256 (Vector.compareEqualBytes left right))
  | .vector (.band w), xs => binaryVector w (fun a b => a &&& b) xs
  | .vector (.bor w), xs => binaryVector w (fun a b => a ||| b) xs
  | .vector (.bxor w), xs =>
    (evalPartialLanes (.vector (.bxor w)) xs).orElse (fun _ => binaryVector w (· ^^^ ·) xs)
  -- Whole-vector equality, complement, reinterpretation and constants at supported widths.
  | .vector (.equalsAll 128), [.v128 a, .v128 b] => some (boolValue (a == b))
  | .vector (.equalsAll 256), [.v256 a, .v256 b] => some (boolValue (a == b))
  | .vector (.equalsAll 512), [.v512 a, .v512 b] => some (boolValue (a == b))
  | .vector (.bnot 128), [.v128 a] => some (.v128 (~~~a))
  | .vector (.bnot 256), [.v256 a] => some (.v256 (~~~a))
  | .vector (.bnot 512), [.v512 a] => some (.v512 (~~~a))
  | .vector (.reinterpret 128), [.v128 a] => some (.v128 a)
  | .vector (.reinterpret 256), [.v256 a] => some (.v256 a)
  | .vector (.zero 128), [] => some (.v128 0#128)
  | .vector (.zero 256), [] => some (.v256 0#256)
  | .vector (.zero 512), [] => some (.v512 0#512)
  | .vector (.ones 128), [] => some (.v128 (~~~0))
  | .vector (.ones 256), [] => some (.v256 (~~~0))
  | .vector (.ones 512), [] => some (.v512 (~~~0))
  -- Creation from scalars and lane extraction.
  | .vector (.create64 128), [.i64 a, .i64 b] => some (.v128 (Vector.pack128 a b))
  | .vector (.create64 256), [.i64 a, .i64 b, .i64 c, .i64 d] =>
    some (.v256 (Vector.pack256 a b c d))
  | .vector (.create64 128), [.i64 a] => some (.v128 (Vector.pack128 a a))
  | .vector (.create64 256), [.i64 a] => some (.v256 (Vector.pack256 a a a a))
  | .vector (.create32 128), [.i32 a0, .i32 a1, .i32 a2, .i32 a3] =>
    some (.v128 (Vector.pack128 (a1 ++ a0) (a3 ++ a2)))
  | .vector (.create32 256), [.i32 a0, .i32 a1, .i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6,
      .i32 a7] =>
    some (.v256 (Vector.pack256 (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6)))
  | .vector (.createScalar32 128), [.i32 a] => some (.v128 (a.zeroExtend 128))
  | .vector (.createScalar32 256), [.i32 a] => some (.v256 (a.zeroExtend 256))
  | .vector (.createScalar64 128), [.i64 a] => some (.v128 (a.zeroExtend 128))
  | .vector (.createScalar64 256), [.i64 a] => some (.v256 (a.zeroExtend 256))
  | .vector (.extract64 128), [.v128 a, .i32 i] =>
    if i.toNat < 2 then some (.i64 (Vector.lane64 a i.toNat)) else none
  | .vector (.extract64 256), [.v256 a, .i32 i] =>
    if i.toNat < 4 then some (.i64 (Vector.lane64 a i.toNat)) else none
  -- Sign masks, horizontal sums and arithmetic shifts.
  | .vector (.extractMSB8 128), [.v128 value] => some (.i32 (Vector.moveMask8 value))
  | .vector (.extractMSB8 256), [.v256 value] => some (.i32 (Vector.moveMask8 value))
  | .vector (.extractMSB64 128), [.v128 a] =>
    some (.i32 ((List.range 2).foldl (fun acc i =>
      acc ||| (BitVec.ofNat 32 (if (Vector.lane64 a i).msb then 1 else 0) <<< i)) 0))
  | .vector (.extractMSB64 256), [.v256 a] => some (.i32 (Vector.moveMask64 a))
  | .vector (.sum64 128), [.v128 a] => some (.i64 (Vector.lane64 a 0 + Vector.lane64 a 1))
  | .vector (.sum64 256), [.v256 a] =>
    some (.i64 (Vector.lane64 a 0 + Vector.lane64 a 1 + Vector.lane64 a 2 + Vector.lane64 a 3))
  | .vector (.ashr64 128), [.v128 a, .i32 i] =>
    some (.v128 (Vector.map128 (fun x => x.sshiftRight (i.toNat % 64)) a))
  | .vector (.ashr64 256), [.v256 a, .i32 i] =>
    some (.v256 (Vector.map256 (fun x => x.sshiftRight (i.toNat % 64)) a))
  -- `CreateScalarUnsafe` leaves the upper lane unspecified; see `evalUnspecifiedIntrinsic`.
  | .vector .createScalarUnsafe64, [.i64 low] => some (.v128Low64 low)
  | .vector (.reinterpret 128), [.v128Low64 low] => some (.v128Low64 low)
  | .vector (.extract64 128), [.v128Low64 low, .i32 index] =>
    if index.toNat == 0 then some (.i64 low) else none
  -- `GetLower` of 64-bit lanes is the lower lane, which a `Vector64<ulong>` holds as one word.
  | .vector .lower64, [.v128 value] => some (.i64 (Vector.lane64 value 0))
  | .vector .lower64, [.v128Low64 low] => some (.i64 low)
  -- Joining two 256-bit vectors.
  | .vector .combine256, [.v256 lower, .v256 upper] => some (.v512 (upper ++ lower))
  -- A Vector64<uint> on the stack packs two unsigned lanes in one word.
  | .advSimd .extractNarrowingLower64, [.v128 value] =>
    some (.i64 (Vector.extractNarrowingLower64 value))
  | .advSimd .multiplyWideningLower32, [.i64 left, .i64 right] =>
    some (.v128 (Vector.multiplyWideningLower32 left right))
  -- ARM AdvSimd and SSE/SSSE3 byte alignment and shuffles.
  | .advSimd .extract64, [.v128 a, .v128 b, i] =>
    let c ← immediate i
    if c.toNat < 2 then some (.v128 (Vector.advExtract64 a b c.toNat)) else none
  | .advSimd .reverseElement8, [.v128 a] => some (.v128 (Vector.reverseElement8 a))
  | .advSimd .zipLow64, [.v128 a, .v128 b] => some (.v128 (Vector.zipLow64 a b))
  | .advSimd .zipHigh64, [.v128 a, .v128 b] => some (.v128 (Vector.zipHigh64 a b))
  | .sse .shiftLeftBytes, [.v128 a, i] =>
    let c ← immediate i
    some (.v128 (Vector.sseShiftLeftBytes a c.toNat))
  | .sse .alignBytes, [.v128 a, .v128 b, i] =>
    let c ← immediate i
    some (.v128 (Vector.ssseAlignBytes a b c.toNat))
  | .sse .shuffleBytes, [.v128 source, .v128 control] =>
    some (.v128 (Vector.shuffleBytes128 source control))
  | .sse .multiplyEven32, [.v128 a, .v128 b] => some (.v128 (Vector.sseMultiplyEven32 a b))
  -- AVX and AVX2.
  | .avx .moveMask64, [.v256 a] => some (.i32 (Vector.moveMask64 a))
  | .avx .moveMask32, [.v256 a] => some (.i32 (Vector.moveMask32 a))
  | .avx .blend32, [.v256 a, .v256 b, i] =>
    let control ← immediate i
    some (.v256 (Vector.blend32 a b control))
  | .avx .testZ64, [.v256 a, .v256 b] => some (boolValue ((a &&& b) == 0#256))
  | .avx2 .band, [.v256 a, .v256 b] => some (.v256 (a &&& b))
  | .avx2 .bor, [.v256 a, .v256 b] => some (.v256 (a ||| b))
  | .avx2 .bxor, [.v256 a, .v256 b] => some (.v256 (a ^^^ b))
  | .avx2 .andNot, [.v256 a, .v256 b] => some (.v256 ((~~~a) &&& b))
  | .avx2 .shl64Count, [.v256 value, .v128Low64 low] =>
    some (.v256 (Vector.shiftLeftCount64 value low))
  | .avx2 .shr64Count, [.v256 value, .v128Low64 low] =>
    some (.v256 (Vector.shiftRightCount64 value low))
  | .avx2 .shl64Count, [.v256 value, .v128 count] =>
    some (.v256 (Vector.shiftLeftCount64 value (Vector.lane64 count 0)))
  | .avx2 .shr64Count, [.v256 value, .v128 count] =>
    some (.v256 (Vector.shiftRightCount64 value (Vector.lane64 count 0)))
  | .avx2 .permute4x64, [.v256 a, i] =>
    let c ← immediate i
    some (.v256 (Vector.permute4x64 a c))
  | .avx2 .blend32, [.v256 a, .v256 b, i] =>
    let c ← immediate i
    some (.v256 (Vector.blend32 a b c))
  | .avx2 .add64, [.v256 a, .v256 b] => some (.v256 (Vector.zip256 (· + ·) a b))
  | .avx2 .eq64, [.v256 a, .v256 b] =>
    some (.v256 (Vector.zip256 (fun x y => Vector.mask64 (x == y)) a b))
  | .avx2 .signedgt64, [.v256 a, .v256 b] =>
    some (.v256 (Vector.zip256 (fun x y => Vector.mask64 (decide (y.toInt < x.toInt))) a b))
  | .avx2 .multiplyEven32, [.v256 a, .v256 b] => some (.v256 (Vector.multiplyEven32 a b))
  | .avx2 .shuffleBytes, [.v256 source, .v256 control] =>
    some (.v256 (Vector.shuffleBytes256 source control))
  | .avx2 .shr64, [.v256 a, i] =>
    let count ← immediate i
    some (.v256 (Vector.map256 (· >>> count.toNat) a))
  | .avx2 .shl64, [.v256 a, i] =>
    let count ← immediate i
    some (.v256 (Vector.map256 (· <<< count.toNat) a))
  -- AVX-512 and AVX-512DQ.
  | .avx512 .ltu512, [.v512 left, .v512 right] =>
    some (.v512 (Vector.zip512 (fun x y => Vector.mask64 (x.ult y)) left right))
  | .avx512 .gtu512, [.v512 left, .v512 right] =>
    some (.v512 (Vector.zip512 (fun x y => Vector.mask64 (y.ult x)) left right))
  | .avx512 .alignRight64, [.v256 a, .v256 b, i] =>
    let c ← immediate i
    some (.v256 (Vector.alignRight64 a b c.toNat))
  | .avx512 .ternaryLogic, [.v256 a, .v256 b, .v256 c, i] =>
    let control ← immediate i
    some (.v256 (Vector.ternaryLogic a b c control))
  | .avx512 .permuteVar4x64x2, [.v256 lower, .v256 indices, .v256 upper] =>
    some (.v256 (Vector.permuteVar4x64x2 lower indices upper))
  | .avx512 .ltu64, [.v256 a, .v256 b] =>
    some (.v256 (Vector.zip256 (fun x y => Vector.mask64 (x.ult y)) a b))
  | .avx512 .gtu64, [.v256 a, .v256 b] =>
    some (.v256 (Vector.zip256 (fun x y => Vector.mask64 (y.ult x)) a b))
  | .avx512 .geu64, [.v256 a, .v256 b] =>
    some (.v256 (Vector.zip256 (fun x y => Vector.mask64 (!x.ult y)) a b))
  | .avx512DQ .moveMask512, [.v512 value] => some (.i32 (Vector.moveMask512 value))
  | .avx512DQ .moveMask64, [.v256 a] => some (.i32 (Vector.moveMask64 a))
  | .avx512DQ .mul64, [.v256 a, .v256 b] => some (.v256 (Vector.multiplyLow64 a b))
  -- Scalar ISA helpers: BMI1, BMI2, ArmBase and X86Base.
  | .bmi1 .bextr32, [.i32 a, start, length] =>
    let s ← immediate start
    let l ← immediate length
    some (.i32 (Vector.bextr32 a s.toNat l.toNat))
  | .bmi2 .multiplyHigh64, [.i64 a, .i64 b] => some (.i64 (X86.multiplyNoFlags64 a b))
  | .armBase64 .multiplyHigh64, [.i64 a, .i64 b] => some (.i64 (Arm.multiplyHigh64 a b))
  | .x86Base .divRem64, xs => (X86.divRemValue xs).toOption
  -- AES rounds: x86 AESENC, and ARM64 AESE and AESMC.
  | .aes .encrypt, [.v128 state, .v128 roundKey] =>
    some (.v128 (Vector.aesEncryptRound state roundKey))
  | .armAes .encrypt, [.v128 state, .v128 roundKey] =>
    some (.v128 (Vector.armAesEncrypt state roundKey))
  | .armAes .mixColumns, [.v128 state] => some (.v128 (Vector.aesMixColumns state))
  -- ARM64 SHA3, which like `^` also carries an unspecified upper lane through.
  | .armSha3 sha3, xs => (evalPartialLanes (.armSha3 sha3) xs).orElse fun _ => evalSha3 sha3 xs
  | _, _ => none

/-- The only consumers of unspecified upper lanes; each reads lane 0 alone or, for the lanewise
    operations of `evalPartialLanes`, keeps the upper lane unspecified. Every other operation
    rejects them here rather than relying on its `evalIntrinsic` patterns. -/
def evalUnspecifiedIntrinsic (op : Intrinsic) (args : List Value) : Option Value :=
  match op, args with
  | .vector (.reinterpret 128), [.v128Low64 low] => some (.v128Low64 low)
  | .vector (.extract64 128), [.v128Low64 low, .i32 index] =>
    if index.toNat == 0 then some (.i64 low) else none
  | .vector .lower64, [.v128Low64 low] => some (.i64 low)
  | .avx2 .shl64Count, [.v256 value, .v128Low64 low] =>
    some (.v256 (Vector.shiftLeftCount64 value low))
  | .avx2 .shr64Count, [.v256 value, .v128Low64 low] =>
    some (.v256 (Vector.shiftRightCount64 value low))
  | op, args => evalPartialLanes op args

end CIL
