import CIL.SIMD.VectorLemmas
import CIL.SIMD.Intrinsics

/-!
# 128-bit intrinsic evaluation lemmas

`evalIntrinsic` on concrete 128-bit operations and the BMI1 flag extraction, as `rfl` simp
lemmas. Stepping proofs rewrite with these instead of unfolding `evalIntrinsic`.
-/

open CIL

namespace CIL.Vector

/-- A small natural number survives `BitVec.ofNat 32` unchanged. -/
theorem toNat_ofNat32_lt {n k : Nat} (hk : k ≤ 2 ^ 32) (hn : n < k) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn hk)

/-- Any immediate literal under 256 decodes cleanly through `CIL.immediate`. -/
theorem immediate_ofNat {n : Nat} (hn : n < 256) :
    CIL.immediate (.i32 (BitVec.ofNat 32 n)) = some (OfNat.ofNat n : BitVec 8) := by
  have hlt : (BitVec.ofNat 32 n).toNat < 256 := by
    rw [toNat_ofNat32_lt (by decide : 256 ≤ 2 ^ 32) hn]; exact hn
  have htrunc : (BitVec.ofNat 32 n).setWidth 8 = (OfNat.ofNat n : BitVec 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (by decide : 256 ≤ 2 ^ 32))]
  unfold CIL.immediate
  simp only [hlt, ite_true, htrunc]

/-- The numeric value of an 8-bit immediate literal under 256 equals `n`. -/
theorem toNat_ofNat8_lt {n : Nat} (hn : n < 256) :
    (OfNat.ofNat n : BitVec 8).toNat = n := by
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] using Nat.mod_eq_of_lt hn

#print axioms toNat_ofNat32_lt
#print axioms immediate_ofNat
#print axioms toNat_ofNat8_lt

@[simp] theorem intrinsic_create128 (a b : W64) :
    evalIntrinsic (.vector (.create64 128)) [.i64 a, .i64 b] =
      some (.v128 (pack128 a b)) := rfl
@[simp] theorem intrinsic_create128_broadcast (a : W64) :
    evalIntrinsic (.vector (.create64 128)) [.i64 a] =
      some (.v128 (pack128 a a)) := rfl
@[simp] theorem intrinsic_create256 (a b c d : W64) :
    evalIntrinsic (.vector (.create64 256)) [.i64 a, .i64 b, .i64 c, .i64 d] =
      some (.v256 (pack256 a b c d)) := rfl
@[simp] theorem intrinsic_create256_broadcast (a : W64) :
    evalIntrinsic (.vector (.create64 256)) [.i64 a] =
      some (.v256 (pack256 a a a a)) := rfl
@[simp] theorem intrinsic_createScalar64_128 (a : W64) :
    evalIntrinsic (.vector (.createScalar64 128)) [.i64 a] =
      some (.v128 (a.zeroExtend 128)) := rfl
@[simp] theorem intrinsic_createScalar64_256 (a : W64) :
    evalIntrinsic (.vector (.createScalar64 256)) [.i64 a] =
      some (.v256 (a.zeroExtend 256)) := rfl

@[simp] theorem intrinsic_bextr32 (a : W32) (s l : Nat) (hs : s < 256) (hl : l < 256) :
    evalIntrinsic (.bmi1 .bextr32)
      [.i32 a, .i32 (BitVec.ofNat 32 s), .i32 (BitVec.ofNat 32 l)] =
      some (.i32 (bextr32 a s l)) := by
  unfold evalIntrinsic
  simp only [immediate_ofNat hs, immediate_ofNat hl, toNat_ofNat8_lt hs, toNat_ofNat8_lt hl,
    Bind.bind, Option.bind]

@[simp] theorem intrinsic_sub128 (a b : V128) :
    evalIntrinsic (.vector (.sub64 128)) [.v128 a, .v128 b] =
      some (.v128 (zip128 (· - ·) a b)) := rfl
@[simp] theorem intrinsic_add128 (a b : V128) :
    evalIntrinsic (.vector (.add64 128)) [.v128 a, .v128 b] =
      some (.v128 (zip128 (· + ·) a b)) := rfl
/-- The portable `ulong` product keeps the low 64 bits of each lane product. -/
@[simp] theorem intrinsic_mul128 (a b : V128) :
    evalIntrinsic (.vector (.mul64 128)) [.v128 a, .v128 b] =
      some (.v128 (zip128 (· * ·) a b)) := rfl
#print axioms intrinsic_mul128
@[simp] theorem intrinsic_lt128 (a b : V128) :
    evalIntrinsic (.vector (.ltu64 128)) [.v128 a, .v128 b] =
      some (.v128 (zip128 (fun x y => mask64 (x.ult y)) a b)) := rfl
@[simp] theorem intrinsic_slt128 (a b : V128) :
    evalIntrinsic (.vector (.lt64 128)) [.v128 a, .v128 b] =
      some (.v128 (zip128 (fun x y => mask64 (x.slt y)) a b)) := rfl
@[simp] theorem intrinsic_eq128 (a b : V128) :
    evalIntrinsic (.vector (.eq64 128)) [.v128 a, .v128 b] =
      some (.v128 (zip128 (fun x y => mask64 (x == y)) a b)) := rfl
@[simp] theorem intrinsic_and128 (a b : V128) :
    evalIntrinsic (.vector (.band 128)) [.v128 a, .v128 b] = some (.v128 (a &&& b)) := rfl
@[simp] theorem intrinsic_or128 (a b : V128) :
    evalIntrinsic (.vector (.bor 128)) [.v128 a, .v128 b] = some (.v128 (a ||| b)) := rfl
@[simp] theorem intrinsic_xor128 (a b : V128) :
    evalIntrinsic (.vector (.bxor 128)) [.v128 a, .v128 b] = some (.v128 (a ^^^ b)) := rfl
@[simp] theorem intrinsic_not128 (a : V128) :
    evalIntrinsic (.vector (.bnot 128)) [.v128 a] = some (.v128 (~~~a)) := rfl
@[simp] theorem intrinsic_zero128 :
    evalIntrinsic (.vector (.zero 128)) [] = some (.v128 0) := rfl
@[simp] theorem intrinsic_ones128 :
    evalIntrinsic (.vector (.ones 128)) [] = some (.v128 (~~~0)) := rfl
#print axioms intrinsic_ones128
@[simp] theorem intrinsic_equal_all128 (a b : V128) :
    evalIntrinsic (.vector (.equalsAll 128)) [.v128 a, .v128 b] =
      some (.i32 (if a == b then 1 else 0)) := rfl
@[simp] theorem intrinsic_extractMSB64_128 (a : V128) :
    evalIntrinsic (.vector (.extractMSB64 128)) [.v128 a] =
      some (.i32 ((List.range 2).foldl (fun acc i =>
        acc ||| (BitVec.ofNat 32 (if (lane64 a i).msb then 1 else 0) <<< i)) 0)) := rfl
@[simp] theorem intrinsic_sum64_128 (a : V128) :
    evalIntrinsic (.vector (.sum64 128)) [.v128 a] =
      some (.i64 (lane64 a 0 + lane64 a 1)) := rfl
@[simp] theorem intrinsic_ashr128 (a : V128) (n : Nat) (hn : n < 64) :
    evalIntrinsic (.vector (.ashr64 128)) [.v128 a, .i32 (BitVec.ofNat 32 n)] =
      some (.v128 (map128 (fun x => x.sshiftRight n) a)) := by
  have hval := toNat_ofNat32_lt (by decide : 64 ≤ 2 ^ 32) hn
  change some (Value.v128 (map128 (fun x => x.sshiftRight ((BitVec.ofNat 32 n).toNat % 64)) a)) = _
  rw [hval, Nat.mod_eq_of_lt hn]
@[simp] theorem intrinsic_adv_extract (a b : V128) (n : Nat) (hn : n < 2) :
    evalIntrinsic (.advSimd .extract64) [.v128 a, .v128 b, .i32 (BitVec.ofNat 32 n)] =
      some (.v128 (advExtract64 a b n)) := by
  have h256 : n < 256 := Nat.lt_trans hn (by decide)
  unfold evalIntrinsic
  simp only [immediate_ofNat h256, toNat_ofNat8_lt h256, hn, ite_true, Bind.bind, Option.bind]
@[simp] theorem intrinsic_sse_shift (a : V128) (n : Nat) (hn : n < 256) :
    evalIntrinsic (.sse .shiftLeftBytes) [.v128 a, .i32 (BitVec.ofNat 32 n)] =
      some (.v128 (sseShiftLeftBytes a n)) := by
  unfold evalIntrinsic
  simp only [immediate_ofNat hn, toNat_ofNat8_lt hn, Bind.bind, Option.bind]
@[simp] theorem intrinsic_sse_align (a b : V128) (n : Nat) (hn : n < 256) :
    evalIntrinsic (.sse .alignBytes) [.v128 a, .v128 b, .i32 (BitVec.ofNat 32 n)] =
      some (.v128 (ssseAlignBytes a b n)) := by
  unfold evalIntrinsic
  simp only [immediate_ofNat hn, toNat_ofNat8_lt hn, Bind.bind, Option.bind]
@[simp] theorem intrinsic_reinterpret128 (a : V128) :
    evalIntrinsic (.vector (.reinterpret 128)) [.v128 a] = some (.v128 a) := rfl
@[simp] theorem intrinsic_extract128 (a : V128) (n : Nat) (hn : n < 2) :
    evalIntrinsic (.vector (.extract64 128)) [.v128 a, .i32 (BitVec.ofNat 32 n)] =
      some (.i64 (lane64 a n)) := by
  have hval := toNat_ofNat32_lt (by decide : 2 ≤ 2 ^ 32) hn
  change (if (BitVec.ofNat 32 n).toNat < 2 then
      some (Value.i64 (lane64 a (BitVec.ofNat 32 n).toNat))
    else none) = _
  rw [hval]
  simp only [hn, ite_true]

#print axioms intrinsic_bextr32
#print axioms intrinsic_ashr128
#print axioms intrinsic_adv_extract
#print axioms intrinsic_sse_shift
#print axioms intrinsic_sse_align
#print axioms intrinsic_extract128

@[simp] theorem lane128_zero (i : Nat) : lane64 (BitVec.ofNat 128 0) i = 0 := by
  simp [lane64]

@[simp] theorem adv_incoming_zero (a b : W64) :
    advExtract64 (BitVec.ofNat 128 0) (pack128 a b) 1 = pack128 0 a := by
  change advExtract64 (pack128 0 0) (pack128 a b) 1 = pack128 0 a
  exact adv_incoming 0 0 a b

end CIL.Vector
