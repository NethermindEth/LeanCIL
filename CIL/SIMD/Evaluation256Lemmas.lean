import CIL.SIMD.EvaluationLemmas

/-!
# 256-bit intrinsic evaluation lemmas

`evalIntrinsic` on concrete 256-bit operations, as `rfl` simp lemmas, and bitwise
operations distributed over `pack256` lanes.
-/

open CIL

namespace CIL.Vector

@[simp] theorem intrinsic_add256 (a b : V256) :
    evalIntrinsic (.vector (.add64 256)) [.v256 a, .v256 b] =
      some (.v256 (zip256 (· + ·) a b)) := rfl
@[simp] theorem intrinsic_sub256 (a b : V256) :
    evalIntrinsic (.vector (.sub64 256)) [.v256 a, .v256 b] =
      some (.v256 (zip256 (· - ·) a b)) := rfl
/-- The portable `ulong` product keeps the low 64 bits of each lane product. -/
@[simp] theorem intrinsic_mul256 (a b : V256) :
    evalIntrinsic (.vector (.mul64 256)) [.v256 a, .v256 b] =
      some (.v256 (zip256 (· * ·) a b)) := rfl
#print axioms intrinsic_mul256
@[simp] theorem intrinsic_lt256 (a b : V256) :
    evalIntrinsic (.vector (.ltu64 256)) [.v256 a, .v256 b] =
      some (.v256 (zip256 (fun x y => mask64 (x.ult y)) a b)) := rfl
@[simp] theorem intrinsic_slt256 (a b : V256) :
    evalIntrinsic (.vector (.lt64 256)) [.v256 a, .v256 b] =
      some (.v256 (zip256 (fun x y => mask64 (x.slt y)) a b)) := rfl
@[simp] theorem intrinsic_eq256 (a b : V256) :
    evalIntrinsic (.vector (.eq64 256)) [.v256 a, .v256 b] =
      some (.v256 (zip256 (fun x y => mask64 (x == y)) a b)) := rfl
@[simp] theorem intrinsic_and256 (a b : V256) :
    evalIntrinsic (.vector (.band 256)) [.v256 a, .v256 b] = some (.v256 (a &&& b)) := rfl
@[simp] theorem intrinsic_or256 (a b : V256) :
    evalIntrinsic (.vector (.bor 256)) [.v256 a, .v256 b] = some (.v256 (a ||| b)) := rfl
@[simp] theorem intrinsic_xor256 (a b : V256) :
    evalIntrinsic (.vector (.bxor 256)) [.v256 a, .v256 b] = some (.v256 (a ^^^ b)) := rfl
@[simp] theorem intrinsic_not256 (a : V256) :
    evalIntrinsic (.vector (.bnot 256)) [.v256 a] = some (.v256 (~~~a)) := rfl
@[simp] theorem intrinsic_equal_all256 (a b : V256) :
    evalIntrinsic (.vector (.equalsAll 256)) [.v256 a, .v256 b] =
      some (.i32 (if a == b then 1 else 0)) := rfl
@[simp] theorem intrinsic_extractMSB64_256 (a : V256) :
    evalIntrinsic (.vector (.extractMSB64 256)) [.v256 a] =
      some (.i32 (moveMask64 a)) := rfl
@[simp] theorem intrinsic_sum64_256 (a : V256) :
    evalIntrinsic (.vector (.sum64 256)) [.v256 a] =
      some (.i64 (lane64 a 0 + lane64 a 1 + lane64 a 2 + lane64 a 3)) := rfl
@[simp] theorem intrinsic_extract256 (a : V256) (n : Nat) (hn : n < 4) :
    evalIntrinsic (.vector (.extract64 256)) [.v256 a, .i32 (BitVec.ofNat 32 n)] =
      some (.i64 (lane64 a n)) := by
  have hval := toNat_ofNat32_lt (by decide : 4 ≤ 2 ^ 32) hn
  change (if (BitVec.ofNat 32 n).toNat < 4 then
      some (Value.i64 (lane64 a (BitVec.ofNat 32 n).toNat))
    else none) = _
  rw [hval]
  simp only [hn, ite_true]
@[simp] theorem intrinsic_reinterpret256 (a : V256) :
    evalIntrinsic (.vector (.reinterpret 256)) [.v256 a] = some (.v256 a) := rfl
@[simp] theorem intrinsic_zero256 :
    evalIntrinsic (.vector (.zero 256)) [] = some (.v256 0#256) := rfl

/-- Vector512.Zero exposes the same literal as a normalized branch condition. -/
@[simp] theorem intrinsic_zero512 :
    evalIntrinsic (.vector (.zero 512)) [] = some (.v512 0#512) := rfl
#print axioms intrinsic_zero512

@[simp] theorem intrinsic_ones256 :
    evalIntrinsic (.vector (.ones 256)) [] = some (.v256 (~~~0)) := rfl
@[simp] theorem intrinsic_permute256 (a : V256) (n : Nat) (hn : n < 256) :
    evalIntrinsic (.avx2 .permute4x64) [.v256 a, .i32 (BitVec.ofNat 32 n)] =
      some (.v256 (permute4x64 a (BitVec.ofNat 8 n))) := by
  unfold evalIntrinsic
  simp only [immediate_ofNat hn, Bind.bind, Option.bind]
@[simp] theorem intrinsic_blend256 (a b : V256) (n : Nat) (hn : n < 256) :
    evalIntrinsic (.avx2 .blend32) [.v256 a, .v256 b, .i32 (BitVec.ofNat 32 n)] =
      some (.v256 (blend32 a b (BitVec.ofNat 8 n))) := by
  unfold evalIntrinsic
  simp only [immediate_ofNat hn, Bind.bind, Option.bind]
@[simp] theorem intrinsic_avx_blend256 (a b : V256) (n : Nat) (hn : n < 256) :
    evalIntrinsic (.avx .blend32) [.v256 a, .v256 b, .i32 (BitVec.ofNat 32 n)] =
      some (.v256 (blend32 a b (BitVec.ofNat 8 n))) := by
  unfold evalIntrinsic
  simp only [immediate_ofNat hn, Bind.bind, Option.bind]
@[simp] theorem intrinsic_align256 (a b : V256) (n : Nat) (hn : n < 256) :
    evalIntrinsic (.avx512 .alignRight64) [.v256 a, .v256 b, .i32 (BitVec.ofNat 32 n)] =
      some (.v256 (alignRight64 a b n)) := by
  unfold evalIntrinsic
  simp only [immediate_ofNat hn, toNat_ofNat8_lt hn, Bind.bind, Option.bind]
@[simp] theorem intrinsic_ternary256 (a b c : V256) (n : Nat) (hn : n < 256) :
    evalIntrinsic (.avx512 .ternaryLogic) [.v256 a, .v256 b, .v256 c, .i32 (BitVec.ofNat 32 n)] =
      some (.v256 (ternaryLogic a b c (BitVec.ofNat 8 n))) := by
  unfold evalIntrinsic
  simp only [immediate_ofNat hn, Bind.bind, Option.bind]
@[simp] theorem intrinsic_ashr256 (a : V256) (n : Nat) (hn : n < 64) :
    evalIntrinsic (.vector (.ashr64 256)) [.v256 a, .i32 (BitVec.ofNat 32 n)] =
      some (.v256 (map256 (fun x => x.sshiftRight n) a)) := by
  have hval := toNat_ofNat32_lt (by decide : 64 ≤ 2 ^ 32) hn
  change some (Value.v256 (map256 (fun x => x.sshiftRight ((BitVec.ofNat 32 n).toNat % 64)) a)) = _
  rw [hval, Nat.mod_eq_of_lt hn]
@[simp] theorem intrinsic_movemask256 (a : V256) :
    evalIntrinsic (.avx .moveMask64) [.v256 a] = some (.i32 (moveMask64 a)) := rfl
@[simp] theorem intrinsic_movemask32_256 (a : V256) :
    evalIntrinsic (.avx .moveMask32) [.v256 a] = some (.i32 (moveMask32 a)) := rfl
@[simp] theorem intrinsic_testz256 (a b : V256) :
    evalIntrinsic (.avx .testZ64) [.v256 a, .v256 b] =
      some (.i32 (if (a &&& b) == 0#256 then 1 else 0)) := rfl
@[simp] theorem intrinsic_avx2_band256 (a b : V256) :
    evalIntrinsic (.avx2 .band) [.v256 a, .v256 b] = some (.v256 (a &&& b)) := rfl
@[simp] theorem intrinsic_avx2_bor256 (a b : V256) :
    evalIntrinsic (.avx2 .bor) [.v256 a, .v256 b] = some (.v256 (a ||| b)) := rfl
@[simp] theorem intrinsic_avx2_bxor256 (a b : V256) :
    evalIntrinsic (.avx2 .bxor) [.v256 a, .v256 b] = some (.v256 (a ^^^ b)) := rfl
@[simp] theorem intrinsic_avx2_andNot256 (a b : V256) :
    evalIntrinsic (.avx2 .andNot) [.v256 a, .v256 b] = some (.v256 ((~~~a) &&& b)) := rfl
@[simp] theorem intrinsic_avx2_add256 (a b : V256) :
    evalIntrinsic (.avx2 .add64) [.v256 a, .v256 b] = some (.v256 (zip256 (· + ·) a b)) := rfl
@[simp] theorem intrinsic_avx2_eq256 (a b : V256) :
    evalIntrinsic (.avx2 .eq64) [.v256 a, .v256 b] =
      some (.v256 (zip256 (fun x y => mask64 (x == y)) a b)) := rfl
@[simp] theorem intrinsic_avx2_signedgt256 (a b : V256) :
    evalIntrinsic (.avx2 .signedgt64) [.v256 a, .v256 b] =
      some (.v256 (zip256 (fun x y => mask64 (decide (y.toInt < x.toInt))) a b)) := rfl
@[simp] theorem intrinsic_avx2_shl64Count_low (a : V256) (low : W64) :
    evalIntrinsic (.avx2 .shl64Count) [.v256 a, .v128Low64 low] =
      some (.v256 (shiftLeftCount64 a low)) := rfl
@[simp] theorem intrinsic_avx2_shr64Count_low (a : V256) (low : W64) :
    evalIntrinsic (.avx2 .shr64Count) [.v256 a, .v128Low64 low] =
      some (.v256 (shiftRightCount64 a low)) := rfl
@[simp] theorem intrinsic_avx2_shl64Count (a : V256) (count : V128) :
    evalIntrinsic (.avx2 .shl64Count) [.v256 a, .v128 count] =
      some (.v256 (shiftLeftCount64 a (lane64 count 0))) := rfl
@[simp] theorem intrinsic_avx2_shr64Count (a : V256) (count : V128) :
    evalIntrinsic (.avx2 .shr64Count) [.v256 a, .v128 count] =
      some (.v256 (shiftRightCount64 a (lane64 count 0))) := rfl
@[simp] theorem intrinsic_avx2_shl64 (a : V256) (n : Nat) (hn : n < 256) :
    evalIntrinsic (.avx2 .shl64) [.v256 a, .i32 (BitVec.ofNat 32 n)] =
      some (.v256 (map256 (· <<< n) a)) := by
  unfold evalIntrinsic
  simp only [immediate_ofNat hn, toNat_ofNat8_lt hn, Bind.bind, Option.bind]
@[simp] theorem intrinsic_avx2_shr64 (a : V256) (n : Nat) (hn : n < 256) :
    evalIntrinsic (.avx2 .shr64) [.v256 a, .i32 (BitVec.ofNat 32 n)] =
      some (.v256 (map256 (· >>> n) a)) := by
  unfold evalIntrinsic
  simp only [immediate_ofNat hn, toNat_ofNat8_lt hn, Bind.bind, Option.bind]
@[simp] theorem intrinsic_avx2_multiplyEven32 (a b : V256) :
    evalIntrinsic (.avx2 .multiplyEven32) [.v256 a, .v256 b] =
      some (.v256 (multiplyEven32 a b)) := rfl
@[simp] theorem intrinsic_avx2_shuffleBytes256 (source control : V256) :
    evalIntrinsic (.avx2 .shuffleBytes) [.v256 source, .v256 control] =
      some (.v256 (shuffleBytes256 source control)) := rfl
@[simp] theorem intrinsic_avx512_ltu64 (a b : V256) :
    evalIntrinsic (.avx512 .ltu64) [.v256 a, .v256 b] =
      some (.v256 (zip256 (fun x y => mask64 (x.ult y)) a b)) := rfl
@[simp] theorem intrinsic_avx512_gtu64 (a b : V256) :
    evalIntrinsic (.avx512 .gtu64) [.v256 a, .v256 b] =
      some (.v256 (zip256 (fun x y => mask64 (y.ult x)) a b)) := rfl
@[simp] theorem intrinsic_avx512_geu64 (a b : V256) :
    evalIntrinsic (.avx512 .geu64) [.v256 a, .v256 b] =
      some (.v256 (zip256 (fun x y => mask64 (!x.ult y)) a b)) := rfl
@[simp] theorem intrinsic_avx512_ltu512 (a b : V512) :
    evalIntrinsic (.avx512 .ltu512) [.v512 a, .v512 b] =
      some (.v512 (zip512 (fun x y => mask64 (x.ult y)) a b)) := rfl
@[simp] theorem intrinsic_avx512_gtu512 (a b : V512) :
    evalIntrinsic (.avx512 .gtu512) [.v512 a, .v512 b] =
      some (.v512 (zip512 (fun x y => mask64 (y.ult x)) a b)) := rfl
@[simp] theorem intrinsic_avx512_permuteVar256 (lower indices upper : V256) :
    evalIntrinsic (.avx512 .permuteVar4x64x2) [.v256 lower, .v256 indices, .v256 upper] =
      some (.v256 (permuteVar4x64x2 lower indices upper)) := rfl
@[simp] theorem intrinsic_avx512dq_movemask64 (a : V256) :
    evalIntrinsic (.avx512DQ .moveMask64) [.v256 a] = some (.i32 (moveMask64 a)) := rfl
@[simp] theorem intrinsic_avx512dq_movemask512 (a : V512) :
    evalIntrinsic (.avx512DQ .moveMask512) [.v512 a] = some (.i32 (moveMask512 a)) := rfl
@[simp] theorem intrinsic_avx512dq_mul64 (a b : V256) :
    evalIntrinsic (.avx512DQ .mul64) [.v256 a, .v256 b] =
      some (.v256 (multiplyLow64 a b)) := rfl

#print axioms intrinsic_extract256
#print axioms intrinsic_permute256
#print axioms intrinsic_blend256
#print axioms intrinsic_avx_blend256
#print axioms intrinsic_align256
#print axioms intrinsic_ternary256
#print axioms intrinsic_ashr256
#print axioms intrinsic_avx2_shl64
#print axioms intrinsic_avx2_shr64

private theorem append_eq {a b c d : V128} (h : a = b) (k : c = d) :
    a ++ c = b ++ d := by
  cases h
  cases k
  rfl

theorem pack256_and (a0 a1 a2 a3 b0 b1 b2 b3 : W64) :
    pack256 a0 a1 a2 a3 &&& pack256 b0 b1 b2 b3 =
      pack256 (a0 &&& b0) (a1 &&& b1) (a2 &&& b2) (a3 &&& b3) := by
  unfold pack256
  exact (@BitVec.and_append 128 128 (a3 ++ a2) (b3 ++ b2) (a1 ++ a0) (b1 ++ b0)).trans
    (append_eq BitVec.and_append BitVec.and_append)

theorem pack256_or (a0 a1 a2 a3 b0 b1 b2 b3 : W64) :
    pack256 a0 a1 a2 a3 ||| pack256 b0 b1 b2 b3 =
      pack256 (a0 ||| b0) (a1 ||| b1) (a2 ||| b2) (a3 ||| b3) := by
  unfold pack256
  exact (@BitVec.or_append 128 128 (a3 ++ a2) (b3 ++ b2) (a1 ++ a0) (b1 ++ b0)).trans
    (append_eq BitVec.or_append BitVec.or_append)

theorem pack256_not (a0 a1 a2 a3 : W64) :
    ~~~(pack256 a0 a1 a2 a3) = pack256 (~~~a0) (~~~a1) (~~~a2) (~~~a3) := by
  unfold pack256
  exact (@BitVec.not_append 128 128 (a3 ++ a2) (a1 ++ a0)).trans
    (append_eq BitVec.not_append BitVec.not_append)

theorem pack256_xor (a0 a1 a2 a3 b0 b1 b2 b3 : W64) :
    pack256 a0 a1 a2 a3 ^^^ pack256 b0 b1 b2 b3 =
      pack256 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) := by
  unfold pack256
  exact (@BitVec.xor_append 128 128 (a3 ++ a2) (b3 ++ b2) (a1 ++ a0) (b1 ++ b0)).trans
    (append_eq BitVec.xor_append BitVec.xor_append)

end CIL.Vector
