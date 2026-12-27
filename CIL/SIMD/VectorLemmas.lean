import CIL.SIMD.AdvSimd
import CIL.SIMD.SSE
import CIL.SIMD.AVX2
import CIL.SIMD.AVX512
import CIL.SIMD.BMI1

/-!
# Vector lane lemmas

Lane projections of `pack128` and `pack256`, and the identities stepping proofs use to
reduce ISA intrinsics on packed lanes to scalar results: lane carries across halves, sign
masks, and the `ternaryLogic` tables of a full adder's carry and a subtractor's borrow.
-/

namespace CIL.Vector

@[simp] theorem lane128_0 (a b : W64) : lane64 (pack128 a b) 0 = a := by
  simp only [lane64, pack128]
  ext i hi
  simp only [BitVec.getElem_extractLsb']
  grind

@[simp] theorem lane128_1 (a b : W64) : lane64 (pack128 a b) 1 = b := by
  simp only [lane64, pack128]
  ext i hi
  simp only [BitVec.getElem_extractLsb']
  grind

@[simp] theorem lane256_0 (a b c d : W64) : lane64 (pack256 a b c d) 0 = a := by
  simp only [lane64, pack256]
  ext i hi
  simp only [BitVec.getElem_extractLsb']
  grind

@[simp] theorem lane256_1 (a b c d : W64) : lane64 (pack256 a b c d) 1 = b := by
  simp only [lane64, pack256]
  ext i hi
  simp only [BitVec.getElem_extractLsb']
  grind

@[simp] theorem lane256_2 (a b c d : W64) : lane64 (pack256 a b c d) 2 = c := by
  simp only [lane64, pack256]
  ext i hi
  simp only [BitVec.getElem_extractLsb']
  grind

@[simp] theorem lane256_3 (a b c d : W64) : lane64 (pack256 a b c d) 3 = d := by
  simp only [lane64, pack256]
  ext i hi
  simp only [BitVec.getElem_extractLsb']
  grind

theorem pack128_lanes (x : V128) : pack128 (lane64 x 0) (lane64 x 1) = x := by
  simp only [lane64, pack128]
  ext i hi
  grind

theorem pack256_lanes (x : V256) :
    pack256 (lane64 x 0) (lane64 x 1) (lane64 x 2) (lane64 x 3) = x := by
  unfold lane64 pack256
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_append_extractLsb'

/-- `pack128` in left-nested append order (high lane first). -/
theorem pack128_eq_append (a0 a1 : W64) : pack128 a0 a1 = a1 ++ a0 := rfl

/-- `pack256` rewritten to the left-nested append order `a3 ++ a2 ++ a1 ++ a0`. -/
theorem pack256_eq_append (a0 a1 a2 a3 : W64) :
    pack256 a0 a1 a2 a3 = a3 ++ a2 ++ a1 ++ a0 := by
  simpa [pack256, pack128] using
    (BitVec.append_assoc (x₁ := a3 ++ a2) (x₂ := a1) (x₃ := a0)).symm

#print axioms pack128_eq_append
#print axioms pack256_eq_append

@[simp] theorem adv_incoming (a b c d : W64) :
    advExtract64 (pack128 a b) (pack128 c d) 1 = pack128 b c := by
  simp only [advExtract64, pack128]
  ext i hi
  simp only [BitVec.getElem_extractLsb']
  grind

@[simp] theorem sse_incoming_low (a b : W64) :
    sseShiftLeftBytes (pack128 a b) 8 = pack128 0 a := by
  simp only [sseShiftLeftBytes, pack128]
  ext i hi
  simp only [BitVec.getElem_shiftLeft]
  grind

@[simp] theorem avx512_incoming (a b c d : W64) :
    alignRight64 (pack256 a b c d) 0#256 3 = pack256 0 a b c := by
  simp only [alignRight64, pack256]
  ext i hi
  simp only [BitVec.getElem_extractLsb']
  grind

@[simp] theorem avx2_permute_incoming (a b c d : W64) :
    permute4x64 (pack256 a b c d) 0x90#8 = pack256 a a b c := by
  simp [permute4x64]

/-- Control `0x1B` reverses the four lanes. -/
theorem permute4x64_reverse (a0 a1 a2 a3 : W64) :
    permute4x64 (pack256 a0 a1 a2 a3) (BitVec.ofNat 8 0x1B) = pack256 a3 a2 a1 a0 := by
  simp [permute4x64]
#print axioms permute4x64_reverse

@[simp] theorem avx2_blend_incoming (a b c d : W64) :
    blend32 (pack256 a b c d) 0#256 3#8 = pack256 0 b c d := by
  simp only [blend32, lane32]
  dsimp
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  have high : (pack256 a b c d).extractLsb' 128 128 = pack128 c d :=
    BitVec.extractLsb'_append_eq_left
  have mid : (pack256 a b c d).extractLsb' 64 64 = b := lane256_1 a b c d
  rw [high, mid]
  rfl

/-- An arithmetic shift right by 63 broadcasts the sign bit to the whole lane. -/
theorem arithmetic_sign_mask (a : W64) :
    a.sshiftRight 63 = mask64 a.msb := by
  change a.sshiftRight 63 = if a.msb then BitVec.allOnes 64 else 0
  ext i hi
  cases h : a.msb <;>
    simp only [h, Bool.false_eq_true, ite_false, ite_true,
      BitVec.getElem_sshiftRight, BitVec.getElem_allOnes]
  all_goals split <;> simp_all [BitVec.msb, BitVec.getMsbD]
  all_goals grind

/-- Truth table `0xD4` is the carry out of `a + b` given the complement `r` of the carry in. -/
theorem ternary_add (a b r : BitVec n) :
    ternaryLogic a b r 0xD4#8 = (a &&& b) ||| ((~~~r) &&& (a ||| b)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [ternaryLogic, List.range_succ, List.foldl_cons, List.foldl_nil,
    Nat.testBit_eq_decide_div_mod_eq, hi]
  generalize ha : a[i] = aa
  generalize hb : b[i] = bb
  generalize hr : r[i] = rr
  cases aa <;> cases bb <;> cases rr <;> decide

/-- Truth table `0x8E` is the borrow out of `a - b` given borrow in `r`. -/
theorem ternary_subtract (a b r : BitVec n) :
    ternaryLogic a b r 0x8E#8 = ((~~~a) &&& b) ||| ((~~~(a ^^^ b)) &&& r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [ternaryLogic, List.range_succ, List.foldl_cons, List.foldl_nil,
    Nat.testBit_eq_decide_div_mod_eq, hi]
  generalize ha : a[i] = aa
  generalize hb : b[i] = bb
  generalize hr : r[i] = rr
  cases aa <;> cases bb <;> cases rr <;> decide

end CIL.Vector
