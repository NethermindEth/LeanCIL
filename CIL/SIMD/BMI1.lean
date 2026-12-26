import CIL.SIMD.Vector

/-!
# BMI1

Bit-field extraction (`BitFieldExtract`).
-/

namespace CIL.Vector

/-- BEXTR: `length` bits of `x` starting at bit `start`, zero-extended; a field running past
    bit 31 is cut off, and a start of 32 or more gives zero. -/
def bextr32 (x : W32) (start length : Nat) : W32 :=
  if start ≥ 32 then 0 else
    (x >>> start) &&& (BitVec.ofNat 32 (2 ^ (min length (32 - start)) - 1))

/-- A one-bit field is a canonical Boolean, including when the start is past the word. -/
theorem bextr32_one_le_one (bits : W32) (start : Nat) :
    (bextr32 bits start 1).toNat ≤ 1 := by
  unfold bextr32
  split
  · decide
  · rw [Nat.min_eq_left (by omega : 1 ≤ 32 - start), BitVec.toNat_and]
    exact Nat.and_le_right (m := 1)
#print axioms bextr32_one_le_one

end CIL.Vector
