import Extracted

/-!
# BigMul(long, long) contract

`Math.BigMul(long, long)` returns the exact signed product as an `Int128`: the result is never
wrapped.
-/

namespace ExampleProof
open CIL.Safety

/-- The call returns `left * right` as an `Int128`, and its signed reading is the `Int` product. -/
theorem correctness (left right : CIL.W64) :
    (invoke Extracted.program 8 0 [.scalar (.i64 left), .scalar (.i64 right)] Memory.empty).map
        Prod.snd = .ok [.scalar (.v128 (BitVec.ofInt 128 (left.toInt * right.toInt)))] ∧
    (BitVec.ofInt 128 (left.toInt * right.toInt)).toInt = left.toInt * right.toInt := by
  refine ⟨rfl, ?_⟩
  have bounded (word : CIL.W64) : word.toInt.natAbs ≤ 2 ^ 63 := by
    have := BitVec.toInt_lt (x := word)
    have := BitVec.le_toInt (x := word)
    simp only [Nat.reduceSub] at *
    omega
  have magnitude : (left.toInt * right.toInt).natAbs ≤ 2 ^ 126 := by
    rw [Int.natAbs_mul]
    exact Nat.le_trans (Nat.mul_le_mul (bounded left) (bounded right)) (by decide)
  rw [BitVec.toInt_ofInt, Int.bmod_eq_emod]
  split <;> omega

#print axioms correctness
end ExampleProof
