import Extracted

/-!
# long.CreateTruncating(ulong) contract

`long.CreateTruncating` of a `ulong` keeps the operand's 64 bits and reads them as signed: the
call returns its argument unchanged.
-/

namespace ExampleProof
open CIL.Safety

/-- The call returns the operand's bits unchanged. -/
theorem correctness (value : CIL.W64) :
    (invoke Extracted.program 8 0 [.scalar (.i64 value)] Memory.empty).map Prod.snd =
      .ok [.scalar (.i64 value)] := by
  have run : (invoke Extracted.program 8 0 [.scalar (.i64 value)] Memory.empty).map Prod.snd =
      .ok [.scalar (.i64 (BitVec.ofInt 64 (value.toNat : Int)))] := rfl
  rw [run, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

#print axioms correctness
end ExampleProof
