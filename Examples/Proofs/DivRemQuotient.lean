import Extracted
import CIL.Safety.SymbolicExecution
import CIL.Safety.TupleDivision

/-!
# X86Base.X64.DivRem quotient contract

`X86Base.X64.DivRem(lower, upper, divisor).Quotient` is the natural quotient of the 128-bit
dividend `upper:lower` when it fits in 64 bits. Otherwise the model makes no claim, because
optimized code can skip a divide error whose result nothing reads.
-/

namespace ExampleProof
open CIL CIL.Safety

/-- The dividend's low and high words and the divisor as stack values. -/
def inputs (lower upper divisor : W64) : List CIL.Safety.Value :=
  [.scalar (.i64 lower), .scalar (.i64 upper), .scalar (.i64 divisor)]

-- Comparing the two fully assembly-qualified tuple arguments needs additional reduction depth.
set_option maxRecDepth 2048 in
/-- `DivRem(lower, upper, divisor).Quotient` is the natural quotient when it fits, and its outcome
    is unsupported otherwise. -/
theorem correctness (lower upper divisor : W64) :
    (upper.toNat < divisor.toNat → ∃ quotient : W64,
      (invoke Extracted.program 8 0 (inputs lower upper divisor) Memory.empty).map Prod.snd =
        .ok [.scalar (.i64 quotient)] ∧
      quotient.toNat = (upper.toNat * 2 ^ 64 + lower.toNat) / divisor.toNat) ∧
    (divisor.toNat ≤ upper.toNat →
      invoke Extracted.program 8 0 (inputs lower upper divisor) Memory.empty =
        .error ⟨0, 3, hardwareDivideError⟩) := by
  refine ⟨fun fits => ?_, fun overflows => ?_⟩
  · obtain ⟨quotient, remainder, evaluated, -, -, exact, -⟩ :=
      divRem_fields (lower := lower) fits [] Memory.empty
    refine ⟨quotient, ?_, exact⟩
    have returned : invoke Extracted.program 8 0 (inputs lower upper divisor) Memory.empty =
        .ok (Memory.empty.enterActivation, [.scalar (.i64 quotient)]) := by
      cil_checked_steps [inputs, evaluated, item1_of_tuple]
    rw [returned]
    rfl
  · cil_checked_steps [inputs, divRem_fault (lower := lower) overflows]

#print axioms correctness
end ExampleProof
