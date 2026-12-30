import Extracted
import CIL.Safety.ResumableContracts

/-! A direct external call interpreted by a consumer without a published contract. -/

namespace ExampleProof
open CIL CIL.Safety CIL.Safety.Resumable

/-- Return one more than the input, counting requests at the selected slot. -/
private def addOne : Handler Nat := fun call count =>
  match call.index, call.arguments with
  | 0, [.scalar (.i64 value)] =>
    (count + 1, some (.returned call.memory [.scalar (.i64 (value + 1))]))
  | _, _ => (count, none)

/-- The compiled caller invokes the handler once and returns its result. -/
theorem correctness :
    (match resume addOne 0 (Resumable.invoke Extracted.program Extracted.imports 8 0
      [.scalar (.i64 41)] .empty) with
    | (1, .done (.ok (_, [.scalar (.i64 42)]))) => true
    | _ => false) = true := by decide +kernel
#print axioms correctness

end ExampleProof
