import Extracted
import LocalContracts
import CIL.Safety.SymbolicExecution

/-! The callee proof of the local assumed-contract fixture: `AddOne`, whose contract its callers
    in the same assembly assume, meets that contract against its own extraction. -/

namespace LocalAddOneProof
open CIL.Safety

/-- `AddOne(value) => unchecked(value - ulong.MaxValue)` returns its argument plus one. -/
theorem correctness : MethodContract.Holds ImportFixture.addOne Extracted.program 0 := by
  rintro value memory formed
  dsimp only [ImportFixture.addOne, MethodContract.Returns]
  have subtractMax : value - 18446744073709551615#64 = value + 1 := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  refine MethodContract.Holds.intro (c := ImportFixture.addOne) (input := value)
    memory.enterActivation (value + 1) ?execution (Confined.enterActivation _ memory) ?post
  case post => simp only [ImportFixture.addOne, CIL.importedPost]
  case execution =>
    cil_checked_steps [subtractMax]
    all_goals bv_omega

#print axioms correctness

end LocalAddOneProof
