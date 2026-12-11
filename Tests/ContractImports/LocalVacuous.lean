import CIL.Safety.MethodContract

/-! A contract no input meets, so it holds of every method. The local assumed-contract fixture
    uses it where a gate only has to verify, not to say anything about the method. -/

namespace LocalVacuous
open CIL.Safety

/-- No input meets the precondition, so every method holds this contract. -/
def never : MethodContract Unit where
  args _ := []
  pre _ _ := False
  footprint _ := []
  post _ _ _ _ := True

end LocalVacuous
