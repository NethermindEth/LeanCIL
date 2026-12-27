import CIL.Safety.MethodContract

/-! The production contract shared by the addition proof and its regression witness. -/

open CIL.Safety

/-- The operation returns the wrapping sum and leaves caller storage unchanged. -/
def sumContract : MethodContract (CIL.W64 × CIL.W64) CIL.W64 where
  args input := [.scalar (.i64 input.1), .scalar (.i64 input.2)]
  results value := [.scalar (.i64 value)]
  pre _ _ := True
  footprint _ := []
  post input initial final value := final = initial.enterActivation ∧ value = input.1 + input.2
