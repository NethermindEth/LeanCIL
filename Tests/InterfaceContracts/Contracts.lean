import CIL.Safety.MethodContract

/-! The contracts a caller of `InterfaceFixture.ILimits` assumes of every implementation of
    its two getters. Each getter reads its receiver and changes no memory. Each slot is one linked
    method, so two calls on the same receiver and memory return the same value. -/

namespace InterfaceFixture.Contracts
open CIL.Safety

/-- `receiver` is a live object, as an interface reference the caller holds must be. -/
def Live (receiver : Reference) (memory : Memory) : Prop :=
  formObject memory (.address receiver) = .ok (.object (.address receiver))

/-- `IsEnabled`: any 32-bit flag, nonzero for true, with memory unchanged. -/
def enabled : MethodContract Reference CIL.W32 where
  args receiver := [.object (.address receiver)]
  results flag := [.scalar (.i32 flag)]
  pre receiver memory := Live receiver memory
  footprint _ := []
  post _ initial final _ := final = initial

/-- `MaxSize`: a non-negative 32-bit size, with memory unchanged. -/
def maxSize : MethodContract Reference CIL.W32 where
  args receiver := [.object (.address receiver)]
  results size := [.scalar (.i32 size)]
  pre receiver memory := Live receiver memory
  footprint _ := []
  post _ initial final size := final = initial ∧ 0 ≤ size.toInt

end InterfaceFixture.Contracts
