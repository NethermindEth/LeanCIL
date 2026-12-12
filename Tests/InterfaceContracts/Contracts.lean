import CIL.Safety.MethodContract

/-! The contracts a caller of `InterfaceFixture.IReleaseSpec` assumes of every implementation of
    its two getters. Each getter reads its receiver and changes no memory; every call may return
    any value its contract allows, so two calls need not agree. -/

namespace InterfaceFixture.Contracts
open CIL.Safety

/-- `receiver` is a live object, as an interface reference the caller holds must be. -/
def Live (receiver : Reference) (memory : Memory) : Prop :=
  formObject memory (.address receiver) = .ok (.object (.address receiver))

/-- `IsEip155Enabled`: any 32-bit flag, nonzero for true, with memory unchanged. -/
def eip155 : MethodContract Reference CIL.W32 where
  args receiver := [.object (.address receiver)]
  results flag := [.scalar (.i32 flag)]
  pre receiver memory := Live receiver memory
  footprint _ := []
  post _ initial final _ := final = initial

/-- `MaxCodeSize`: a non-negative 32-bit size, with memory unchanged. -/
def maxCodeSize : MethodContract Reference CIL.W32 where
  args receiver := [.object (.address receiver)]
  results size := [.scalar (.i32 size)]
  pre receiver memory := Live receiver memory
  footprint _ := []
  post _ initial final size := final = initial ∧ 0 ≤ size.toInt

end InterfaceFixture.Contracts
