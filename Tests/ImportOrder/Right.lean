import CIL.Safety.StepAttribute

/-!
# The other side of the order-dependent pairs of `Tests.ImportOrder`

See `Tests.ImportOrder.Left`.
-/

namespace Tests.ImportOrder.Right

/-- Rewrites a term that `Left.predecessor` rewrites at the same priority. -/
@[simp, cil_step] theorem predecessor : Nat.pred 0 = 0 := rfl
#print axioms predecessor

/-- Its priority places this rule after `Left.successor` in every import order. -/
@[cil_step low] theorem successor : Nat.succ 0 = 1 := rfl
#print axioms successor

attribute [cil_step low] Nat.zero_add

/-- The element `default` names if this instance is tried before `Left.element`. -/
instance element : Inhabited (Fin 3) := ⟨1⟩

/-- Visits a term that `Left.visit` visits. -/
simproc_decl visit (Nat.pred _) := fun _ => return .continue

attribute [cil_step] visit

end Tests.ImportOrder.Right
