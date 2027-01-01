import CIL.Safety.StepAttribute

/-!
# One side of the order-dependent pairs of `Tests.ImportOrder`

These rules and the ones in `Tests.ImportOrder.Right` match the same terms, and neither module
imports the other. `Tests.ImportOrder` checks which of the pairs it reports.
-/

namespace Tests.ImportOrder.Left

/-- Rewrites a term that `Right.predecessor` rewrites at the same priority. -/
@[simp, cil_step] theorem predecessor : Nat.pred 0 = 0 := rfl
#print axioms predecessor

/-- Rewrites a term that `Right.successor` rewrites at a lower priority. -/
@[cil_step] theorem successor : Nat.succ 0 = 1 := rfl
#print axioms successor

attribute [cil_step] Nat.zero_add

/-- The element `default` names if this instance is tried before `Right.element`. -/
instance element : Inhabited (Fin 3) := ⟨0⟩

/-- Visits a term that `Right.visit` visits. -/
simproc_decl visit (Nat.pred _) := fun _ => return .continue

attribute [cil_step] visit

end Tests.ImportOrder.Left
