import CIL.Safety.ArrayPoolLemmas
import CIL.Safety.ImmutableMemory
import CIL.Safety.ObjectsKept

/-!
# Array pools preserve unrelated runtime state

Rentals use managed array storage, leaving class instances, literals and static data unchanged.
These facts let pool calls participate in the interpreter's global preservation proofs.
-/

namespace CIL.Safety

/-- Pool operations do not rebind static fields. -/
theorem PoolEffect.registry {before after : Memory} (effect : PoolEffect before after) :
    after.staticBindings = before.staticBindings := by
  cases effect with
  | unchanged | release | probe => rfl
  | rent allocation _ _ _ _ => exact allocation.registry

#print axioms PoolEffect.registry

/-- Pool operations do not rebind string literals. -/
theorem PoolEffect.literals {before after : Memory} (effect : PoolEffect before after) :
    after.literals = before.literals := by
  cases effect with
  | unchanged | release | probe => rfl
  | rent allocation _ _ _ _ =>
    cases allocation with
    | fresh _ _ allocated =>
      unfold allocate at allocated
      repeat' first | cases allocated | split at allocated
      rfl

#print axioms PoolEffect.literals

/-- Rentals allocate primitive arrays and never create or change a class instance. -/
theorem PoolEffect.objectsKept {before after : Memory} (effect : PoolEffect before after) :
    ObjectsKept before after := by
  cases effect with
  | unchanged => exact .refl _
  | release | probe => exact .of_allocations rfl
  | rent allocation _ _ _ _ =>
    cases allocation with
    | fresh _ _ allocated =>
      have kept := allocate_objectsKept (fun _ => StorageKind.noConfusion) allocated
      exact kept

#print axioms PoolEffect.objectsKept

/-- Renting and clearing cannot change immutable static bytes or their readable authority. -/
theorem PoolEffect.immutable {before after : Memory} (effect : PoolEffect before after)
    (formed : before.WellFormed) : PreservesImmutable before after := by
  cases effect with
  | unchanged => exact .refl _
  | rent allocation choice remaining cells choices =>
    intro identity descriptor present immutable
    have old := (formed.allocations identity descriptor present).1
    refine ⟨(allocation.below.allocations identity old).trans present, ?_, ?_⟩
    · intro offset
      simp only [rentedMemory, beq_iff_eq, ite_eq_right (Nat.ne_of_lt old)]
      exact allocation.below.cells identity old offset
    · intro offset
      exact allocation.below.permissions identity old offset false
  | release lease clear descriptor present managed =>
    intro identity immutable found kind
    have other : identity ≠ lease.identity := by
      intro same
      subst identity
      rw [present] at found
      cases found
      rw [managed] at kind
      cases kind
    exact ⟨found, (fun offset => returnedMemory_other before lease clear identity offset other),
      fun offset => returnedMemory_otherAuthority before lease clear false ⟨identity, offset⟩ other⟩
  | probe => exact fun _ _ present _ => ⟨present, fun _ => rfl, fun _ => rfl⟩

#print axioms PoolEffect.immutable

end CIL.Safety
