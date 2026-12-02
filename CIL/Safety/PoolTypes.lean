import CIL.ArrayTypes

/-!
# Array-pool rental choices and ownership

Pool results are supplied by the runtime environment, including excess capacity and old contents.
Each rental has a fresh logical identity, even when its physical storage was used before.
-/

namespace CIL.Safety

/-- The origin of the backing array determines which contents the borrower can rely on. -/
inductive PoolContents where
  /-- A pool miss on .NET 11. The allocator supplies bytes only where it may skip zeroing. -/
  | allocated (unspecifiedBytes : Nat → BitVec 8)
  /-- An existing array whose earlier rentals are outside the modeled execution. -/
  | supplied (bytes : Nat → BitVec 8)
  /-- The backing array of a recorded rental retained by this pool. -/
  | reused (number : Nat)

/-- One runtime rent outcome; retention describes what its eventual return will do. -/
structure PoolRentChoice where
  pool : Nat
  length : Nat
  contents : PoolContents
  retainOnReturn : Bool

/-- Ownership of one rental, independent of the managed allocation's physical lifetime. -/
structure PoolLease where
  number : Nat
  identity : Nat
  pool : Nat
  element : CIL.ArrayElement
  length : Nat
  retainOnReturn : Bool
  returned : Bool := false
  reused : Bool := false
  deriving DecidableEq, Repr

/-- Shared-pool bindings, future runtime choices and the history of issued rental obligations. -/
structure PoolState where
  shared : List (CIL.ArrayElement × Nat) := []
  choices : List PoolRentChoice := []
  leases : List PoolLease := []

/-- Rentals whose ownership has not yet been returned to their originating pool. -/
def PoolState.outstanding (state : PoolState) : List PoolLease :=
  state.leases.filter fun lease => !lease.returned

/-- The identity of every outstanding rental, suitable for method cleanup postconditions. -/
def PoolState.obligations (state : PoolState) : List Nat :=
  state.outstanding.map (·.identity)

/-- A returned rental no longer denotes an address the borrower may compare or access. -/
def PoolState.retired (state : PoolState) (identity : Nat) : Bool :=
  state.leases.any fun lease => lease.returned && lease.identity == identity

/-- Every allocation identity retained by pool bindings, future choices or rental history. -/
def PoolState.identities (state : PoolState) : List Nat :=
  state.shared.map Prod.snd ++ state.choices.map (·.pool) ++
    state.leases.flatMap (fun lease => [lease.identity, lease.pool])

/-- Pool metadata refers only to identities already issued by the memory allocator. -/
def PoolState.Bounded (state : PoolState) (limit : Nat) : Prop :=
  ∀ identity ∈ state.identities, identity < limit

/-- Renaming memory changes pool references but preserves rental numbers and runtime outcomes. -/
def PoolState.mapIds (state : PoolState) (mapping : Nat → Nat) : PoolState :=
  { shared := state.shared.map fun binding => (binding.1, mapping binding.2)
    choices := state.choices.map fun choice => { choice with pool := mapping choice.pool }
    leases := state.leases.map fun lease =>
      { lease with identity := mapping lease.identity, pool := mapping lease.pool } }

/-- Identity renaming retains every pool outcome and ownership obligation. -/
theorem PoolState.mapIds_id (state : PoolState) : state.mapIds id = state := by
  cases state
  simp [mapIds]

#print axioms PoolState.mapIds_id

/-- Renamings agreeing on recorded identities give the same pool state. -/
theorem PoolState.mapIds_congr (state : PoolState) (left right : Nat → Nat)
    (same : ∀ identity ∈ state.identities, left identity = right identity) :
    state.mapIds left = state.mapIds right := by
  unfold mapIds
  congr 1
  · apply List.map_congr_left
    intro binding member
    rw [same binding.2 (by
      simp only [identities, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨binding, member, rfl⟩))]
  · apply List.map_congr_left
    intro choice member
    rw [same choice.pool (by
      simp only [identities, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨choice, member, rfl⟩))]
  · apply List.map_congr_left
    intro lease member
    rw [same lease.identity (by simp [identities]; exact Or.inr (Or.inr ⟨lease, member, by simp⟩))]
    rw [same lease.pool (by simp [identities]; exact Or.inr (Or.inr ⟨lease, member, by simp⟩))]

#print axioms PoolState.mapIds_congr

/-- Increasing the allocation watermark retains the bounds of existing pool metadata. -/
theorem PoolState.Bounded.mono {state : PoolState} {before after : Nat}
    (bounded : state.Bounded before) (grows : before ≤ after) : state.Bounded after :=
  fun identity member => Nat.lt_of_lt_of_le (bounded identity member) grows

#print axioms PoolState.Bounded.mono

end CIL.Safety
