import CIL.Safety.ArrayPoolContracts
import CIL.Safety.ReferenceObservations

/-!
# Array-pool protocol regressions

The cases exercise excess capacity, arbitrary old data, conditional clearing and reuse.
Ownership checks distinguish balanced cleanup, leaks and access through returned aliases.
-/

namespace Tests.ArrayPools
open CIL.Safety

/-- Bound shared storage, runtime outcomes and an optional second live pool object. -/
private def memory (choices : List PoolRentChoice) (otherPool : Bool := false) : Memory :=
  { Memory.empty with
    allocations := fun identity => if identity == 0 || (otherPool && identity == 1) then
      some ⟨.object ⟨.objectConstructor "Fixture" "Pool", []⟩, ⟨0, 8, []⟩, true, [0]⟩
      else none
    nextIdentity := if otherPool then 2 else 1
    pools := { shared := [(.unsigned8, 0)], choices } }

/-- The bound pool receiver. -/
private def receiver : ManagedReference := .address ⟨0, 0⟩

/-- A runtime outcome with more capacity than the caller requests and nonzero old bytes. -/
private def supplied (retained : Bool) : PoolRentChoice :=
  ⟨0, 16, .supplied (fun _ => 93), retained⟩

/-- One rental returned according to the caller's clearing request. -/
private def cycle (clear retained : Bool) : ExecutionResult (ArrayView × Memory) := do
  let (view, rented) ← rentArray (memory [supplied retained]) .unsigned8 receiver 3
  let returned ← returnArray rented .unsigned8 receiver view clear
  return (view, returned)

/-- Rent grants the actual capacity and preserves arbitrary old data. -/
theorem rent_capacity_and_contents :
    (do
      let (view, rented) ← rentArray (memory [supplied true]) .unsigned8 receiver 3
      return (view.length, rented.cells 1 15, rented.pools.obligations)) =
      (.ok (16, ⟨93, true⟩, [1]) : ExecutionResult (Nat × Cell × List Nat)) := by
  rfl

#print axioms rent_capacity_and_contents

/-- Clearing retained storage covers excess capacity as well as the requested prefix. -/
theorem clear_retained_capacity :
    (cycle true true).map (fun result =>
      ((List.range 16).map (result.2.cells 1), result.2.pools.obligations)) =
      .ok (List.replicate 16 ⟨0, true⟩, []) := by rfl

#print axioms clear_retained_capacity

/-- A pool may discard returned storage without clearing it. -/
theorem clear_discarded_has_no_erasure_guarantee :
    (cycle true false).map (fun result => result.2.cells 1 15) = .ok ⟨93, true⟩ := by
  rfl

#print axioms clear_discarded_has_no_erasure_guarantee

/-- Returning without clearing preserves bytes but consumes the rental obligation. -/
theorem return_without_clearing :
    (cycle false true).map (fun result => (result.2.cells 1 0, result.2.pools.obligations)) =
      .ok (⟨93, true⟩, []) := by rfl

#print axioms return_without_clearing

/-- The Boolean call argument uses its low byte, including noncanonical nonzero values. -/
theorem return_clear_argument_is_byte_sized :
    ([256, 257, 258, 0xFFFFFF00, 0xFFFFFFFF] : List (BitVec 32)).map (fun clear => do
      let (view, rented) ← rentArray (memory [supplied true]) .unsigned8 receiver 3
      let (returned, _) ← arrayPoolInstruction .release .unsigned8
        [.scalar (.i32 clear), .array view, .object receiver] rented
      return returned.cells 1 15) =
      [.ok ⟨93, true⟩, .ok ⟨0, true⟩, .ok ⟨0, true⟩, .ok ⟨93, true⟩, .ok ⟨0, true⟩] := by
  rfl

#print axioms return_clear_argument_is_byte_sized

/-- Forgetting Return leaves an obligation that a balanced method postcondition rejects. -/
theorem forgotten_return_leaves_obligation :
    (rentArray (memory [supplied true]) .unsigned8 receiver 3).map
      (fun result => result.2.pools.obligations.isEmpty) = .ok false := by rfl

#print axioms forgotten_return_leaves_obligation

/-- Return revokes byte authority for every offset through the old rental. -/
theorem returned_alias_has_no_authority (clear retained : Bool) :
    (cycle clear retained).map (fun result =>
      (permitted result.2 false ⟨1, 0⟩, permitted result.2 true ⟨1, 15⟩)) =
      .ok (false, false) := by cases clear <;> cases retained <;> rfl

#print axioms returned_alias_has_no_authority

/-- Reusing retained storage preserves its clearing result and never restores old authority. -/
theorem reuse_keeps_old_alias_retired :
    (do
      let initial := memory [supplied true, ⟨0, 16, .reused 0, true⟩]
      let (first, rented) ← rentArray initial .unsigned8 receiver 3
      let returned ← returnArray rented .unsigned8 receiver first true
      let (second, reused) ← rentArray returned .unsigned8 receiver 8
      return (second.reference, reused.cells 2 15, permitted reused false ⟨1, 0⟩,
        permitted reused true ⟨2, 15⟩, reused.pools.obligations)) =
      (.ok (.address ⟨2, 0⟩, ⟨0, true⟩, false, true, [2]) :
        ExecutionResult (ManagedReference × Cell × Bool × Bool × List Nat)) := by rfl

#print axioms reuse_keeps_old_alias_retired

/-- A second Return is a protocol violation rather than an invented CLR exception. -/
theorem double_return_rejected :
    (do
      let (view, returned) ← cycle false true
      let _ ← returnArray returned .unsigned8 receiver view false
      return ()) = (.error (poolViolation "rental has already been returned") :
        ExecutionResult Unit) := by rfl

#print axioms double_return_rejected

/-- A rental cannot be returned through a different receiver. -/
theorem wrong_pool_rejected :
    (do
      let (view, rented) ← rentArray (memory [supplied true] true) .unsigned8 receiver 3
      let _ ← returnArray rented .unsigned8 (.address ⟨1, 0⟩) view false
      return ()) = (.error (poolViolation "receiver is not the bound shared pool") :
        ExecutionResult Unit) := by rfl

#print axioms wrong_pool_rejected

/-- Reference identity observations cannot confuse fresh rental tokens with reused addresses. -/
theorem returned_reference_comparison_rejected :
    (do
      let (_, returned) ← cycle false true
      referenceEqual returned (.address ⟨1, 0⟩) (.address ⟨1, 0⟩)) =
      .error (.unsupported "Comparison of a returned rental") := by rfl

#print axioms returned_reference_comparison_rejected

/-- Invalid API arguments preserve the documented exception category. -/
theorem negative_length_and_null_receiver :
    (rentArray (memory []) .unsigned8 receiver (-1)).map (fun _ => ()) =
      .error (.thrown .argumentOutOfRange) ∧
    (rentArray (memory []) .unsigned8 .null 3).map (fun _ => ()) =
      .error (.thrown .nullReference) := by constructor <;> rfl

#print axioms negative_length_and_null_receiver

end Tests.ArrayPools
