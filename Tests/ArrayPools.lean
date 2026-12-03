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
private def memory (choices : List PoolRentChoice) (otherPool : Bool := false)
    (element : CIL.ArrayElement := .unsigned8) : Memory :=
  { Memory.empty with
    allocations := fun identity => if identity == 0 || (otherPool && identity == 1) then
      some ⟨.object ⟨.objectConstructor "Fixture" "Pool", []⟩, ⟨0, 8, []⟩, true, [0]⟩
      else none
    nextIdentity := if otherPool then 2 else 1
    pools := { shared := [(element, 0)], choices } }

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

/-- Reads a byte of a 4 KiB rental. CoreCLR can skip zeroing byte storage at this size. -/
private def readRentedByte (element : CIL.ArrayElement) (contents : PoolContents) :
    ExecutionResult (List (BitVec 8)) := do
  let capacity := 4096
  let choice := { supplied true with length := capacity, contents }
  let (view, rented) ← rentArray (memory [choice] (element := element)) element receiver
    (BitVec.ofNat 32 capacity)
  checkedAt view.reference 1 (view.read rented 0)

/-- Fresh Booleans start false. Fresh bytes and external Booleans keep their supplied bits. -/
theorem allocated_and_external_bytes (bytes : Nat → BitVec 8) :
    readRentedByte .boolean (.allocated bytes) = .ok [0] ∧
    readRentedByte .unsigned8 (.allocated bytes) = .ok [bytes 0] ∧
    readRentedByte .boolean (.supplied bytes) = .ok [bytes 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

#print axioms allocated_and_external_bytes

/-- Reuse preserves independently written Boolean bytes. Clearing resets both to zero. -/
theorem reused_boolean_bytes (firstByte lastByte : BitVec 8) (clear : Bool) :
    (do
      let first := { supplied true with contents := .allocated (fun _ => 0) }
      let again := { first with contents := .reused 0 }
      let (view, rented) ← rentArray (memory [first, again] (element := .boolean)) .boolean
        receiver 1
      let last := view.length - 1
      let withFirst ← checkedAt view.reference 1 (view.write rented 0 [firstByte])
      let written ← checkedAt view.reference 1 (view.write withFirst last [lastByte])
      let returned ← returnArray written .boolean receiver view clear
      let (next, reused) ← rentArray returned .boolean receiver 1
      let firstRead ← checkedAt next.reference 1 (next.read reused 0)
      let lastRead ← checkedAt next.reference 1 (next.read reused last)
      return firstRead ++ lastRead) = .ok (if clear then [0, 0] else [firstByte, lastByte]) := by
  cases clear <;> rfl'

#print axioms reused_boolean_bytes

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

/-- Returning an inner rental preserves the identity of the caller's outstanding rental. -/
theorem outer_obligation_survives :
    (do
      let (_, caller) ← rentArray (memory [supplied true, supplied true]) .unsigned8 receiver 3
      let (inner, borrowed) ← rentArray caller .unsigned8 receiver 3
      let after ← returnArray borrowed .unsigned8 receiver inner false
      return (caller.pools.obligations, after.pools.obligations)) =
      (.ok ([1], [1]) : ExecutionResult (List Nat × List Nat)) := by rfl

#print axioms outer_obligation_survives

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

/-- An impossible request raises a CLR exception before consulting the supplied rent outcome. -/
theorem oversized_request :
    [BitVec.ofNat 32 (maxArrayLength + 1), 0x7fffffff].map (fun minimum =>
      (rentArray (memory []) .unsigned8 receiver minimum).map (fun _ => ())) =
      [.error (.thrown .outOfMemory), .error (.thrown .outOfMemory)] := by rfl

#print axioms oversized_request

/-- A request and outcome exactly at the array-length ceiling admit the complete capacity. -/
theorem maximum_capacity :
    let choice := { supplied false with length := maxArrayLength }
    let minimum := BitVec.ofNat 32 maxArrayLength
    (rentArray (memory [choice]) .unsigned8 receiver minimum).map (fun (view, _) => view.length) =
      .ok maxArrayLength := by rfl

#print axioms maximum_capacity

/-- An impossible capacity for a valid request is a malformed runtime outcome. -/
theorem oversized_outcome :
    let choice := { supplied false with length := maxArrayLength + 1 }
    (rentArray (memory [choice]) .unsigned8 receiver 1).map (fun _ => ()) =
      .error (poolViolation "rent outcome exceeds the maximum array length") := by rfl

#print axioms oversized_outcome

/-- A zero minimum admits only the runtime's empty array, as .NET 11's shared pool returns. -/
theorem zero_length_rent :
    (rentArray (memory [{ supplied true with length := 0 }]) .unsigned8 receiver 0).map
        (fun (view, _) => view.length) = .ok 0 ∧
      (rentArray (memory [supplied true]) .unsigned8 receiver 0).map (fun _ => ()) =
        .error (poolViolation "rent outcome does not fit the requested pool and length") := by
  constructor <;> rfl

#print axioms zero_length_rent

/-- A caller-supplied history may skip rental numbers. A new rental takes a number above all of
    them, so reusing an old rental reads its bytes and leaves the new one available. -/
theorem sparse_history_numbers :
    (do
      let outcomes := [supplied true, supplied true, ⟨0, 16, .reused 1, true⟩]
      let (first, rented) ← rentArray (memory outcomes) .unsigned8 receiver 3
      let written ← checkedAt first.reference 1 (first.write rented 0 [41])
      let returned ← returnArray written .unsigned8 receiver first false
      let history := { returned with pools := { returned.pools with
        leases := returned.pools.leases.map fun lease => { lease with number := 1 } } }
      let (second, rented) ← rentArray history .unsigned8 receiver 3
      let written ← checkedAt second.reference 1 (second.write rented 0 [82])
      let returned ← returnArray written .unsigned8 receiver second false
      let (third, reused) ← rentArray returned .unsigned8 receiver 3
      let read ← checkedAt third.reference 1 (third.read reused 0)
      return (read, reused.pools.leases.map fun lease =>
        (lease.number, lease.returned, lease.reused))) =
      (.ok ([41], [(3, false, false), (2, true, false), (1, true, true)]) :
        ExecutionResult (List (BitVec 8) × List (Nat × Bool × Bool))) := by rfl

#print axioms sparse_history_numbers

end Tests.ArrayPools
