import CIL.Extraction.ListModels
import CIL.Safety.Collections

/-! Checked list operations under repeated appends and repeated writes to one live instance. -/

namespace Tests.CollectionScaling

open CIL.Safety

/-- Physical nodes in the retained index, including any needed to reach a sparse key. -/
private def nodes {α : Type} : CollectionIndex α → Nat
  | .empty => 0
  | .node _ odd even => 1 + nodes odd + nodes even

/-- The maximum number of nodes a lookup may visit, including reads that allocate nothing. -/
private def depth {α : Type} : CollectionIndex α → Nat
  | .empty => 0
  | .node _ odd even => max (depth odd) (depth even) + 1

/-- A list of four-byte unsigned integers. -/
private def owner : CIL.Extraction.TypeExpr :=
  .apply CIL.Extraction.listHead (.primitive .uint32)

/-- Read one element through the model's bounds and receiver checks. -/
private def reads (memory : Memory) (receiver : Value) (index expected : Nat) : Bool :=
  match listInstruction .get owner .unsigned32
      [.scalar (.i32 (BitVec.ofNat 32 index)), receiver] memory with
  | .ok (_, [.scalar (.i32 result)]) => result.toNat == expected
  | _ => false

/-- Reverse reads see each replacement and the original elements in the retained snapshot. -/
private def growing (overwrite : Bool) (count : Nat) : Bool := Id.run do
  let .ok (reference, initial) := createList owner .unsigned32 .empty | return false
  let receiver := Value.object (.address reference)
  let mut memory := initial
  for index in [:count] do
    let value := Value.scalar (.i32 (BitVec.ofNat 32 index))
    let .ok (after, []) := listInstruction .add owner .unsigned32 [value, receiver] memory
      | return false
    memory := after
  let appended := memory
  if overwrite then
    for index in [:count] do
      let value := Value.scalar (.i32 (BitVec.ofNat 32 (count + index)))
      let position := Value.scalar (.i32 (BitVec.ofNat 32 index))
      let .ok (after, []) := listInstruction .set owner .unsigned32
        [value, position, receiver] memory | return false
      memory := after
  for index in [:count] do
    let position := count - 1 - index
    let expected := if overwrite then count + position else position
    unless reads memory receiver position expected do return false
    if overwrite then
      unless reads appended receiver position position do return false
  let some (.list _ items) := memory.collections reference.allocation | return false
  return nodes memory.collectionTable == 1 && items.length == count &&
    nodes items.entries == count && decide (depth items.entries ≤ count.log2 + 1)

/-- Two live lists can have distant identities. Overwrites keep the first list accessible and
    retain only the path from its root to the second list. -/
private def repeated (secondIdentity count : Nat) : Bool := Id.run do
  let .ok (first, allocated) := createList owner .unsigned32 .empty | return false
  let later := { allocated with nextIdentity := secondIdentity }
  let .ok (second, both) := createList owner .unsigned32 later | return false
  let older := Value.object (.address first)
  let newer := Value.object (.address second)
  let mut memory := both
  for receiver in [older, newer] do
    let .ok (after, []) := listInstruction .add owner .unsigned32 [.scalar (.i32 7), receiver]
      memory | return false
    memory := after
  for index in [:count] do
    let value := Value.scalar (.i32 (BitVec.ofNat 32 index))
    let .ok (after, []) := listInstruction .set owner .unsigned32
      [value, .scalar (.i32 0), newer] memory | return false
    memory := after
    unless reads memory older 0 7 && reads memory newer 0 index do return false
  let some (.list _ items) := memory.collections second.allocation | return false
  if secondIdentity > 1 then
    unless (memory.collections (secondIdentity / 2)).isNone do return false
  return nodes memory.collectionTable == (secondIdentity + 1).log2 + 1 &&
    items.length == 1 && nodes items.entries == 1

/-- All three workloads also reduce in the kernel. -/
theorem small_lists :
    growing false 3 = true ∧ growing true 3 = true ∧ repeated 1 3 = true := by decide +kernel
#print axioms small_lists

/-- Four times as many list operations permit logarithmic lookup overhead at growing sizes. -/
private def measure (label : String) (work : Nat → Bool) (limit : Nat) : IO Unit := do
  let mut previous := 0
  for count in [64, 256, 1024] do
    let start ← IO.getNumHeartbeats
    unless work count do throw (IO.userError s!"{label} failed at {count}")
    let cost := (← IO.getNumHeartbeats) - start
    IO.println s!"{label} at {count}: {cost} runtime heartbeats"
    if cost == 0 || (previous != 0 && cost > previous * limit) then
      throw (IO.userError s!"{label} work grew from {previous} to {cost} at {count}")
    previous := cost

#eval measure "List append and read" (growing false) 8
#eval measure "List overwrite and read" (growing true) 8
#eval measure "List replacement and second receiver" (repeated 1) 5
#eval measure "List replacement with sparse identities" (repeated (2 ^ 16)) 5

end Tests.CollectionScaling
