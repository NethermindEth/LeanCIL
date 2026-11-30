import CIL.Safety.Execution

/-! Unsafe vector transfers preserve the checked memory model's access and initialization rules. -/

namespace Tests.VectorUnsafe
open CIL CIL.Safety

/-- A writable allocation with distinct initialized bytes. -/
private def memory : Safety.Memory := {
  allocations := fun identity => if identity == 0 then
    some ⟨.callerStack, ⟨96, 1, []⟩, true, []⟩ else none
  cells := fun _ offset => ⟨BitVec.ofNat 8 offset, true⟩
  views := [⟨0, 0, 96, true, true⟩]
  nextIdentity := 1 }

/-- An offset is in elements, and the full vector must fit after displacement. -/
theorem bounds :
    memoryInstruction (.vectorUnsafe .vector128 8 false true)
      [.scalar (.i64 11), .reference (.address ⟨0, 0⟩)] memory =
      .error (.memory .outsideAllocation (.address ⟨0, 88⟩) 16) ∧
    memoryInstruction (.vectorUnsafe .vector256 8 true true)
      [.scalar (.i64 9), .reference (.address ⟨0, 0⟩), .scalar (.v256 0)] memory =
      .error (.memory .outsideAllocation (.address ⟨0, 72⟩) 32) := ⟨rfl, rfl⟩
#print axioms bounds

/-- A readonly reference cannot store, including after typed displacement. -/
theorem readonly_stores :
    memoryInstruction (.vectorUnsafe .vector256 4 true false)
      [.readOnlyReference (.address ⟨0, 0⟩), .scalar (.v256 0)] memory =
      .error (.memory .unwritable (.address ⟨0, 0⟩) 32) ∧
    memoryInstruction (.vectorUnsafe .vector256 8 true true)
      [.scalar (.i64 1), .readOnlyReference (.address ⟨0, 0⟩), .scalar (.v256 0)] memory =
      .error (.memory .unwritable (.address ⟨0, 8⟩) 32) := ⟨rfl, rfl⟩
#print axioms readonly_stores

/-- A writable reference cannot grant authority absent from the allocation's views. -/
theorem write_authority :
    memoryInstruction (.vectorUnsafe .vector256 8 true false)
      [.reference (.address ⟨0, 0⟩), .scalar (.v256 0)]
      { memory with views := [⟨0, 0, 96, true, false⟩] } =
      .error (.memory .unwritable (.address ⟨0, 0⟩) 32) := rfl
#print axioms write_authority

/-- Reads still require a readable view and a live allocation. -/
theorem read_authority_and_lifetime :
    memoryInstruction (.vectorUnsafe .vector256 8 false false)
      [.readOnlyReference (.address ⟨0, 0⟩)] { memory with views := [] } =
      .error (.memory .unreadable (.address ⟨0, 0⟩) 32) ∧
    memoryInstruction (.vectorUnsafe .vector256 8 false false)
      [.reference (.address ⟨0, 0⟩)] (Safety.expire memory 0) =
      .error (.memory .expiredLifetime (.address ⟨0, 0⟩) 32) := ⟨rfl, rfl⟩
#print axioms read_authority_and_lifetime

/-- The model rejects a narrower or wider vector and a non-native offset value. -/
theorem operand_shapes :
    memoryInstruction (.vectorUnsafe .vector256 8 true false)
      [.reference (.address ⟨0, 0⟩), .scalar (.v128 0)] memory = .error .invalidState ∧
    memoryInstruction (.vectorUnsafe .vector128 8 true false)
      [.reference (.address ⟨0, 0⟩), .scalar (.v256 0)] memory = .error .invalidState ∧
    memoryInstruction (.vectorUnsafe .vector256 8 false true)
      [.scalar (.i32 1), .reference (.address ⟨0, 0⟩)] memory = .error .invalidState :=
  ⟨rfl, rfl, rfl⟩
#print axioms operand_shapes

/-- Loading uninitialized vector bytes retains their mask instead of inventing defined bits. -/
theorem snapshot_load :
    (memoryInstruction (.vectorUnsafe .vector256 8 false false)
      [.reference (.address ⟨0, 0⟩)]
      { memory with cells := fun _ index => ⟨BitVec.ofNat 8 index, index != 7⟩ }).map Prod.snd =
      .ok [.scalar (.snapshot .vector256
        ((List.range 32).map fun index => (BitVec.ofNat 8 index, index != 7)))] := rfl
#print axioms snapshot_load

/-- Snapshot stores retain the initialization mask and the bytes outside the vector. -/
theorem snapshot_store :
    (memoryInstruction (.vectorUnsafe .vector256 8 true true)
      [.scalar (.i64 1), .reference (.address ⟨0, 0⟩),
        .scalar (.snapshot .vector256 (List.replicate 32 (42, false)))] memory).map
      (fun (written, stack) =>
        (written.cells 0 7, written.cells 0 8, written.cells 0 39, written.cells 0 40, stack)) =
      .ok (⟨7, true⟩, ⟨42, false⟩, ⟨42, false⟩, ⟨40, true⟩, []) := rfl
#print axioms snapshot_store

end Tests.VectorUnsafe
