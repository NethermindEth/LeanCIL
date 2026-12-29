import CIL.Safety.StaticMemory
import CIL.Safety.HeapObjects

/-!
# Caller memory that binds static values

An opaque readonly value is not extracted, so a load reads it from the caller's static binding
and faults without one. `Memory.boundStatics` is caller memory holding each listed field in its
own readable immutable static allocation, registered under the field's identity. A proof about
every value such a field may take quantifies over the bytes it passes here.
`Memory.boundStaticArrays` binds opaque array fields: each field's static slot holds a reference
to its own readable and writable heap array of the listed bytes.
`Memory.boundStaticSingletons` binds each listed field to a distinct fieldless object.
-/

namespace CIL.Safety

/-- Allocation `index` holds the bytes of the `index`-th entry, readable and immutable at byte
    alignment, and the static registry binds that entry's field identity to it. -/
def Memory.boundStatics (values : List (Nat × List (BitVec 8))) : Memory where
  allocations := fun id => values[id]?.map fun (_, bytes) =>
    ⟨.immutableStatic, ⟨bytes.length, 1, []⟩, true, [bytes.length]⟩
  cells := fun id offset =>
    match values[id]?.bind (fun (_, bytes) => bytes[offset]?) with
    | some byte => ⟨byte, true⟩
    | none => ⟨0, false⟩
  views := values.zipIdx.map fun ((_, bytes), id) => ⟨id, 0, bytes.length, true, false⟩
  nextIdentity := values.length
  staticBindings := values.zipIdx.map fun ((identity, _), id) => (identity, ⟨id, 0⟩)

/-- Allocation `2 * index` is the `index`-th field's readable static slot, which holds a reference
    to allocation `2 * index + 1`: a live heap array holding that entry's bytes, readable and
    writable as a runtime array is. The static registry binds the field identity to the slot. -/
def Memory.boundStaticArrays (arrays : List (Nat × List (BitVec 8))) : Memory where
  allocations := fun id => arrays[id / 2]?.map fun (_, bytes) =>
    if id % 2 = 0 then ⟨.immutableStatic, ⟨objectFieldSlot, 1, []⟩, true, [objectFieldSlot]⟩
    else ⟨.managedHeap, ⟨bytes.length, 1, []⟩, true, [bytes.length]⟩
  cells := fun id offset =>
    if id % 2 = 0 then
      if id / 2 < arrays.length ∧ offset < objectFieldSlot then ⟨0, true⟩ else ⟨0, false⟩
    else match arrays[id / 2]?.bind (fun (_, bytes) => bytes[offset]?) with
      | some byte => ⟨byte, true⟩
      | none => ⟨0, false⟩
  views := arrays.zipIdx.flatMap fun ((_, bytes), index) =>
    [⟨2 * index, 0, objectFieldSlot, true, false⟩,
      ⟨2 * index + 1, 0, bytes.length, true, true⟩]
  nextIdentity := 2 * arrays.length
  staticBindings := arrays.zipIdx.map fun ((identity, _), index) => (identity, ⟨2 * index, 0⟩)
  slots := fun id offset =>
    if id % 2 = 0 ∧ id / 2 < arrays.length ∧ offset = 0 then .address ⟨id + 1, 0⟩ else .null

/-- Each even allocation is a readable, immutable static slot.
    The following odd allocation is its live singleton of the descriptor's closed class. -/
def Memory.boundStaticSingletons (fields : List StaticDescriptor) : Memory where
  allocations := fun id => fields[id / 2]?.map fun descriptor =>
    if id % 2 = 0 then ⟨.immutableStatic, ⟨objectFieldSlot, 1, []⟩, true, [objectFieldSlot]⟩
    else ⟨.object ⟨descriptor.field.type, []⟩, ⟨0, objectAlignment, []⟩, true, [0]⟩
  cells := fun id offset =>
    ⟨0, decide (id % 2 = 0 ∧ id / 2 < fields.length ∧ offset < objectFieldSlot)⟩
  views := fields.zipIdx.map fun (_, index) => ⟨2 * index, 0, objectFieldSlot, true, false⟩
  nextIdentity := 2 * fields.length
  staticBindings := fields.zipIdx.map fun (field, index) => (field.identity, ⟨2 * index, 0⟩)
  slots := fun id offset =>
    if id % 2 = 0 ∧ id / 2 < fields.length ∧ offset = 0 then .address ⟨id + 1, 0⟩ else .null

end CIL.Safety
