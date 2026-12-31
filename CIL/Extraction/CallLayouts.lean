import CIL.Resolution

/-! Indexed storage, value shape and alignment for resolving method operands. -/

namespace CIL.Extraction

attribute [local instance high] conditionDecidable

/-- Positional reads into both layout tables during one method's call checks. -/
structure CallLayouts extends LayoutEnvironment where
  private mk ::

/-- The reader shares the positional index built with the method's environment. -/
def _root_.CIL.LayoutEnvironment.callLayouts (environment : LayoutEnvironment) : CallLayouts :=
  ⟨environment⟩

/-- Preparing positional reads preserves the original model environment. -/
@[simp] theorem callLayouts_environment (environment : LayoutEnvironment) :
    environment.callLayouts.toLayoutEnvironment = environment := rfl

#print axioms callLayouts_environment

/-- Storage of a closed argument under the indexed raw layout metadata. -/
def CallLayouts.storage (environment : CallLayouts) : TypeExpr → Option StorageType :=
  typeStorageAt (layoutAt? environment.indexedRaw)

/-- A value representation uses the same storage and computed layout as execution. -/
def CallLayouts.valueShape (environment : CallLayouts) : TypeExpr → ValueShape :=
  valueShapeAt environment.layouts environment.storage

/-- Indexed storage reads give the same result as reads from the declared metadata list. -/
theorem CallLayouts.storage_eq (environment : CallLayouts) :
    environment.storage = typeStorage environment.rawLayouts := by
  unfold CallLayouts.storage typeStorage
  rw [environment.index_eq]
  congr 1
  funext index
  simp

#print axioms CallLayouts.storage_eq

/-- The call checker and execution assign identical shapes to every type. -/
theorem CallLayouts.valueShape_eq (environment : LayoutEnvironment) (type : TypeExpr) :
    environment.callLayouts.valueShape type = environment.valueShape type := by
  rw [CallLayouts.valueShape, CallLayouts.storage_eq]
  rfl

#print axioms CallLayouts.valueShape_eq

/-- The computed alignment of the aggregate with the given identity and index. -/
def CallLayouts.alignment? (reader : CallLayouts) (type : TypeExpr) : Option Nat := do
  let .aggregate _ index := type | none
  _root_.guard (reader.storage type == some (.field (.aggregate index)))
  return (← layoutAt? reader.layouts index).alignment

/-- Preparing the same layout environment for execution gives the validation reader. -/
@[simp] theorem CallLayouts.prepare_eq (reader : CallLayouts) :
    reader.toLayoutEnvironment.callLayouts = reader := by
  rfl

#print axioms CallLayouts.prepare_eq

/-- The indices of the raw layouts that declare span fields, in table order. A method's object
    sites share this one list, so the span check grows with the number of sites alone. -/
def CallLayouts.spanHolders (reader : CallLayouts) : List Nat :=
  (reader.rawLayouts.zipIdx.filter (·.1.holdsSpans)).map (·.2)

/-- Whether `type` names a struct whose raw layout declares span fields. Such a struct holds
    managed references, so its bytes are no value that a snapshot can copy or reinterpret. The
    index decides even when the identity differs from its layout's; such a type has no storage,
    so its unsupported shape already refuses it. -/
def CallLayouts.holdsSpans (reader : CallLayouts) : TypeExpr → Bool
  | .aggregate _ index => reader.spanHolders.contains index
  | _ => false

/-- Wherever storage resolves `type` to a struct, the check reads that struct's raw layout, so it
    refuses every type that a check through storage would refuse. -/
theorem CallLayouts.holdsSpans_of_storage {reader : CallLayouts} {type : TypeExpr} {index : Nat}
    (resolved : reader.storage type = some (.field (.aggregate index))) :
    reader.holdsSpans type = (reader.rawLayouts[index]?).any (·.holdsSpans) := by
  obtain ⟨_, rfl⟩ := typeStorageAt_field_aggregate resolved
  simp only [CallLayouts.holdsSpans, CallLayouts.spanHolders]
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_zipIdx_iff_getElem?, Option.any_eq_true]

#print axioms CallLayouts.holdsSpans_of_storage

end CIL.Extraction
