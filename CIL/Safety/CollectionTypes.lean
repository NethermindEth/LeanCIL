import CIL.ArrayTypes

/-!
# Collection contents

The contents a runtime collection model keeps outside its instance's field bytes. An instance of
a modelled collection is an object allocation with no field bytes; the memory's collection table
holds what it contains, keyed by the instance's allocation identity.
-/

namespace CIL.Safety

/-- The contents of one modelled collection instance. Elements are reference-free, so renaming
    allocations never changes them. -/
inductive CollectionState where
  /-- A `List<T>` of `element`s, in order, each the little-endian number its storage holds. -/
  | list (element : CIL.ArrayElement) (items : List Nat)
  deriving DecidableEq, Repr

end CIL.Safety
