import CIL.ImportMetadata

/-!
# Import slots

A call with no extracted body uses a slot that pins its identity and calling shape.
A published contract pins its canonical closure digest. A caller may also assume a contract
for a pinned method or for every implementation of an external interface member.
-/

namespace CIL

/-- Slot `j` is method index `program.length + j`; a call there must match this identity
    and arity. -/
structure ImportSlot where
  identity : String
  closureDigest : String
  parameterCount : Nat
  hasThis : Bool
  returnsValue : Bool
  signature : Option Extraction.ImportSignature := none
  layouts : Extraction.ImportLayoutCatalog := {}
  /-- A `callvirt` reaches this interface member after its receiver null check.
      Any contract on the member is assumed for every implementation. -/
  interfaceDispatch : Bool := false

  /-- The definition token a call site names, for a method of an extracted assembly whose
      assumed contract stands in for its body; `none` for a method of another assembly. -/
  token : Option Nat := none
  /-- The caller selected this interface member for a resumable handler. -/
  interfaceEffect : Bool := false
  deriving DecidableEq, Repr

end CIL
