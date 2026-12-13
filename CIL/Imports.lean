import CIL.ImportMetadata

/-!
# Import slots

Methods that an extraction calls without a body: those of another assembly, whose behaviour
comes from a published contract whose canonical closure the verifier matches against
`closureDigest`, or, for an interface member, from a contract the caller assumes of every
implementation, and those of an extracted assembly whose contract the caller assumes. Each slot
pins the callee's identity and calling shape.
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
  /-- The definition token a call site names, for a method of an extracted assembly whose
      assumed contract stands in for its body; `none` for a method of another assembly. -/
  token : Option Nat := none
  /-- The slot stands for every implementation of an instance member, which a `callvirt` reaches
      after its receiver null check; its contract is assumed, not published. -/
  interfaceDispatch : Bool := false
  deriving DecidableEq, Repr

end CIL
