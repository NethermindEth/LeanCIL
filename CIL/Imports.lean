import CIL.ImportMetadata

/-!
# Import slots

Methods of another assembly that an extraction calls without a body. Each slot pins the
callee's identity and calling shape; its behaviour comes from a published contract whose
canonical closure the verifier matches against `closureDigest`, or, for an interface member,
from a contract the caller assumes of every implementation.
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
  /-- The slot stands for every implementation of an instance member, which a `callvirt` reaches
      after its receiver null check; its contract is assumed, not published. -/
  interfaceDispatch : Bool := false
  deriving DecidableEq, Repr

end CIL
