import CIL.Instructions

/-!
# Generic math on integer primitives

The runtime's generic-math interfaces, such as `IBinaryInteger<T>`, constrain type parameters.
An integer primitive satisfies one when it is closed over that primitive.
A static member of `INumberBase<T>` is a static virtual slot, called under `constrained. T`.
On an integer primitive `T` the slot binds `T`'s own member, which the runtime table models.
-/

namespace CIL.Extraction

/-- The integer primitives, which implement the runtime's generic-math interfaces. -/
def _root_.CIL.PrimitiveType.binaryInteger : PrimitiveType → Bool
  | .char | .sbyte | .byte | .int16 | .uint16 | .int32 | .uint32 | .int64 | .uint64
  | .intPtr | .uintPtr => true
  | .boolean | .single | .double => false

/-- The generic-math interface `name` of the runtime closed over `argument`. -/
def genericMathInterface (name : String) (argument : PrimitiveType) : TypeExpr :=
  .apply (.objectConstructor runtimeScope name) (.primitive argument)

/-- The generic definition of the runtime's `INumberBase<TSelf>`. -/
def numberBaseHead : TypeExpr :=
  .objectConstructor runtimeScope "System.Numerics.INumberBase`1"

/-- `INumberBase<self>` of the runtime. -/
def numberBase (self : PrimitiveType) : TypeExpr := .apply numberBaseHead (.primitive self)

/-- A generic-math interface closed over the integer primitive `argument` holds for it.
    An example is `IBinaryInteger<byte>` for `byte`. -/
def genericMathConstraint (constraint : TypeExpr) (argument : PrimitiveType) : Bool :=
  argument.binaryInteger &&
    (constraint == genericMathInterface "System.Numerics.IBinaryInteger`1" argument ||
      constraint == numberBase argument)

/-- The open declaration of `INumberBase<TSelf>.CreateTruncating<TOther>(TOther) : TSelf`. -/
def createTruncatingDeclaration : OpenSignature :=
  { convention := 0x10, returnType := .ownerParameter 0, parameters := [.parameter 0] }

/-- A static call of `CreateTruncating`, by its name and open declaration.
    Instantiation keeps both, so a `constrained.` prefix may precede the call in an open body. -/
def createTruncatingSlot (site : CallSite) : Bool :=
  !site.hasThis && site.method.name == name!"CreateTruncating" &&
    site.declared == createTruncatingDeclaration

/-- The integer primitive `self` when `owner` is `INumberBase<self>`.
    A member of that interface binds `self`'s implementation under `constrained. self`. -/
def numberBaseSelf (owner : TypeExpr) : Option PrimitiveType :=
  match owner with
  | .apply _ (.primitive self) =>
    if self.binaryInteger && owner == numberBase self then some self else none
  | _ => none

/-- An owner with an integer primitive `self` is exactly `INumberBase<self>`. -/
theorem numberBaseSelf_owner {owner : TypeExpr} {self : PrimitiveType}
    (found : numberBaseSelf owner = some self) :
    owner = numberBase self ∧ self.binaryInteger = true := by
  unfold numberBaseSelf at found
  split at found
  · split at found
    · rename_i holds
      cases found
      simp only [Bool.and_eq_true, beq_iff_eq] at holds
      exact ⟨holds.2, holds.1⟩
    · cases found
  · cases found

#print axioms numberBaseSelf_owner

end CIL.Extraction
