import CIL.ArgumentGuards

/-!
# Primitive integer comparison

`CompareTo(T)` on a primitive integer `T`. In .NET 11, `SByte`, `Byte`, `Int16` and `UInt16`
return the difference of the two values, and `Int32`, `UInt32`, `Int64` and `UInt64` return -1, 0
or 1 (`Byte.cs`, `Int32.cs` and the others). Both operands are the integers `guardOperand` reads.
-/

namespace CIL

/-- The result of `CompareTo` on a `width`-bit integer `value` with `other`: their difference
    for a type narrower than 32 bits, whose difference always fits, and otherwise the sign of
    the comparison. -/
def compareToResult (width : Nat) (value other : Int) : Int :=
  if width < 32 then value - other
  else if value < other then -1 else if other < value then 1 else 0

end CIL
