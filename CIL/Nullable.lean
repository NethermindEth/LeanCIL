/-! The members of `Nullable<T>` over an integer or Boolean `T` that have runtime models. -/

namespace CIL

/-- A modelled member of `Nullable<T>`. CoreLib stores `bool hasValue` at offset 0 and `T value`
    at the width of `T`, so the struct is twice that width. -/
inductive NullableOperation where
  /-- `get_HasValue()`: the `hasValue` byte. -/
  | hasValue
  /-- `get_Value()`: the value, or `InvalidOperationException` when `hasValue` is zero. -/
  | value
  /-- `GetValueOrDefault()`: the value field, whatever `hasValue` holds. -/
  | valueOrDefault
  /-- `GetValueOrDefault(T)`: the value when `hasValue` is nonzero, else the argument. -/
  | valueOr
  /-- `call .ctor(T)` on a reference: sets `hasValue` and the value and keeps the padding. -/
  | construct
  /-- `newobj .ctor(T)`: a new struct with `hasValue` set, the value, and zero padding. -/
  | create
  deriving DecidableEq, Repr

/-- The stack operands the member pops: the receiver reference, if any, and its argument. -/
def NullableOperation.argumentCount : NullableOperation → Nat
  | .hasValue | .value | .valueOrDefault | .create => 1
  | .valueOr | .construct => 2

end CIL
