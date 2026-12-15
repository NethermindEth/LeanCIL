import CIL.Extraction.RuntimeModels

/-!
# Truncating conversion model tests

The runtime table models `T.CreateTruncating<S>(S)` between the primitive integer types by the
scalar intrinsic that wraps the source value to the target width. A narrow result sits sign- or
zero-extended in its `i32` slot, and another source, target or signature has no model.
-/

namespace Tests.TruncatingConversions
open CIL CIL.Extraction

private def byte : TypeExpr := .primitive .byte
private def sbyte : TypeExpr := .primitive .sbyte
private def ushort : TypeExpr := .primitive .uint16
private def int : TypeExpr := .primitive .int32
private def uint : TypeExpr := .primitive .uint32
private def long : TypeExpr := .primitive .int64
private def ulong : TypeExpr := .primitive .uint64
private def nint : TypeExpr := .primitive .intPtr
private def char : TypeExpr := .primitive .char

/-- `target.CreateTruncating<source>(source)`, as a call site instantiates it. -/
private def truncating (target source : TypeExpr) : MethodRef :=
  { owner := target, name := name!"CreateTruncating", hasThis := false, genericArity := 1,
    returnType := target, parameters := [source], methodArguments := [source] }

-- Each pair runs the conversion from the source's width and signedness to the target's.
example : runtimeModel {} .call (truncating long ulong) =
    some (.intrinsic (.scalar (.createTruncating 64 false 64 true)) 1) := by decide +kernel
example : runtimeModel {} .call (truncating sbyte int) =
    some (.intrinsic (.scalar (.createTruncating 32 true 8 true)) 1) := by decide +kernel
example : runtimeModel {} .call (truncating ulong ushort) =
    some (.intrinsic (.scalar (.createTruncating 16 false 64 false)) 1) := by decide +kernel
example : runtimeModel {} .call (truncating nint byte) =
    some (.intrinsic (.scalar (.createTruncating 8 false 64 true)) 1) := by decide +kernel

-- Another source, target, result, parameter, arity or owner has no model.
example : runtimeModel {} .call (truncating long char) = none := by decide +kernel
example : runtimeModel {} .call (truncating char int) = none := by decide +kernel
example : runtimeModel {} .call { truncating long ulong with returnType := ulong } = none := by
  decide +kernel
example : runtimeModel {} .call { truncating long ulong with parameters := [long] } = none := by
  decide +kernel
example : runtimeModel {} .call { truncating long ulong with genericArity := 0 } = none := by
  decide +kernel
example : runtimeModel {} .call { truncating long ulong with hasThis := true } = none := by
  decide +kernel
example : runtimeModel {} .call
    { truncating long ulong with owner := .atom "Fixture" "System.Int64" .valueType } = none := by
  decide +kernel

-- The intrinsic wraps to the target width; a narrow result is extended by the target's sign.
example : evalScalarIntrinsic (.createTruncating 64 false 64 true) [.i64 (2 ^ 63)] =
    some (.i64 (2 ^ 63)) := by decide +kernel
example : evalScalarIntrinsic (.createTruncating 64 true 8 true) [.i64 0x180] =
    some (.i32 0xFFFFFF80) := by decide +kernel
example : evalScalarIntrinsic (.createTruncating 64 true 8 false) [.i64 (2 ^ 64 - 1)] =
    some (.i32 0xFF) := by decide +kernel
example : evalScalarIntrinsic (.createTruncating 32 true 64 false) [.i32 0xFFFFFFFF] =
    some (.i64 (2 ^ 64 - 1)) := by decide +kernel
example : evalScalarIntrinsic (.createTruncating 32 false 64 true) [.i32 0xFFFFFFFF] =
    some (.i64 0xFFFFFFFF) := by decide +kernel
example : evalScalarIntrinsic (.createTruncating 16 false 16 true) [.i32 0x8000] =
    some (.i32 0xFFFF8000) := by decide +kernel
-- A narrow source is read from the low bits of its slot, as at a call boundary.
example : evalScalarIntrinsic (.createTruncating 8 true 32 true) [.i32 0x1FF] =
    some (.i32 0xFFFFFFFF) := by decide +kernel
-- An operand in the wrong slot is stuck.
example : evalScalarIntrinsic (.createTruncating 64 false 64 true) [.i32 1] = none := by
  decide +kernel

end Tests.TruncatingConversions
