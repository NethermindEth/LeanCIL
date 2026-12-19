import CIL.SIMD.Vector
import CIL.ScalarIntrinsics

/-!
# ARM AdvSimd

The `EXT` lane extraction across two 128-bit vectors, the `REV64` byte reversal within
each 64-bit lane, and the `ZIP1`/`ZIP2` interleaves of 64-bit lanes, which follow their
pseudocode in the Arm Architecture Reference Manual (A64 SIMD&FP instructions).
-/

namespace CIL.Vector

/-- ARM EXT regards the first operand as the low half of the concatenation. -/
def advExtract64 (low high : V128) (index : Nat) : V128 :=
  (high ++ low).extractLsb' (64 * index) 128

/-- REV64 on byte elements: each 64-bit lane is byte-reversed in place, as
    `BinaryPrimitives.ReverseEndianness` reverses a `ulong`; the lanes do not move. -/
def reverseElement8 (value : V128) : V128 := map128 reverseBytes value

/-- ZIP1 `Vd.2D`: with one pair per vector, `Vd[0] = Vn[0]` and `Vd[1] = Vm[0]`, as
    `AdvSimd.Arm64.ZipLow(left, right)` interleaves the two low lanes. -/
def zipLow64 (left right : V128) : V128 := pack128 (lane64 left 0) (lane64 right 0)

/-- ZIP2 `Vd.2D`: `Vd[0] = Vn[1]` and `Vd[1] = Vm[1]`, as `AdvSimd.Arm64.ZipHigh(left, right)`
    interleaves the two high lanes. -/
def zipHigh64 (left right : V128) : V128 := pack128 (lane64 left 1) (lane64 right 1)

end CIL.Vector
