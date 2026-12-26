import CIL.SIMD.VectorLemmas

/-!
# ARM64 SHA3

The FEAT_SHA3 Advanced SIMD instructions EOR3, BCAX, RAX1 and XAR on one 128-bit vector, as
.NET exposes them in `Arm.Sha3`. Each follows its instruction's pseudocode in the Arm
Architecture Reference Manual (A64 SIMD&FP instructions). EOR3 and BCAX are bitwise, so they
hold at every element width; RAX1 and XAR act on the two 64-bit lanes. The `pack128` theorems
restate each on its lanes, so a proof over `ulong` lanes can rewrite into scalar operations.
-/

namespace CIL.Vector

/-- EOR3 `Vd = Vn EOR Vm EOR Va`: `Sha3.Xor(value1, value2, value3)`. -/
def armSha3Xor (value1 value2 value3 : V128) : V128 := value1 ^^^ value2 ^^^ value3

/-- BCAX `Vd = Vn EOR (Vm AND NOT Va)`: `Sha3.BitwiseClearXor(xor, value, mask)` clears the
    `mask` bits of `value` and XORs the rest into `xor`. -/
def armSha3BitwiseClearXor (xor value mask : V128) : V128 := xor ^^^ (value &&& ~~~mask)

/-- RAX1 `Vd = Vn EOR ROL(Vm, 1)` per 64-bit lane:
    `Sha3.BitwiseRotateLeftBy1AndXor(xor, rol1)` rotates `rol1`, not `xor`. -/
def armSha3RotateLeftBy1AndXor (xor rol1 : V128) : V128 :=
  zip128 (fun value rotated => value ^^^ rotated.rotateLeft 1) xor rol1

/-- XAR `Vd = ROR(Vn EOR Vm, imm6)` per 64-bit lane: `Sha3.XorRotateRight(left, right, count)`,
    whose `count` the runtime restricts to 0 through 63. -/
def armSha3XorRotateRight (left right : V128) (count : Nat) : V128 :=
  map128 (·.rotateRight count) (left ^^^ right)

/-- XOR of packed vectors is lanewise. -/
theorem pack128_xor (a0 a1 b0 b1 : W64) :
    pack128 a0 a1 ^^^ pack128 b0 b1 = pack128 (a0 ^^^ b0) (a1 ^^^ b1) := by
  show ((a1 ++ a0) ^^^ (b1 ++ b0) : BitVec (64 + 64)) = _ ++ _
  simp only [BitVec.xor_append]

/-- AND of packed vectors is lanewise. -/
theorem pack128_and (a0 a1 b0 b1 : W64) :
    pack128 a0 a1 &&& pack128 b0 b1 = pack128 (a0 &&& b0) (a1 &&& b1) := by
  show ((a1 ++ a0) &&& (b1 ++ b0) : BitVec (64 + 64)) = _ ++ _
  simp only [BitVec.and_append]

/-- The complement of a packed vector is lanewise. -/
theorem pack128_not (a0 a1 : W64) : ~~~pack128 a0 a1 = pack128 (~~~a0) (~~~a1) := by
  show (~~~(a1 ++ a0) : BitVec (64 + 64)) = _ ++ _
  simp only [BitVec.not_append]

/-- EOR3 is lanewise XOR. -/
theorem armSha3Xor_pack128 (a0 a1 b0 b1 c0 c1 : W64) :
    armSha3Xor (pack128 a0 a1) (pack128 b0 b1) (pack128 c0 c1) =
      pack128 (a0 ^^^ b0 ^^^ c0) (a1 ^^^ b1 ^^^ c1) := by
  simp only [armSha3Xor, pack128_xor]

#print axioms armSha3Xor_pack128

/-- BCAX is the lanewise Keccak chi step `xor ^ (value & ~mask)`. -/
theorem armSha3BitwiseClearXor_pack128 (x0 x1 v0 v1 m0 m1 : W64) :
    armSha3BitwiseClearXor (pack128 x0 x1) (pack128 v0 v1) (pack128 m0 m1) =
      pack128 (x0 ^^^ (v0 &&& ~~~m0)) (x1 ^^^ (v1 &&& ~~~m1)) := by
  simp only [armSha3BitwiseClearXor, pack128_not, pack128_and, pack128_xor]

#print axioms armSha3BitwiseClearXor_pack128

/-- RAX1 is the lanewise Keccak theta step `xor ^ rol(rol1, 1)`. -/
theorem armSha3RotateLeftBy1AndXor_pack128 (x0 x1 r0 r1 : W64) :
    armSha3RotateLeftBy1AndXor (pack128 x0 x1) (pack128 r0 r1) =
      pack128 (x0 ^^^ r0.rotateLeft 1) (x1 ^^^ r1.rotateLeft 1) := by
  simp [armSha3RotateLeftBy1AndXor, zip128]

#print axioms armSha3RotateLeftBy1AndXor_pack128

/-- XAR is the lanewise rotate right of `left ^ right`. -/
theorem armSha3XorRotateRight_pack128 (l0 l1 r0 r1 : W64) (count : Nat) :
    armSha3XorRotateRight (pack128 l0 l1) (pack128 r0 r1) count =
      pack128 ((l0 ^^^ r0).rotateRight count) ((l1 ^^^ r1).rotateRight count) := by
  simp [armSha3XorRotateRight, map128, pack128_xor]

#print axioms armSha3XorRotateRight_pack128

end CIL.Vector
