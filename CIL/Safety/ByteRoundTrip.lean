import CIL.Safety.ByteEncoding

/-!
# Byte round trip

Any byte list decodes to a number below `256^length`, and re-encoding that number at the
same length gives back the original bytes. Together with `byteNumber_numberBytes` this makes
the encoding a bijection at each fixed width.
-/

namespace CIL.Safety

theorem byteNumber_lt (bytes : List (BitVec 8)) : byteNumber bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => decide
  | cons head tail ih =>
    have bound := head.isLt
    simp only [byteNumber, List.foldr_cons, List.length_cons, Nat.pow_succ]
    change head.toNat + 256 * byteNumber tail < 256 ^ tail.length * 256
    omega

/-- Re-encoding a decoded byte list at its own length returns it unchanged. -/
theorem numberBytes_byteNumber (bytes : List (BitVec 8)) :
    numberBytes (byteNumber bytes) bytes.length = bytes := by
  induction bytes with
  | nil => rfl
  | cons head tail ih =>
    rw [List.length_cons, numberBytes_succ]
    change BitVec.ofNat 8 (head.toNat + 256 * byteNumber tail) ::
      numberBytes ((head.toNat + 256 * byteNumber tail) / 256) tail.length = head :: tail
    have bound := head.isLt
    have quotient : (head.toNat + 256 * byteNumber tail) / 256 = byteNumber tail := by omega
    rw [quotient, ih]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    change (head.toNat + 256 * byteNumber tail) % 256 = head.toNat
    omega

/-- Reducing a number modulo `256^width` keeps its `width`-byte encoding. -/
theorem numberBytes_mod (number width : Nat) :
    numberBytes (number % 256 ^ width) width = numberBytes number width := by
  conv => rhs; rw [← numberBytes_byteNumber (numberBytes number width), numberBytes_length]
  rw [byteNumber_numberBytes]

/-- A number encoded in `width` bytes has the encoding of its `8 * width`-bit word. -/
theorem numberBytes_bitVec_ofNat {bits width : Nat} (number : Nat) (sized : bits = 8 * width) :
    numberBytes (BitVec.ofNat bits number).toNat width = numberBytes number width := by
  subst sized
  rw [BitVec.toNat_ofNat, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 from rfl, numberBytes_mod]

#print axioms byteNumber_lt
#print axioms numberBytes_byteNumber
#print axioms numberBytes_mod
#print axioms numberBytes_bitVec_ofNat
end CIL.Safety
