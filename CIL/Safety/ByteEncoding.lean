import CIL.Safety.InstructionMemory

/-!
# Little-endian byte encoding

`numberBytes value width` encodes a number as `width` little-endian bytes and `byteNumber`
decodes them. Decoding an encoding returns the value modulo `256^width`; the converse round
trip is in `ByteRoundTrip`. Scalar loads and stores of checked memory go through this pair.
-/

namespace CIL.Safety

/-- An encoding at `width` has exactly `width` bytes. -/
theorem numberBytes_length (value width : Nat) : (numberBytes value width).length = width := by
  simp [numberBytes]

/-- Encoding peels the lowest byte first. -/
theorem numberBytes_succ (value width : Nat) :
    numberBytes value (width + 1) = BitVec.ofNat 8 value :: numberBytes (value / 256) width := by
  simp only [numberBytes, List.range_succ_eq_map, List.map_cons, List.map_map,
    Nat.pow_zero, Nat.div_one]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def, Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm 256]

/-- Decoding an encoding keeps the value modulo `256^width`. -/
theorem byteNumber_numberBytes (value width : Nat) :
    byteNumber (numberBytes value width) = value % 256^width := by
  induction width generalizing value with
  | zero => simp [numberBytes, byteNumber, Nat.mod_one]
  | succ width ih =>
    rw [numberBytes_succ]
    change (BitVec.ofNat 8 value).toNat + 256 * byteNumber (numberBytes (value / 256) width) = _
    rw [ih]
    simp only [BitVec.toNat_ofNat, Nat.pow_succ]
    change value % 256 + 256 * (value / 256 % 256^width) = value % (256^width * 256)
    have bounded : value % 256 + 256 * (value / 256 % 256^width) < 256 * 256^width := by
      have low := Nat.mod_lt value (by decide : 0 < 256)
      have high := Nat.mod_lt (value / 256) (Nat.pow_pos (by decide : 0 < 256) : 0 < 256^width)
      omega
    calc
      _ = (value % 256 + 256 * (value / 256 % 256^width)) % (256 * 256^width) :=
        (Nat.mod_eq_of_lt bounded).symm
      _ = (value % 256 + 256 * (value / 256)) % (256 * 256^width) := by
        rw [Nat.add_mod, ← Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.add_mod]
      _ = _ := by rw [Nat.mod_add_div, Nat.mul_comm 256]

/-- Little-endian: the high bytes are scaled past every low byte. -/
theorem byteNumber_append (low high : List (BitVec 8)) :
    byteNumber (low ++ high) = byteNumber low + 256 ^ low.length * byteNumber high := by
  induction low with
  | nil => simp [byteNumber]
  | cons byte low ih =>
    simp only [List.cons_append, byteNumber, List.foldr_cons, List.length_cons, Nat.pow_succ] at *
    rw [ih, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ low.length)]
    omega

/-- Encoding a low part below `256^left` followed by a high part matches encoding the combined
    value at `left + right`. -/
theorem numberBytes_append {low high left right : Nat} (bound : low < 256 ^ left) :
    numberBytes low left ++ numberBytes high right =
      numberBytes (low + 256 ^ left * high) (left + right) := by
  induction left generalizing low with
  | zero =>
    have zeroLow : low = 0 := by simpa using bound
    subst zeroLow
    simp [numberBytes]
  | succ left ih =>
    rw [numberBytes_succ, List.cons_append, Nat.succ_add, numberBytes_succ]
    have modEq : (low + 256 ^ (left + 1) * high) % 256 = low % 256 := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 256 high, ← Nat.mul_assoc,
        Nat.add_mul_mod_self_right]
    have divEq : (low + 256 ^ (left + 1) * high) / 256 = low / 256 + 256 ^ left * high := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 256 high, ← Nat.mul_assoc,
        Nat.add_mul_div_right _ _ (by decide : 0 < 256)]
    have subBound : low / 256 < 256 ^ left := by
      rw [Nat.pow_succ, Nat.mul_comm] at bound
      exact Nat.div_lt_of_lt_mul bound
    congr 1
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      exact modEq.symm
    · rw [divEq]
      exact ih subBound

/-- Concatenating the little-endian bytes of two bitvectors matches encoding `high ++ low`. -/
theorem numberBytes_bitvec_append {left right : Nat}
    (low : BitVec (8 * left)) (high : BitVec (8 * right)) :
    numberBytes low.toNat left ++ numberBytes high.toNat right =
      numberBytes (high ++ low).toNat (left + right) := by
  have powEq : 2 ^ (8 * left) = 256 ^ left := by rw [Nat.pow_mul]
  have bound : low.toNat < 256 ^ left := powEq ▸ low.isLt
  rw [numberBytes_append bound]
  congr 1
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq, powEq,
    Nat.mul_comm (256 ^ left) high.toNat, Nat.add_comm]

#print axioms numberBytes_length
#print axioms numberBytes_succ
#print axioms byteNumber_append
#print axioms numberBytes_append
#print axioms numberBytes_bitvec_append
/--
info: 'CIL.Safety.byteNumber_numberBytes' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms byteNumber_numberBytes

end CIL.Safety
