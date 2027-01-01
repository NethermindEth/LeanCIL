import CIL.Safety.ByteEncoding
import CIL.Safety.WriteEffects
import CIL.Safety.Frames

/-!
# Word loads and stores

How encoded numbers read back through the checked interpreter: an initialized read of
`numberBytes x width` loads as `x` at every scalar and vector width, and a numeric local or
a word behind a reference can be stored with write access alone. The word lemmas are the base
case the stepping lemmas for locals and fields build on.
-/

namespace CIL.Safety

/-- Decoding the `width`-byte little-endian encoding of a `BitVec (8 * width)` gives it back. -/
theorem decode_bitvec {width : Nat} (value : BitVec (8 * width)) :
    BitVec.ofNat (8 * width) (byteNumber (numberBytes value.toNat width)) = value := by
  rw [byteNumber_numberBytes]
  have bound : value.toNat < 256 ^ width := by
    have := value.isLt
    rwa [Nat.pow_mul] at this
  rw [Nat.mod_eq_of_lt bound]
  simp
#print axioms decode_bitvec

/-- Decoding the four-byte little-endian encoding of a 32-bit word gives the word back. -/
@[simp] theorem decode_word32 (word : BitVec 32) :
    BitVec.ofNat 32 (byteNumber (numberBytes word.toNat 4)) = word :=
  decode_bitvec (width := 4) word
#print axioms decode_word32

/-- Decoding the eight-byte little-endian encoding of a word gives the word back. -/
@[simp] theorem decode_word64 (word : BitVec 64) :
    BitVec.ofNat 64 (byteNumber (numberBytes word.toNat 8)) = word :=
  decode_bitvec (width := 8) word
#print axioms decode_word64

/-- Decoding the 16-byte little-endian encoding of a 128-bit vector gives the vector back. -/
@[simp] theorem decode_vector128 (bits : BitVec 128) :
    BitVec.ofNat 128 (byteNumber (numberBytes bits.toNat 16)) = bits :=
  decode_bitvec (width := 16) bits
#print axioms decode_vector128

/-- Decoding the 32-byte little-endian encoding of a 256-bit vector gives the vector back. -/
@[simp] theorem decode_vector256 (bits : BitVec 256) :
    BitVec.ofNat 256 (byteNumber (numberBytes bits.toNat 32)) = bits :=
  decode_bitvec (width := 32) bits
#print axioms decode_vector256

/-- Decoding the 64-byte little-endian encoding of a 512-bit vector gives the vector back. -/
@[simp] theorem decode_vector512 (bits : BitVec 512) :
    BitVec.ofNat 512 (byteNumber (numberBytes bits.toNat 64)) = bits :=
  decode_bitvec (width := 64) bits
#print axioms decode_vector512

/-- A read that returns the encoding of a 64-bit word loads as that word. -/
theorem load_word64_of_read {memory : Memory} {reference : Reference} {word : BitVec 64}
    (loaded : read memory reference 8 1 = .ok (numberBytes word.toNat 8)) :
    loadValue memory (.address reference) 8 = .ok (.i64 word) := by
  rw [loadValue_of_read (by decide) loaded]
  simp only [numericOfWidth, decode_word64]

/-- A width-generic `load_word64_of_read`: an encoded `width`-byte value loads as itself. -/
theorem load_scalar_of_read {memory : Memory} {reference : Reference} {width : Nat}
    {x : BitVec (8 * width)} (scalar : ScalarWidth width)
    (loaded : read memory reference width 1 = .ok (numberBytes x.toNat width)) :
    loadValue memory (.address reference) width = .ok (numericOfWidth width x.toNat) := by
  have bound : x.toNat < 256 ^ width := by have := x.isLt; rwa [Nat.pow_mul] at this
  rw [loadValue_of_read scalar loaded, byteNumber_numberBytes, Nat.mod_eq_of_lt bound]

/-- An encoded scalar read sign-extends narrow values using the checked signed load. -/
theorem load_scalar_signed_of_read {memory : Memory} {reference : Reference} {width : Nat}
    {bits : BitVec (8 * width)} (scalar : ScalarWidth width)
    (loaded : read memory reference width 1 = .ok (numberBytes bits.toNat width)) :
    loadValue memory (.address reference) width true =
      .ok (signedOfWidth width bits.toNat) := by
  have bound : bits.toNat < 256 ^ width := by have := bits.isLt; rwa [Nat.pow_mul] at this
  rw [loadValue_signed_of_read scalar loaded, byteNumber_numberBytes, Nat.mod_eq_of_lt bound]
#print axioms load_scalar_signed_of_read

/-- A 64-bit local whose home reads as the encoding of a word loads as that word. -/
theorem load_local_word64_of_read {memory : Memory} {reference : Reference} {word : BitVec 64}
    (loaded : read memory reference 8 1 = .ok (numberBytes word.toNat 8)) :
    loadLocal memory (.bytes .word64 reference) = .ok (.scalar (.i64 word)) := by
  rw [loadLocal_of_read (kind := .word64) loaded]
  simp only [decode_word64]

/-- Numeric local storage requires write access but no prior initialization. -/
theorem store_local_word64 {memory : Memory} {reference : Reference} (word : BitVec 64)
    (ready : access memory reference 8 1 true = .ok ()) :
    ∃ result,
      write memory reference (numberBytes word.toNat 8) 1 = .ok result ∧
      storeLocal memory (.bytes .word64 reference) (.scalar (.i64 word)) =
        .ok (.bytes .word64 reference, result) ∧
      read result reference 8 1 = .ok (numberBytes word.toNat 8) ∧
      loadLocal result (.bytes .word64 reference) = .ok (.scalar (.i64 word)) := by
  have length : (numberBytes word.toNat 8).length = 8 := by simp [numberBytes]
  obtain ⟨result, written⟩ := write_succeeds (bytes := numberBytes word.toNat 8)
    (by simpa only [length] using ready)
  have readback := write_readback _ _ _ _ _ written
  rw [length] at readback
  exact ⟨result, written, storeLocal_word64_of_write written, readback,
    load_local_word64_of_read readback⟩

/-- A word store through a reference requires write access but no prior initialization; it
    writes the word's encoding, which reads back. The `storeValue` equation is a step fact. -/
theorem store_word64 {memory : Memory} {reference : Reference} (word : BitVec 64)
    (ready : access memory reference 8 1 true = .ok ()) :
    ∃ result,
      write memory reference (numberBytes word.toNat 8) 1 = .ok result ∧
      storeValue memory (.address reference) (.i64 word) = .ok result ∧
      read result reference 8 1 = .ok (numberBytes word.toNat 8) := by
  have length : (numberBytes word.toNat 8).length = 8 := by simp [numberBytes]
  obtain ⟨result, written⟩ := write_succeeds (bytes := numberBytes word.toNat 8)
    (by simpa only [length] using ready)
  have readback := write_readback _ _ _ _ _ written
  rw [length] at readback
  exact ⟨result, written, storeValue_word64_of_write written, readback⟩

#print axioms decode_word64
#print axioms load_word64_of_read
#print axioms load_scalar_of_read
#print axioms load_local_word64_of_read
#print axioms store_local_word64
#print axioms store_word64

end CIL.Safety
