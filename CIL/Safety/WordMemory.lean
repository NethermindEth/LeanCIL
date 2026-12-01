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

theorem load_word64_of_read {memory : Memory} {reference : Reference} {word : BitVec 64}
    (loaded : read memory reference 8 1 = .ok (numberBytes word.toNat 8)) :
    loadValue memory (.address reference) 8 = .ok (.i64 word) := by
  simp [loadValue, dereference, loaded, checkedAt, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure, decode_word64]

/-- What an unsigned `loadValue` of `width` bytes returns for the decoded `number`; meaningful
    only at a `ScalarWidth`. -/
def numericOfWidth (width number : Nat) : CIL.Value :=
  match width with
  | 1 | 2 | 4 => .i32 (BitVec.ofNat 32 number)
  | 8 => .i64 (BitVec.ofNat 64 number)
  | 16 => .v128 (BitVec.ofNat 128 number)
  | 32 => .v256 (BitVec.ofNat 256 number)
  | _ => .v512 (BitVec.ofNat 512 number)

/-- The widths `loadValue` decodes as one scalar or vector. -/
abbrev ScalarWidth (width : Nat) : Prop :=
  width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 ∨ width = 16 ∨ width = 32 ∨ width = 64

/-- An initialized read at any scalar width decodes its bytes; the vector widths never fall
    back to snapshots. -/
theorem loadValue_of_read {memory : Memory} {reference : Reference} {width : Nat}
    {bytes : List (BitVec 8)}
    (scalar : ScalarWidth width) (loaded : read memory reference width 1 = .ok bytes) :
    loadValue memory (.address reference) width =
      .ok (numericOfWidth width (byteNumber bytes)) := by
  rcases scalar with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [loadValue, dereference, loaded, checkedAt, Except.mapError, numericOfWidth,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- A width-generic `load_word64_of_read`: an encoded `width`-byte value loads as itself. -/
theorem load_scalar_of_read {memory : Memory} {reference : Reference} {width : Nat}
    {x : BitVec (8 * width)} (scalar : ScalarWidth width)
    (loaded : read memory reference width 1 = .ok (numberBytes x.toNat width)) :
    loadValue memory (.address reference) width = .ok (numericOfWidth width x.toNat) := by
  have bound : x.toNat < 256 ^ width := by have := x.isLt; rwa [Nat.pow_mul] at this
  rw [loadValue_of_read scalar loaded, byteNumber_numberBytes, Nat.mod_eq_of_lt bound]

/-- What a signed `loadValue` of `width` bytes returns for the decoded `number`: a 1- or 2-byte
    load sign extends to i32, and a wider one loads as unsigned. -/
def signedOfWidth (width number : Nat) : CIL.Value :=
  match width with
  | 1 => .i32 ((BitVec.ofNat 8 number).signExtend 32)
  | 2 => .i32 ((BitVec.ofNat 16 number).signExtend 32)
  | _ => numericOfWidth width number

/-- An initialized signed read at any scalar width decodes its bytes, sign extending at 1 and 2
    bytes. -/
theorem loadValue_signed_of_read {memory : Memory} {reference : Reference} {width : Nat}
    {bytes : List (BitVec 8)}
    (scalar : ScalarWidth width) (loaded : read memory reference width 1 = .ok bytes) :
    loadValue memory (.address reference) width true =
      .ok (signedOfWidth width (byteNumber bytes)) := by
  rcases scalar with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [loadValue, dereference, loaded, checkedAt, Except.mapError, signedOfWidth,
      numericOfWidth, Bind.bind, Except.bind, Pure.pure, Except.pure]

#print axioms loadValue_signed_of_read

/-- An encoded scalar read sign-extends narrow values using the checked signed load. -/
theorem load_scalar_signed_of_read {memory : Memory} {reference : Reference} {width : Nat}
    {bits : BitVec (8 * width)} (scalar : ScalarWidth width)
    (loaded : read memory reference width 1 = .ok (numberBytes bits.toNat width)) :
    loadValue memory (.address reference) width true =
      .ok (signedOfWidth width bits.toNat) := by
  have bound : bits.toNat < 256 ^ width := by have := bits.isLt; rwa [Nat.pow_mul] at this
  rw [loadValue_signed_of_read scalar loaded, byteNumber_numberBytes, Nat.mod_eq_of_lt bound]
#print axioms load_scalar_signed_of_read

theorem load_local_word64_of_read {memory : Memory} {reference : Reference} {word : BitVec 64}
    (loaded : read memory reference 8 1 = .ok (numberBytes word.toNat 8)) :
    loadLocal memory (.bytes .word64 reference) = .ok (.scalar (.i64 word)) := by
  change (do
    let bytes ← checkedAt (.address reference) 8 (read memory reference 8 1)
    pure (Value.scalar (.i64 (BitVec.ofNat 64 (byteNumber bytes)))) : ExecutionResult Value) = _
  simp only [loaded, checkedAt, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure, decode_word64]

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
  refine ⟨result, written, ?_, readback, load_local_word64_of_read readback⟩
  simp only [storeLocal, Value.hasUnspecified, CIL.Value.hasUnspecified, Bool.false_and,
    Bool.false_eq_true, ite_false, localNumber, localWidth, written, checkedAt, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- A successful byte write is the checked store of its encoded 64-bit word. -/
theorem storeValue_word64_of_write {memory after : Memory} {reference : Reference}
    {word : CIL.W64} (written :
      write memory reference (numberBytes word.toNat 8) 1 = .ok after) :
    storeValue memory (.address reference) (.i64 word) = .ok after := by
  simp only [storeValue, CIL.Value.hasUnspecified, Bool.false_eq_true, ite_false, referenceAt,
    checkedAt, written, Except.mapError, Bind.bind, Except.bind]
#print axioms storeValue_word64_of_write

/-- A successful byte write initializes the complete 128-bit vector value. -/
theorem storeValue_vector128_of_write {memory after : Memory} {reference : Reference}
    {bits : BitVec 128} (written :
      write memory reference (numberBytes bits.toNat 16) 1 = .ok after) :
    storeValue memory (.address reference) (.v128 bits) = .ok after := by
  simp only [storeValue, CIL.Value.hasUnspecified, Bool.false_eq_true, ite_false, referenceAt,
    checkedAt, written, Except.mapError, Bind.bind, Except.bind]
#print axioms storeValue_vector128_of_write

/-- A successful byte write initializes the complete 256-bit vector value. -/
theorem storeValue_vector256_of_write {memory after : Memory} {reference : Reference}
    {bits : BitVec 256} (written :
      write memory reference (numberBytes bits.toNat 32) 1 = .ok after) :
    storeValue memory (.address reference) (.v256 bits) = .ok after := by
  simp only [storeValue, CIL.Value.hasUnspecified, Bool.false_eq_true, ite_false, referenceAt,
    checkedAt, written, Except.mapError, Bind.bind, Except.bind]
#print axioms storeValue_vector256_of_write

/-- A successful byte write initializes the complete 512-bit vector value. -/
theorem storeValue_vector512_of_write {memory after : Memory} {reference : Reference}
    {bits : BitVec 512} (written :
      write memory reference (numberBytes bits.toNat 64) 1 = .ok after) :
    storeValue memory (.address reference) (.v512 bits) = .ok after := by
  simp only [storeValue, CIL.Value.hasUnspecified, Bool.false_eq_true, ite_false, referenceAt,
    checkedAt, written, Except.mapError, Bind.bind, Except.bind]
#print axioms storeValue_vector512_of_write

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
#print axioms loadValue_of_read
#print axioms load_scalar_of_read
#print axioms load_local_word64_of_read
#print axioms store_local_word64
#print axioms store_word64

end CIL.Safety
