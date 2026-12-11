import CIL.Safety.CallingTransport
import CIL.Safety.AggregateFields

/-!
# By-reference argument facts

`ValidCall` supplies named access evidence for arbitrary, possibly overlapping argument ranges.
These rules derive current snapshots and field steps from that evidence. A write preserves access
through `ValidCall.after_write`; retaining an earlier snapshot still requires unchanged bytes.
-/

namespace CIL.Safety

/-- The current byte values of an argument range, without asserting permission to read them. -/
def ArgumentView.bytes (view : ArgumentView) (memory : Memory) : List (BitVec 8) :=
  (List.range view.width).map fun offset =>
    (memory.cells view.reference.allocation (view.reference.offset + offset)).bits

/-- The current unsigned word at a byte offset within an argument's snapshot. Kept irreducible
    so stepping and unification do not unfold it into `Fin`/`byteNumber` terms. -/
@[irreducible] def ArgumentView.word (view : ArgumentView) (memory : Memory) (offset : Nat) :
    CIL.W64 :=
  BitVec.ofNat 64 (byteNumber (((view.bytes memory).drop offset).take 8))

/-- Definitional equation for `ArgumentView.word` when a proof explicitly computes from bytes. -/
theorem ArgumentView.word_eq (view : ArgumentView) (memory : Memory) (offset : Nat) :
    view.word memory offset =
      BitVec.ofNat 64 (byteNumber (((view.bytes memory).drop offset).take 8)) := by
  unfold ArgumentView.word
  rfl

#print axioms ArgumentView.word_eq

/-- Any eight-byte view's decoded byte number equals its `ArgumentView.word` at offset zero. -/
theorem ArgumentView.ofNat_byteNumber_eq_word {view : ArgumentView}
    (eight : view.width = 8) (memory : Memory) :
    BitVec.ofNat 64 (byteNumber (view.bytes memory)) = view.word memory 0 := by
  rw [ArgumentView.word_eq, List.drop_zero, List.take_of_length_le]
  simp [ArgumentView.bytes, eight]

#print axioms ArgumentView.ofNat_byteNumber_eq_word

/-- Memory kept below a watermark keeps the bytes of an argument range allocated below it. -/
theorem ArgumentView.bytes_below {watermark : Nat} {before after : Memory}
    (preserved : MemoryBelow watermark before after) (view : ArgumentView)
    (old : view.reference.allocation < watermark) : view.bytes after = view.bytes before := by
  simp only [ArgumentView.bytes, preserved.cells _ old]

#print axioms ArgumentView.bytes_below

/-- Memory kept below a watermark keeps each word of an argument range allocated below it,
    so a word loaded after a private store is the word the caller passed. -/
theorem ArgumentView.word_below {watermark : Nat} {before after : Memory}
    (preserved : MemoryBelow watermark before after) (view : ArgumentView)
    (old : view.reference.allocation < watermark) (offset : Nat) :
    view.word after offset = view.word before offset := by
  simp only [ArgumentView.word_eq, view.bytes_below preserved old]

#print axioms ArgumentView.word_below

/-- Caller input bytes stay unchanged across any memory evolution preserving allocations below
    the caller's watermark. -/
theorem ValidCall.input_bytes_after_below {memory after : Memory}
    {inputs outputs : List ArgumentView} (call : ValidCall memory inputs outputs)
    (below : MemoryBelow memory.nextIdentity memory after) (input : ArgumentView)
    (member : input ∈ inputs) : input.bytes after = input.bytes memory :=
  input.bytes_below below (call.input_bound member)

#print axioms ValidCall.input_bytes_after_below

/-- Caller input words stay unchanged across any memory evolution preserving allocations below
    the caller's watermark. -/
theorem ValidCall.input_word_after_below {memory after : Memory}
    {inputs outputs : List ArgumentView} (call : ValidCall memory inputs outputs)
    (below : MemoryBelow memory.nextIdentity memory after) (input : ArgumentView)
    (member : input ∈ inputs) (offset : Nat) :
    input.word after offset = input.word memory offset :=
  input.word_below below (call.input_bound member) offset

#print axioms ValidCall.input_word_after_below

/-- Caller input bytes stay unchanged after entering a frame. -/
theorem ValidCall.input_bytes_after_enterFrame {body : CIL.Method} {args : List Value}
    {memory entered : Memory} {frame : Frame} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs)
    (setup : enterFrame body args memory = .ok (frame, entered))
    (input : ArgumentView) (member : input ∈ inputs) :
    input.bytes entered = input.bytes memory :=
  call.input_bytes_after_below (enterFrame_preserves_caller_memory _ _ _ _ _ setup) input member

#print axioms ValidCall.input_bytes_after_enterFrame

/-- Caller input words stay unchanged after entering a frame. -/
theorem ValidCall.input_word_after_enterFrame {body : CIL.Method} {args : List Value}
    {memory entered : Memory} {frame : Frame} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs)
    (setup : enterFrame body args memory = .ok (frame, entered))
    (input : ArgumentView) (member : input ∈ inputs) (offset : Nat) :
    input.word entered offset = input.word memory offset :=
  call.input_word_after_below (enterFrame_preserves_caller_memory _ _ _ _ _ setup) input member
    offset

#print axioms ValidCall.input_word_after_enterFrame

/-- A valid input's snapshot is obtained by an actual checked read. -/
theorem ValidCall.input_snapshot {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (input : ArgumentView) (member : input ∈ inputs) :
    read memory input.reference input.width 1 = .ok (input.bytes memory) := by
  obtain ⟨bytes, loaded⟩ := call.readable input member
  exact loaded.trans (congrArg Except.ok (read_result_snapshot loaded))

#print axioms ValidCall.input_snapshot

/-- A valid input reads back its caller bytes in any later memory preserving caller storage. -/
theorem ValidCall.input_snapshot_after_below {memory after : Memory}
    {inputs outputs : List ArgumentView} (call : ValidCall memory inputs outputs)
    (below : MemoryBelow memory.nextIdentity memory after) (input : ArgumentView)
    (member : input ∈ inputs) :
    read after input.reference input.width 1 = .ok (input.bytes memory) :=
  (below.read input.reference (call.input_bound member) input.width 1).trans
    (call.input_snapshot input member)

#print axioms ValidCall.input_snapshot_after_below

/-- Every input reference is formed, independently of any output alias. -/
theorem ValidCall.input_formed {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (input : ArgumentView) (member : input ∈ inputs) :
    form memory input.reference = .ok input.reference :=
  read_reference_valid _ _ _ _ _ (call.input_snapshot input member)

#print axioms ValidCall.input_formed

/-- Every output reference is formed without assuming that its bytes are initialized. -/
theorem ValidCall.output_formed {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs) :
    form memory output.reference = .ok output.reference :=
  access_reference_valid _ _ _ _ _ (call.writable output member)

#print axioms ValidCall.output_formed

/-- Every nonempty slice inside an output is writable, without requiring an initial value. -/
theorem ValidCall.output_slice {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (offset width : Nat) (positive : 0 < width) (within : offset + width ≤ output.width) :
    access memory { output.reference with offset := output.reference.offset + offset }
      width 1 true = .ok () := by
  obtain ⟨_, ready⟩ := access_requirements (call.writable output member)
  exact (ready.slice call.wellFormed offset width positive within).access

#print axioms ValidCall.output_slice

/-- Every nonempty prefix of an output is writable at its base reference. -/
theorem ValidCall.output_slice_zero {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (width : Nat) (positive : 0 < width) (within : width ≤ output.width) :
    access memory output.reference width 1 true = .ok () := by
  simpa only [Nat.add_zero] using
    call.output_slice output member 0 width positive (by simpa only [Nat.zero_add] using within)

#print axioms ValidCall.output_slice_zero

/-- Every in-bounds offset inside an output view is a formed reference. -/
theorem ValidCall.output_offset_formed {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (offset : Nat) (within : offset + 1 ≤ output.width) :
    form memory { output.reference with offset := output.reference.offset + offset } =
      .ok { output.reference with offset := output.reference.offset + offset } :=
  access_reference_valid _ _ _ _ _ (call.output_slice output member offset 1 (by decide) within)

#print axioms ValidCall.output_offset_formed

/-- Every in-bounds offset inside an input view is a formed reference. -/
theorem ValidCall.input_offset_formed {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (input : ArgumentView) (member : input ∈ inputs)
    (offset : Nat) (within : offset + 1 ≤ input.width) :
    form memory { input.reference with offset := input.reference.offset + offset } =
      .ok { input.reference with offset := input.reference.offset + offset } :=
  read_reference_valid _ _ _ _ _
    (read_slice_bytes call.wellFormed (call.input_snapshot input member) offset 1
      (by decide) within)

#print axioms ValidCall.input_offset_formed

/-- A word write initializes an output slice and keeps all argument access, including overlap.
    The checked address and write describe the actual new memory; no old contents are assumed. -/
theorem ValidCall.store_word {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (offset : Nat) (within : offset + 8 ≤ output.width) (word : CIL.W64) :
    ∃ after,
      add memory output.reference 1 (BitVec.ofNat 64 offset) =
        .ok { output.reference with offset := output.reference.offset + offset } ∧
      write memory { output.reference with offset := output.reference.offset + offset }
        (numberBytes word.toNat 8) 1 = .ok after ∧
      read after { output.reference with offset := output.reference.offset + offset } 8 1 =
        .ok (numberBytes word.toNat 8) ∧
      ValidCall after inputs outputs := by
  obtain ⟨after, written, _, readback⟩ := store_word64 word
    (call.output_slice output member offset 8 (by decide) within)
  exact ⟨after, field_address call.wellFormed (call.writable output member) (by decide) within,
    written, readback, call.after_write written⟩

#print axioms ValidCall.store_word

/-- A word write at the start of an output view initializes its first eight bytes without
    adding a zero offset and preserves all argument access. -/
theorem ValidCall.store_word_zero {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (within : 8 ≤ output.width) (word : CIL.W64) :
    ∃ after,
      write memory output.reference (numberBytes word.toNat 8) 1 = .ok after ∧
      read after output.reference 8 1 = .ok (numberBytes word.toNat 8) ∧
      ValidCall after inputs outputs := by
  have ready : access memory output.reference 8 1 true = .ok () := by
    simpa using call.output_slice output member 0 8 (by decide) (by simpa using within)
  obtain ⟨after, written, _, readback⟩ := store_word64 word ready
  exact ⟨after, written, readback, call.after_write written⟩

#print axioms ValidCall.store_word_zero

/-- An in-range word field loads from the current input snapshot. Both address formation and
    the read are checked; no input/output separation is assumed. -/
theorem ValidCall.input_word_step {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (input : ArgumentView) (member : input ∈ inputs)
    (index : Fin (input.width / 8)) (body : CIL.Method) (operand : Extraction.FieldRef)
    (shape : body.fieldShape operand = .value (8 * index.val) 8 false)
    (pc : Nat) (args : List Value) (frame : Frame) (rest : List Value) :
    step body (.ldfld operand) pc args frame
      (.reference (.address input.reference) :: rest) memory =
      .ok (.next (pc + 1) (.scalar (.i64 (input.word memory (8 * index.val))) :: rest)
        frame memory) := by
  have length : (input.bytes memory).length = input.width := by simp [ArgumentView.bytes]
  have loaded := call.input_snapshot input member
  rw [← length] at loaded
  rw [ArgumentView.word_eq]
  exact step_ldfld_unsigned_home (field := { offset := 8 * index.val, width := 8 })
    call.wellFormed loaded (by have := index.isLt; simp only [length]; omega)
    (show ScalarWidth 8 by decide) body operand shape pc args frame rest

#print axioms ValidCall.input_word_step

/-- Reading an aligned 8-byte word field from an input after frame entry (or any `MemoryBelow`
    keeping allocations below `memory.nextIdentity`) produces the caller's `input.word memory`. -/
theorem ValidCall.input_word_step_after_below {memory after : Memory}
    {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs)
    (below : MemoryBelow memory.nextIdentity memory after) (formed : after.WellFormed)
    (input : ArgumentView) (member : input ∈ inputs)
    (index : Fin (input.width / 8)) (body : CIL.Method) (operand : Extraction.FieldRef)
    (shape : body.fieldShape operand = .value (8 * index.val) 8 false)
    (pc : Nat) (args : List Value) (frame : Frame) (rest : List Value) :
    step body (.ldfld operand) pc args frame
      (.reference (.address input.reference) :: rest) after =
      .ok (.next (pc + 1) (.scalar (.i64 (input.word memory (8 * index.val))) :: rest)
        frame after) := by
  have length : (input.bytes memory).length = input.width := by simp [ArgumentView.bytes]
  have loaded : read after input.reference input.width 1 = .ok (input.bytes memory) := by
    rw [below.read input.reference (call.input_bound member) input.width 1]
    exact call.input_snapshot input member
  rw [← length] at loaded
  rw [ArgumentView.word_eq]
  exact step_ldfld_unsigned_home (field := { offset := 8 * index.val, width := 8 })
    formed loaded (by have := index.isLt; simp only [length]; omega)
    (show ScalarWidth 8 by decide) body operand shape pc args frame rest

#print axioms ValidCall.input_word_step_after_below

/-- The snapshot byte list of an argument view has length `view.width`. -/
@[simp] theorem ArgumentView.bytes_length (view : ArgumentView) (memory : Memory) :
    (view.bytes memory).length = view.width := by
  simp [ArgumentView.bytes]

/-- An 8-byte word inside a valid input reads back as
    `numberBytes (input.word memory offset).toNat 8`. -/
theorem ValidCall.input_word_read {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (input : ArgumentView) (member : input ∈ inputs)
    (offset : Nat) (within : offset + 8 ≤ input.width) :
    read memory { input.reference with offset := input.reference.offset + offset } 8 1 =
      .ok (numberBytes (input.word memory offset).toNat 8) := by
  have sliced := read_slice_bytes call.wellFormed (call.input_snapshot input member)
    offset 8 (by decide) within
  have sliceLen : (((input.bytes memory).drop offset).take 8).length = 8 := by
    simp [ArgumentView.bytes_length]; omega
  have bound : byteNumber (((input.bytes memory).drop offset).take 8) < 2 ^ 64 := by
    have h := byteNumber_lt (((input.bytes memory).drop offset).take 8)
    rw [sliceLen] at h
    exact lt_of_lt_of_eq h (by decide)
  have roundTrip := numberBytes_byteNumber (((input.bytes memory).drop offset).take 8)
  rw [sliceLen] at roundTrip
  rw [ArgumentView.word_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, roundTrip]
  exact sliced

/-- The leading 8-byte word of a valid input reads back at `input.reference`. -/
theorem ValidCall.input_word_read_zero {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (input : ArgumentView) (member : input ∈ inputs)
    (within : 8 ≤ input.width) :
    read memory input.reference 8 1 =
      .ok (numberBytes (input.word memory 0).toNat 8) := by
  simpa using call.input_word_read input member 0 (by omega)

/-- An 8-byte word of a caller's valid input keeps reading as `input.word memory offset` across
    any `MemoryBelow memory.nextIdentity memory after`. -/
theorem ValidCall.input_word_read_after_below {memory after : Memory}
    {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs)
    (below : MemoryBelow memory.nextIdentity memory after)
    (input : ArgumentView) (member : input ∈ inputs)
    (offset : Nat) (within : offset + 8 ≤ input.width) :
    read after { input.reference with offset := input.reference.offset + offset } 8 1 =
      .ok (numberBytes (input.word memory offset).toNat 8) := by
  have old : ({ input.reference with offset := input.reference.offset + offset }).allocation <
      memory.nextIdentity := call.input_bound member
  exact (below.read _ old 8 1).trans (call.input_word_read input member offset within)

/-- The leading 8-byte word of a caller's valid input keeps reading at `input.reference` across
    any `MemoryBelow memory.nextIdentity memory after`. -/
theorem ValidCall.input_word_read_zero_after_below {memory after : Memory}
    {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs)
    (below : MemoryBelow memory.nextIdentity memory after)
    (input : ArgumentView) (member : input ∈ inputs) (within : 8 ≤ input.width) :
    read after input.reference 8 1 =
      .ok (numberBytes (input.word memory 0).toNat 8) :=
  (below.read input.reference (call.input_bound member) 8 1).trans
    (call.input_word_read_zero input member within)

#print axioms ValidCall.input_word_read
#print axioms ValidCall.input_word_read_zero
#print axioms ValidCall.input_word_read_after_below
#print axioms ValidCall.input_word_read_zero_after_below

/-- A valid input's readback in `numberBytes (byteNumber ...) width` form, matching the
    encoding expected by vector `ldobj` step rules. -/
theorem ValidCall.input_encoded_read {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (input : ArgumentView) (member : input ∈ inputs) :
    read memory input.reference input.width 1 =
      .ok (numberBytes (byteNumber (input.bytes memory)) input.width) := by
  have loaded := call.input_snapshot input member
  have roundTrip := numberBytes_byteNumber (input.bytes memory)
  rw [ArgumentView.bytes_length] at roundTrip
  rwa [← roundTrip] at loaded

/-- A 16-byte valid input's readback encoded as its 128-bit vector value. -/
theorem ValidCall.input_vector128_read {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (input : ArgumentView) (member : input ∈ inputs)
    (sized : input.width = 16) :
    read memory input.reference 16 1 =
      .ok (numberBytes (BitVec.ofNat 128 (byteNumber (input.bytes memory))).toNat 16) := by
  have encoded := call.input_encoded_read input member
  have bound : byteNumber (input.bytes memory) < 2 ^ 128 := by
    have h := byteNumber_lt (input.bytes memory)
    rw [ArgumentView.bytes_length, sized] at h
    exact lt_of_lt_of_eq h (by decide)
  rw [sized] at encoded
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] using encoded

/-- A 32-byte valid input's readback encoded as its 256-bit vector value. -/
theorem ValidCall.input_vector256_read {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (input : ArgumentView) (member : input ∈ inputs)
    (sized : input.width = 32) :
    read memory input.reference 32 1 =
      .ok (numberBytes (BitVec.ofNat 256 (byteNumber (input.bytes memory))).toNat 32) := by
  have encoded := call.input_encoded_read input member
  have bound : byteNumber (input.bytes memory) < 2 ^ 256 := by
    have h := byteNumber_lt (input.bytes memory)
    rw [ArgumentView.bytes_length, sized] at h
    exact lt_of_lt_of_eq h (by decide)
  rw [sized] at encoded
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] using encoded

/-- Packing the two 64-bit words of a 16-byte argument view recovers its 128-bit integer value. -/
theorem ArgumentView.pack128_eq_ofNat (view : ArgumentView) (memory : Memory)
    (sized : view.width = 16) :
    CIL.Vector.pack128 (view.word memory 0) (view.word memory 8) =
      BitVec.ofNat 128 (byteNumber (view.bytes memory)) := by
  have len : (view.bytes memory).length = 16 := by rw [ArgumentView.bytes_length, sized]
  have split : view.bytes memory =
      ((view.bytes memory).drop 0).take 8 ++ ((view.bytes memory).drop 8).take 8 := by
    have d1 : ((view.bytes memory).drop 8).take 8 = (view.bytes memory).drop 8 :=
      List.take_of_length_le (by simp [len])
    rw [List.drop_zero, d1, List.take_append_drop]
  have len0 : (((view.bytes memory).drop 0).take 8).length = 8 := by simp [len]
  have len1 : (((view.bytes memory).drop 8).take 8).length = 8 := by simp [len]
  have b0 : byteNumber (((view.bytes memory).drop 0).take 8) < 2 ^ 64 := by
    have h := byteNumber_lt (((view.bytes memory).drop 0).take 8)
    rw [len0] at h; exact lt_of_lt_of_eq h (by decide)
  have b1 : byteNumber (((view.bytes memory).drop 8).take 8) < 2 ^ 64 := by
    have h := byteNumber_lt (((view.bytes memory).drop 8).take 8)
    rw [len1] at h; exact lt_of_lt_of_eq h (by decide)
  have bAll : byteNumber (view.bytes memory) < 2 ^ 128 := by
    have h := byteNumber_lt (view.bytes memory)
    rw [len] at h; exact lt_of_lt_of_eq h (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [CIL.Vector.pack128, ArgumentView.word_eq, ArgumentView.word_eq,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt b0, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt bAll]
  conv => rhs; rw [split, byteNumber_append, len0]
  have powEq : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rw [powEq]
  omega

/-- Packing the four 64-bit words of a 32-byte argument view recovers its 256-bit integer value. -/
theorem ArgumentView.pack256_eq_ofNat (view : ArgumentView) (memory : Memory)
    (sized : view.width = 32) :
    CIL.Vector.pack256 (view.word memory 0) (view.word memory 8)
        (view.word memory 16) (view.word memory 24) =
      BitVec.ofNat 256 (byteNumber (view.bytes memory)) := by
  have len : (view.bytes memory).length = 32 := by rw [ArgumentView.bytes_length, sized]
  let bs := view.bytes memory
  let c0 := (bs.drop 0).take 8
  let c1 := (bs.drop 8).take 8
  let c2 := (bs.drop 16).take 8
  let c3 := (bs.drop 24).take 8
  have l0 : c0.length = 8 := by simp [c0, bs, len]
  have l1 : c1.length = 8 := by simp [c1, bs, len]
  have l2 : c2.length = 8 := by simp [c2, bs, len]
  have l3 : c3.length = 8 := by simp [c3, bs, len]
  have split : bs = (c0 ++ c1) ++ (c2 ++ c3) := by
    have s0 : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
    have s1 : bs.take 16 = c0 ++ c1 := by
      have := (List.take_append_drop 8 (bs.take 16)).symm
      rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take] at this
      simpa [c0, c1] using this
    have s2 : bs.drop 16 = c2 ++ c3 := by
      have := (List.take_append_drop 8 (bs.drop 16)).symm
      rw [List.drop_drop] at this
      have d3 : bs.drop (16 + 8) = c3 := by
        simp [c3, List.take_of_length_le (show (bs.drop 24).length ≤ 8 by simp [bs, len])]
      simpa [c2, d3] using this
    rw [s0, s1, s2]
  have b0 : byteNumber c0 < 2 ^ 64 := by
    have h := byteNumber_lt c0; rw [l0] at h; exact lt_of_lt_of_eq h (by decide)
  have b1 : byteNumber c1 < 2 ^ 64 := by
    have h := byteNumber_lt c1; rw [l1] at h; exact lt_of_lt_of_eq h (by decide)
  have b2 : byteNumber c2 < 2 ^ 64 := by
    have h := byteNumber_lt c2; rw [l2] at h; exact lt_of_lt_of_eq h (by decide)
  have b3 : byteNumber c3 < 2 ^ 64 := by
    have h := byteNumber_lt c3; rw [l3] at h; exact lt_of_lt_of_eq h (by decide)
  have bAll : byteNumber bs < 2 ^ 256 := by
    have h := byteNumber_lt bs; rw [show bs.length = 32 from len] at h
    exact lt_of_lt_of_eq h (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [CIL.Vector.pack256,
    ArgumentView.word_eq, ArgumentView.word_eq, ArgumentView.word_eq, ArgumentView.word_eq,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt b0, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2,
    Nat.mod_eq_of_lt b3, Nat.mod_eq_of_lt bAll]
  change ((byteNumber c3 * 2 ^ 64 + byteNumber c2) * 2 ^ 128 +
      (byteNumber c1 * 2 ^ 64 + byteNumber c0)) = byteNumber bs
  conv => rhs; rw [split, byteNumber_append, byteNumber_append,
    byteNumber_append, List.length_append, l0, l1, l2]
  have p8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  have p16 : (256 : Nat) ^ (8 + 8) = 2 ^ 128 := by decide
  rw [p8, p16]
  have h1 : (byteNumber c3 * 2 ^ 64 + byteNumber c2) * 2 ^ 128 =
      2 ^ 128 * (byteNumber c2 + 2 ^ 64 * byteNumber c3) := by
    rw [Nat.mul_comm, Nat.mul_comm (byteNumber c3), Nat.add_comm]
  have h2 : byteNumber c1 * 2 ^ 64 + byteNumber c0 =
      byteNumber c0 + 2 ^ 64 * byteNumber c1 := by
    rw [Nat.mul_comm, Nat.add_comm]
  rw [h1, h2, Nat.add_comm]

/-- A 16-byte valid input's readback encoded as `pack128` of its two 64-bit words. -/
theorem ValidCall.input_vector128_pack_read {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (input : ArgumentView) (member : input ∈ inputs)
    (sized : input.width = 16) :
    read memory input.reference 16 1 =
      .ok (numberBytes
        (CIL.Vector.pack128 (input.word memory 0) (input.word memory 8)).toNat 16) := by
  rw [input.pack128_eq_ofNat memory sized]
  exact call.input_vector128_read input member sized

/-- A 32-byte valid input's readback encoded as `pack256` of its four 64-bit words. -/
theorem ValidCall.input_vector256_pack_read {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (input : ArgumentView) (member : input ∈ inputs)
    (sized : input.width = 32) :
    read memory input.reference 32 1 =
      .ok (numberBytes (CIL.Vector.pack256 (input.word memory 0) (input.word memory 8)
        (input.word memory 16) (input.word memory 24)).toNat 32) := by
  rw [input.pack256_eq_ofNat memory sized]
  exact call.input_vector256_read input member sized

#print axioms ArgumentView.bytes_length
#print axioms ValidCall.input_encoded_read
#print axioms ValidCall.input_vector128_read
#print axioms ValidCall.input_vector256_read
#print axioms ArgumentView.pack128_eq_ofNat
#print axioms ArgumentView.pack256_eq_ofNat
#print axioms ValidCall.input_vector128_pack_read
#print axioms ValidCall.input_vector256_pack_read

/-- `initobj` on a valid output view of exact width `size` zeroes its bytes, preserves
    `ValidCall`, and yields the step, `write`, and zero-byte readback equations. -/
theorem ValidCall.initobj_output {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (reference : Reference) (size : Nat)
    (member : ArgumentView.mk reference size ∈ outputs) :
    ∃ after,
      (∀ (body : CIL.Method) (type : Extraction.TypeExpr),
        (body.valueShape type).size? = some size →
        ∀ pc args frame rest,
          step body (.initobj type) pc args frame
            (.reference (.address reference) :: rest) memory =
            .ok (.next (pc + 1) rest frame after)) ∧
      write memory reference (List.replicate size 0) 1 = .ok after ∧
      read after reference size 1 = .ok (List.replicate size 0) ∧
      ValidCall after inputs outputs := by
  have writable : access memory reference size 1 true = .ok () :=
    call.writable ⟨reference, size⟩ member
  obtain ⟨after, stepped, written, readback⟩ := step_initobj_home writable
  exact ⟨after, stepped, written, readback, call.after_write written⟩

#print axioms ValidCall.initobj_output

/-- Storing `bytes` at `offset` within a valid output view preserves `ValidCall` and provides
    the `add`, `write`, and `read` equations for displaced `stobj` and `stind` stepping. -/
theorem ValidCall.store_bytes {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (offset : Nat) (bytes : List (BitVec 8)) (nonempty : 0 < bytes.length)
    (within : offset + bytes.length ≤ output.width) :
    ∃ after,
      add memory output.reference 1 (BitVec.ofNat 64 offset) =
        .ok { output.reference with offset := output.reference.offset + offset } ∧
      write memory { output.reference with offset := output.reference.offset + offset }
        bytes 1 = .ok after ∧
      read after { output.reference with offset := output.reference.offset + offset }
        bytes.length 1 = .ok bytes ∧
      ValidCall after inputs outputs := by
  have ready := call.output_slice output member offset bytes.length nonempty within
  obtain ⟨after, written⟩ := write_succeeds ready
  exact ⟨after, field_address call.wellFormed (call.writable output member) nonempty within,
    written, write_readback _ _ _ _ _ written, call.after_write written⟩

/-- Storing `bytes` at offset 0 of a valid output view uses the bare reference without an
    `offset + 0` projection, matching `stobj` on output references directly. -/
theorem ValidCall.store_bytes_zero {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (bytes : List (BitVec 8)) (nonempty : 0 < bytes.length)
    (within : bytes.length ≤ output.width) :
    ∃ after,
      write memory output.reference bytes 1 = .ok after ∧
      read after output.reference bytes.length 1 = .ok bytes ∧
      ValidCall after inputs outputs := by
  have ready : access memory output.reference bytes.length 1 true = .ok () := by
    simpa using call.output_slice output member 0 bytes.length nonempty (by simpa using within)
  obtain ⟨after, written⟩ := write_succeeds ready
  exact ⟨after, written, write_readback _ _ _ _ _ written, call.after_write written⟩

/-- Element pointer arithmetic (`Unsafe.Add`) by `count` elements of `elementSize` bytes inside a
    valid input view succeeds and yields `{ input.reference with offset := ... }`. -/
theorem ValidCall.input_element_add {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (input : ArgumentView) (member : input ∈ inputs)
    (elementSize count : Nat) (positive : 0 < elementSize)
    (within : elementSize * count + elementSize ≤ input.width) :
    add memory input.reference elementSize (BitVec.ofNat 64 count) =
      .ok { input.reference with offset := input.reference.offset + elementSize * count } := by
  obtain ⟨_, loaded⟩ := call.readable input member
  exact add_slice_of_read call.wellFormed loaded elementSize count positive within

/-- Element pointer arithmetic (`Unsafe.Add`) by `count` elements of `elementSize` bytes inside a
    valid output view succeeds and yields `{ output.reference with offset := ... }`. -/
theorem ValidCall.output_element_add {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (elementSize count : Nat) (positive : 0 < elementSize)
    (within : elementSize * count + elementSize ≤ output.width) :
    add memory output.reference elementSize (BitVec.ofNat 64 count) =
      .ok { output.reference with offset := output.reference.offset + elementSize * count } := by
  obtain ⟨_, requirements⟩ := access_requirements (call.writable output member)
  exact requirements.add_slice call.wellFormed elementSize count elementSize positive within

/-- Taking the address of a field of width `width` at `offset` inside a valid output view
    (`ldflda`) succeeds and yields `{ output.reference with offset := ... + offset }`. -/
theorem ValidCall.output_field_address {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (offset width : Nat) (positive : 0 < width) (within : offset + width ≤ output.width) :
    add memory output.reference 1 (BitVec.ofNat 64 offset) =
      .ok { output.reference with offset := output.reference.offset + offset } :=
  field_address call.wellFormed (call.writable output member) positive within

/-- A span over the first `count` elements of `width` bytes of an output view validates. -/
theorem ValidCall.output_span_validate {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (writable : Bool) {count width : Nat} (within : count * width ≤ output.width := by simp)
    (nonempty : 0 < count := by decide) (positive : 0 < width := by decide)
    (wide : width < 2 ^ 64 := by decide) (short : count < 2 ^ 31 := by decide) :
    SpanView.validate ⟨.address output.reference, count, width, writable⟩ memory = .ok () :=
  SpanView.validate_of_access call.wellFormed
    (call.output_slice_zero output member (count * width) (Nat.mul_pos nonempty positive) within)
    ⟨positive, wide⟩ short

/-- A span home over the first `count` elements of an output view loads as that view. -/
theorem ValidCall.output_span_load {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (writable : Bool) {count width : Nat} (within : count * width ≤ output.width := by simp)
    (nonempty : 0 < count := by decide) (positive : 0 < width := by decide)
    (wide : width < 2 ^ 64 := by decide) (short : count < 2 ^ 31 := by decide) :
    loadLocal memory
        (.span width writable (some ⟨.address output.reference, count, width, writable⟩)) =
      .ok (.bufferSpan ⟨.address output.reference, count, width, writable⟩) :=
  loadLocal_span memory _ width writable
    (call.output_span_validate output member writable within nonempty positive wide short) rfl rfl

/-- Element `index` of a span over the first `count` elements of an output view is the output
    reference advanced by `index * width` bytes. -/
theorem ValidCall.output_span_element {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (writable : Bool) {count width : Nat} (index : Nat) (bound : index < count)
    (within : count * width ≤ output.width := by simp) (positive : 0 < width := by decide)
    (wide : width < 2 ^ 64 := by decide) (short : count < 2 ^ 31 := by decide) :
    SpanView.element ⟨.address output.reference, count, width, writable⟩ memory index =
      .ok { output.reference with offset := output.reference.offset + index * width } := by
  have fits : index * width + width ≤ count * width := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right width (Nat.succ_le_of_lt bound)
  have formed := call.output_offset_formed output member (index * width) (by omega)
  simp only [SpanView.element, bound, formed,
    call.output_span_validate output member writable within (by omega) positive wide short]
  rfl

#print axioms ValidCall.store_bytes
#print axioms ValidCall.store_bytes_zero

/-- Writing a `numberBytes` payload at an offset within an output view records a literal-width
    readback without requiring `List.length` simplification. -/
theorem ValidCall.store_numberBytes {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (offset number width : Nat) (nonempty : 0 < width) (within : offset + width ≤ output.width) :
    ∃ after,
      add memory output.reference 1 (BitVec.ofNat 64 offset) =
        .ok { output.reference with offset := output.reference.offset + offset } ∧
      write memory { output.reference with offset := output.reference.offset + offset }
        (numberBytes number width) 1 = .ok after ∧
      read after { output.reference with offset := output.reference.offset + offset }
        width 1 = .ok (numberBytes number width) ∧
      ValidCall after inputs outputs := by
  have len : (numberBytes number width).length = width := numberBytes_length number width
  obtain ⟨after, addressed, written, readback, retained⟩ :=
    call.store_bytes output member offset (numberBytes number width)
      (len.symm ▸ nonempty) (len.symm ▸ within)
  exact ⟨after, addressed, written, by rwa [len] at readback, retained⟩

/-- Writing a `numberBytes` payload at the start of an output view records a literal-width
    readback without adding a zero offset or requiring `List.length` simplification. -/
theorem ValidCall.store_numberBytes_zero {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (output : ArgumentView) (member : output ∈ outputs)
    (number width : Nat) (nonempty : 0 < width) (within : width ≤ output.width) :
    ∃ after,
      write memory output.reference (numberBytes number width) 1 = .ok after ∧
      read after output.reference width 1 = .ok (numberBytes number width) ∧
      ValidCall after inputs outputs := by
  have len : (numberBytes number width).length = width := numberBytes_length number width
  obtain ⟨after, written, readback, retained⟩ :=
    call.store_bytes_zero output member (numberBytes number width)
      (len.symm ▸ nonempty) (len.symm ▸ within)
  exact ⟨after, written, by rwa [len] at readback, retained⟩

#print axioms ValidCall.store_numberBytes
#print axioms ValidCall.store_numberBytes_zero
#print axioms ValidCall.input_element_add
#print axioms ValidCall.output_element_add
#print axioms ValidCall.output_field_address
#print axioms ValidCall.output_span_validate
#print axioms ValidCall.output_span_load
#print axioms ValidCall.output_span_element

end CIL.Safety
