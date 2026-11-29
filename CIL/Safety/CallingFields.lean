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

/-- A valid input's snapshot is obtained by an actual checked read. -/
theorem ValidCall.input_snapshot {memory : Memory} {inputs outputs : List ArgumentView}
    (call : ValidCall memory inputs outputs) (input : ArgumentView) (member : input ∈ inputs) :
    read memory input.reference input.width 1 = .ok (input.bytes memory) := by
  obtain ⟨bytes, loaded⟩ := call.readable input member
  exact loaded.trans (congrArg Except.ok (read_result_snapshot loaded))

#print axioms ValidCall.input_snapshot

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

end CIL.Safety
