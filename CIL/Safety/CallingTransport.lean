import CIL.Safety.Calling
import CIL.Safety.AccessBelow
import CIL.Safety.FrameMemoryBelow
import CIL.Safety.MethodContract

/-!
# Transporting call entry requirements

`ValidCall` holds of one memory; these lemmas carry it to a later memory, so a caller can
pass the same buffers again after its own writes, after entering a frame, after memory that
keeps every old allocation's access (`AccessBelow`), and after a call confined to a
footprint the inputs lie apart from. `ValidCall.mono` drops buffers, and
`ValidCall.input_bound` / `ValidCall.output_bound` give the identity bound those
transport premises name.
-/

namespace CIL.Safety

/-- Every input buffer lies in an allocation that exists before `memory.nextIdentity`. -/
theorem ValidCall.input_bound {memory : Memory} {inputs outputs : List ArgumentView}
    (valid : ValidCall memory inputs outputs) {input : ArgumentView} (member : input ∈ inputs) :
    input.reference.allocation < memory.nextIdentity := by
  obtain ⟨bytes, loaded⟩ := valid.readable input member
  exact valid.wellFormed.access_bound (read_access loaded)

/-- Every output buffer lies in an allocation that exists before `memory.nextIdentity`. -/
theorem ValidCall.output_bound {memory : Memory} {inputs outputs : List ArgumentView}
    (valid : ValidCall memory inputs outputs) {output : ArgumentView}
    (member : output ∈ outputs) :
    output.reference.allocation < memory.nextIdentity :=
  valid.wellFormed.access_bound (valid.writable output member)

/-- A call valid for some buffers is valid for any of them. -/
theorem ValidCall.mono {memory : Memory}
    {inputs outputs fewerInputs fewerOutputs : List ArgumentView}
    (valid : ValidCall memory inputs outputs)
    (inputsCovered : ∀ input ∈ fewerInputs, input ∈ inputs)
    (outputsCovered : ∀ output ∈ fewerOutputs, output ∈ outputs) :
    ValidCall memory fewerInputs fewerOutputs :=
  ⟨valid.wellFormed, fun input member => valid.readable input (inputsCovered input member),
    fun output member => valid.writable output (outputsCovered output member)⟩

/-- Well-formed memory that keeps the descriptors, authority and initialization of every
    allocation older than `memory.nextIdentity` keeps the call valid; byte values may change. -/
theorem ValidCall.after_below {memory result : Memory} {inputs outputs : List ArgumentView}
    {watermark : Nat} (valid : ValidCall memory inputs outputs)
    (retained : AccessBelow watermark memory result) (covers : memory.nextIdentity ≤ watermark)
    (formed : result.WellFormed) : ValidCall result inputs outputs := by
  have old : ∀ {id}, id < memory.nextIdentity → id < watermark :=
    fun bound => Nat.lt_of_lt_of_le bound covers
  refine ⟨formed, fun input member => ?_, fun output member => ?_⟩
  · obtain ⟨bytes, loaded⟩ := valid.readable input member
    exact retained.readable loaded (old (valid.input_bound member))
  · exact retained.access (valid.writable output member) (old (valid.output_bound member))

/-- Issuing an activation keeps the caller's input and output buffers valid. -/
theorem ValidCall.enterActivation {memory : Memory} {inputs outputs : List ArgumentView}
    (valid : ValidCall memory inputs outputs) : ValidCall memory.enterActivation inputs outputs :=
  valid.after_below memory.enterActivation_setup.below.accessBelow (Nat.le_refl _)
    (memory.enterActivation_setup.wellFormed valid.wellFormed)
#print axioms ValidCall.enterActivation

/-- A checked write keeps the call valid, even one into an input or output buffer: it
    revokes no authority and clears no initialized byte. -/
theorem ValidCall.after_write {memory result : Memory} {inputs outputs : List ArgumentView}
    {reference : Reference} {bytes : List (BitVec 8)} {alignment : Nat}
    (valid : ValidCall memory inputs outputs)
    (written : write memory reference bytes alignment = .ok result) :
    ValidCall result inputs outputs :=
  valid.after_below (write_preserves_access_below written memory.nextIdentity) (Nat.le_refl _)
    (write_preserves_wellFormed _ _ _ _ _ valid.wellFormed written)

/-- Entering a frame keeps the caller's call valid: it only adds fresh allocations. -/
theorem ValidCall.after_enterFrame {memory entered : Memory}
    {inputs outputs : List ArgumentView}
    {body : CIL.Method} {args : List Value} {frame : Frame}
    (valid : ValidCall memory inputs outputs)
    (setup : enterFrame body args memory = .ok (frame, entered)) :
    ValidCall entered inputs outputs :=
  valid.after_below (enterFrame_preserves_caller_memory _ _ _ _ _ setup).accessBelow
    (Nat.le_refl _) (enterFrame_preserves_wellFormed _ _ _ _ _ valid.wellFormed setup)

/-- A call confined to `footprint` keeps the call valid for inputs apart from the footprint;
    inside it `Confined` fixes neither bytes nor read authority, so those inputs are
    excluded. Outputs need no premise, since `Confined` keeps write authority everywhere. -/
theorem ValidCall.after_confined {memory result : Memory} {inputs outputs : List ArgumentView}
    {footprint : List (Reference × Nat)} (valid : ValidCall memory inputs outputs)
    (framed : Confined footprint memory result) (formed : result.WellFormed)
    (apart : ∀ input ∈ inputs, ∀ entry ∈ footprint, Apart input.reference input.width entry) :
    ValidCall result inputs outputs := by
  refine ⟨formed, fun input member => ?_, fun output member => ?_⟩
  · obtain ⟨bytes, loaded⟩ := valid.readable input member
    exact ⟨bytes, framed.read_apart valid.wellFormed loaded (apart input member)⟩
  · exact (framed.access_write _ (valid.output_bound member) _ _).trans
      (valid.writable output member)

/-- An empty-buffer `ValidCall` follows immediately from `memory.WellFormed`. -/
theorem ValidCall.of_wellFormed {memory : Memory} (formed : memory.WellFormed) :
    ValidCall memory [] [] :=
  ⟨formed, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- Prepend a readable buffer (proved via `read memory reference width 1 = .ok bytes`) to an
    existing `ValidCall`, such as when passing a stored local home to a callee. -/
theorem ValidCall.with_readable_input {memory : Memory} {inputs outputs : List ArgumentView}
    (valid : ValidCall memory inputs outputs) {reference : Reference} {width : Nat}
    {bytes : List (BitVec 8)} (loaded : read memory reference width 1 = .ok bytes) :
    ValidCall memory (⟨reference, width⟩ :: inputs) outputs := by
  refine ⟨valid.wellFormed, fun input member => ?_, valid.writable⟩
  rcases List.mem_cons.mp member with rfl | tail
  · exact ⟨bytes, loaded⟩
  · exact valid.readable input tail

/-- Prepend a writable buffer (`access memory reference width 1 true = .ok ()`) to an existing
    `ValidCall`, such as when passing a private output home to a callee. -/
theorem ValidCall.with_writable_output {memory : Memory} {inputs outputs : List ArgumentView}
    (valid : ValidCall memory inputs outputs) {reference : Reference} {width : Nat}
    (ready : access memory reference width 1 true = .ok ()) :
    ValidCall memory inputs (⟨reference, width⟩ :: outputs) := by
  refine ⟨valid.wellFormed, valid.readable, fun output member => ?_⟩
  rcases List.mem_cons.mp member with rfl | tail
  · exact ready
  · exact valid.writable output tail

#print axioms ValidCall.input_bound
#print axioms ValidCall.output_bound
#print axioms ValidCall.mono
#print axioms ValidCall.of_wellFormed
#print axioms ValidCall.with_readable_input
#print axioms ValidCall.with_writable_output
#print axioms ValidCall.after_below
#print axioms ValidCall.after_write
#print axioms ValidCall.after_enterFrame
#print axioms ValidCall.after_confined

/-- Drop all input views from a `ValidCall`, keeping its well-formedness and output write
    authority so output writability transports across any `Confined` call without apartness. -/
theorem ValidCall.outputs_only {memory : Memory} {inputs outputs : List ArgumentView}
    (valid : ValidCall memory inputs outputs) :
    ValidCall memory [] outputs :=
  ⟨valid.wellFormed, (fun _ member => nomatch member), valid.writable⟩

#print axioms ValidCall.outputs_only

/-- Every input reference passes `checkedValue` unchanged. -/
theorem ValidCall.checked_input {memory : Memory} {inputs outputs : List ArgumentView}
    (valid : ValidCall memory inputs outputs) {input : ArgumentView} (member : input ∈ inputs) :
    checkedValue memory (.reference (.address input.reference)) =
      .ok (.reference (.address input.reference)) := by
  obtain ⟨bytes, loaded⟩ := valid.readable input member
  have formed := read_reference_valid _ _ _ _ _ loaded
  simp [checkedValue, formValue, checkedAt, formed, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

/-- Every input read-only reference passes `checkedValue` unchanged. -/
theorem ValidCall.checked_input_readOnly {memory : Memory} {inputs outputs : List ArgumentView}
    (valid : ValidCall memory inputs outputs) {input : ArgumentView} (member : input ∈ inputs) :
    checkedValue memory (.readOnlyReference (.address input.reference)) =
      .ok (.readOnlyReference (.address input.reference)) := by
  obtain ⟨bytes, loaded⟩ := valid.readable input member
  have formed := read_reference_valid _ _ _ _ _ loaded
  simp [checkedValue, formValue, checkedAt, formed, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

/-- Every output reference passes `checkedValue` unchanged. -/
theorem ValidCall.checked_output {memory : Memory} {inputs outputs : List ArgumentView}
    (valid : ValidCall memory inputs outputs) {output : ArgumentView} (member : output ∈ outputs) :
    checkedValue memory (.reference (.address output.reference)) =
      .ok (.reference (.address output.reference)) := by
  have formed := access_reference_valid _ _ _ _ _ (valid.writable output member)
  simp [checkedValue, formValue, checkedAt, formed, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

/-- An argument list whose every element checks unchanged under `checkedValue` satisfies
    `WP.enter`'s `checked` premise. Combine with `ValidCall.checked_input`,
    `ValidCall.checked_output` and `rfl` on numeric scalars. -/
theorem ValidCall.checked_args {memory : Memory} {args : List Value}
    (each : ∀ value ∈ args, checkedValue memory value = .ok value) :
    args.mapM (checkedValue memory) = .ok args := by
  induction args with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.mapM_cons, each head (List.mem_cons_self),
      ih (fun value member => each value (List.mem_cons_of_mem _ member)),
      Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- An input reference stays formed across any memory keeping allocations below
    `memory.nextIdentity` (such as `EntryMemory.kept`). -/
theorem ValidCall.input_formed_after_below {memory after : Memory}
    {inputs outputs : List ArgumentView}
    (valid : ValidCall memory inputs outputs)
    (below : MemoryBelow memory.nextIdentity memory after)
    (input : ArgumentView) (member : input ∈ inputs) :
    form after input.reference = .ok input.reference := by
  obtain ⟨bytes, loaded⟩ := valid.readable input member
  exact (below.form input.reference (valid.input_bound member)).trans
    (read_reference_valid _ _ _ _ _ loaded)

/-- An output reference stays formed across any memory keeping allocations below
    `memory.nextIdentity` (such as `EntryMemory.kept`). -/
theorem ValidCall.output_formed_after_below {memory after : Memory}
    {inputs outputs : List ArgumentView}
    (valid : ValidCall memory inputs outputs)
    (below : MemoryBelow memory.nextIdentity memory after)
    (output : ArgumentView) (member : output ∈ outputs) :
    form after output.reference = .ok output.reference :=
  (below.form output.reference (valid.output_bound member)).trans
    (access_reference_valid _ _ _ _ _ (valid.writable output member))

/-- Memory keeping allocations below `memory.nextIdentity` preserves `ValidCall` when the
    resulting memory is well formed. -/
theorem ValidCall.after_memoryBelow {memory after : Memory}
    {inputs outputs : List ArgumentView}
    (valid : ValidCall memory inputs outputs)
    (below : MemoryBelow memory.nextIdentity memory after)
    (formed : after.WellFormed) : ValidCall after inputs outputs :=
  valid.after_below below.accessBelow (Nat.le_refl _) formed

#print axioms ValidCall.checked_input
#print axioms ValidCall.checked_input_readOnly
#print axioms ValidCall.checked_output
#print axioms ValidCall.checked_args
#print axioms ValidCall.input_formed_after_below
#print axioms ValidCall.output_formed_after_below
#print axioms ValidCall.after_memoryBelow

end CIL.Safety
