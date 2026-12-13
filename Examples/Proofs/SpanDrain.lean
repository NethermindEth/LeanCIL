import Extracted
import CIL.Verification
import CIL.Safety.LoopScaffold
import CIL.Safety.LoopVC
import CIL.Safety.SpanSliceProgress
import CIL.StructuralLabels

/-! A span loop over arbitrary caller storage, including an assigned parameter home. -/

open CIL.Safety
namespace ExampleProof

bind_entry entry (memory : Memory) (view : SpanView)
    (valid : view.validate memory = .ok ()) (width : view.width = 4)
    (readOnly : view.writable = false) := Extracted.method0
  with [.bufferSpan view] from memory
  simplifying [valid, width, readOnly]

bind_loop loop := Extracted.method0

/-- A checked readonly integer view at a loop cutpoint. -/
private def State (memory : Memory) :=
  { view : SpanView // view.validate memory = .ok () ∧ view.width = 4 ∧ view.writable = false }

-- The loop guard observes the current span length.
bind_cutpoint header (memory : Memory) (state : State memory.enterActivation) := Extracted.method0
  at loop.latch matching (· matches .brtrue _)
  with entry.frame memory state.val, [.scalar (.i32 (BitVec.ofNat 32 state.val.length))], memory.enterActivation

/-- Every valid readonly integer span is consumed while preserving caller storage. -/
theorem drain (memory : Memory) (view : SpanView) (valid : view.validate memory = .ok ())
    (width : view.width = 4) (readOnly : view.writable = false) :
    ∃ fuel, invoke Extracted.program fuel 0 [.bufferSpan view] memory =
      .ok (memory.enterActivation, [.scalar (.i32 0)]) := by
  refine invoke_loop_returns Extracted.program_method0 (by simp [cil_checked, valid])
    (entry.checked memory view valid width readOnly) (header memory) (fun _ => True)
    (·.val.length) ⟨view, valid, width, readOnly⟩
    (by
      have loaded := loadLocal_span memory.enterActivation view 4 false valid width readOnly
      cil_loop_steps [loaded]) trivial ?_
  rintro ⟨view, valid, width, readOnly⟩ -
  by_cases empty : view.length = 0
  · exact .inl (by cil_loop_finish [empty])
  · obtain ⟨sliced, slicedOK, length, sameWidth, sameMode⟩ :=
      view.slice_succeeds memory.enterActivation 1 (view.length - 1) valid (by omega)
    have formed := view.slice_valid sliced memory.enterActivation 1 (view.length - 1) slicedOK
    cil_loop_continue ⟨sliced, formed, sameWidth.trans width, sameMode.trans readOnly⟩
      [view.length_word_ne_zero memory.enterActivation valid empty, show 1 ≤ view.length by omega]
    case invariant => trivial
    case measure => dsimp only; omega
#print axioms drain

/-- The compiled method returns zero for every valid span, and preserves caller storage. -/
theorem correctness : Ensures Extracted.program 0
    (fun args initial => ∃ view : SpanView, args = [.bufferSpan view] ∧
      view.validate initial = .ok () ∧ view.width = 4 ∧ view.writable = false)
    (fun _ initial final values => final = initial.enterActivation ∧ values = [.scalar (.i32 0)]) := by
  rintro args initial ⟨view, rfl, valid, width, readOnly⟩
  apply WP.exists_execution
  refine WP.consequence (post := fun result => result = (initial.enterActivation, [.scalar (.i32 0)])) ?_ ?_
  · exact WP.exact_iff.mpr (drain initial view valid width readOnly)
  rintro result rfl
  exact ⟨rfl, rfl⟩
#print axioms correctness

end ExampleProof
