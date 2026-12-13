import Extracted
import CIL.Verification
import CIL.Safety.LoopScaffold
import CIL.Safety.LoopVC
import CIL.Safety.SpanContents
import CIL.StructuralLabels

/-! An arbitrary-length readonly span loop computes a predicate over symbolic buffer contents. -/

open CIL.Safety
namespace ExampleProof

bind_entry entry (memory : Memory) (view : SpanView)
    (valid : view.validate memory = .ok ()) (width : view.width = 4)
    (readOnly : view.writable = false) := Extracted.method0
  with [.bufferSpan view] from memory
  simplifying [valid, width, readOnly]

bind_loop loop := Extracted.method0

-- The loop guard observes the remaining span length.
bind_cutpoint header (memory : Memory) (state : SpanSuffix memory.enterActivation 4 false) :=
  Extracted.method0 at loop.latch matching (· matches .brtrue _)
  with entry.frame memory state.view, [.scalar (.i32 (BitVec.ofNat 32 state.view.length))],
    memory.enterActivation

/-- The compiled loop decides whether every mathematical element is zero, for any valid length. -/
theorem correctness (memory : Memory) (view : SpanView) (values : List CIL.W32)
    (valid : view.validate memory = .ok ()) (readOnly : view.writable = false)
    (contents : SpanContents memory view 4 values) :
    ∃ fuel, invoke Extracted.program fuel 0 [.bufferSpan view] memory =
      .ok (memory.enterActivation, [.scalar (.i32 (if values.all (· == 0) then 1 else 0))]) := by
  refine invoke_loop_returns Extracted.program_method0 (by simp [cil_checked, valid])
    (entry.checked memory view valid contents.elementWidth readOnly) (header memory)
    (fun state => state.values.all (· == 0) = values.all (· == 0)) (·.values.length)
    ⟨view, values, valid, readOnly, contents.enterActivation⟩
    (by
      have loaded := loadLocal_span memory.enterActivation view 4 false valid
        contents.elementWidth readOnly
      cil_loop_steps [loaded]) rfl ?_
  rintro ⟨view, remaining, span⟩ invariant
  cases remaining with
  | nil => exact .inl (by cil_loop_finish [invariant.symm])
  | cons value remaining =>
    obtain ⟨item, -, found, element⟩ := span.head (by decide)
    obtain ⟨sliced, slicedOK, next⟩ := span.tail
    by_cases zero : value = 0
    · cil_loop_continue ⟨sliced, remaining, next⟩ [zero]
      case invariant => simpa [zero] using invariant
      case measure => simp
    · exact .inl (by cil_loop_finish [zero, invariant.symm])
#print axioms correctness

end ExampleProof
