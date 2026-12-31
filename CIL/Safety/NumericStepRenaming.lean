import CIL.Safety.FixedStepHelpers

/-! Checked numeric operations preserve scalar results under allocation renaming. -/

namespace CIL.Safety

/-- Numeric operations preserve checked scalar results and exact diagnostics. -/
theorem Memory.Renamed.stepNumeric {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (formed : source.WellFormed) (sourceBody targetBody : CIL.Method)
    (metadata : StepMetadata sourceBody targetBody) (operation : CIL.Instruction)
    (family : fixedStepFamily operation = .numeric) (pc : Nat) (arguments stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody operation pc arguments sourceFrame stack source)) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (step sourceBody operation pc arguments sourceFrame stack source)
      (step targetBody operation pc (arguments.map mapping.value)
        targetFrame (stack.map (indices.value mapping)) target) := by
  have tails : SuccessOrThrow
      (Dispatch.sharedTail sourceBody.profile operation pc sourceFrame stack source) →
      ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
        (Dispatch.sharedTail sourceBody.profile operation pc sourceFrame stack source)
        (Dispatch.sharedTail sourceBody.profile operation pc targetFrame
          (stack.map (indices.value mapping)) target) :=
    related.sharedTail frames formed operation pc sourceBody.profile bounds
  have pushes := related.pushArithmetic frames pc
  have faults : (∃ operate, Dispatch.faultingPair? operation = some operate) ∨
      ∃ convert, Dispatch.faultingConversion? operation = some convert := by
    cases operation <;> first
      | (cases family; done)
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inr ⟨_, rfl⟩
  rcases faults with ⟨operate, faulting⟩ | ⟨convert, faulting⟩
  · rw [Dispatch.step_faultingPair _ _ _ _ _ _ faulting] at observable ⊢
    rw [Dispatch.step_faultingPair _ _ _ _ _ _ faulting, metadata.profile]
    exact .specified _ observable (.arithmeticPair bounds pushes tails)
  · rw [Dispatch.step_faultingConversion _ _ _ _ _ _ faulting] at observable ⊢
    rw [Dispatch.step_faultingConversion _ _ _ _ _ _ faulting, metadata.profile]
    exact .specified _ observable (.convertedNumber bounds pushes tails)
#print axioms Memory.Renamed.stepNumeric

end CIL.Safety