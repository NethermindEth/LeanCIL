import CIL.Safety.FixedStepHelpers

/-! Fixed-allocation reference step simulation uses the checked primitive correspondences. -/

namespace CIL.Safety

/-- Reference arithmetic, comparisons and branches preserve the allocation correspondence. -/
theorem Memory.Renamed.stepReference {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (formed : source.WellFormed) (sourceBody targetBody : CIL.Method)
    (metadata : StepMetadata sourceBody targetBody) (operation : CIL.Instruction)
    (family : fixedStepFamily operation = .reference) (pc : Nat) (arguments stack : List Value)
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
  have types := mapping.runtimeTypeEqual
  have objects := related.objectEqual
  have present := related.objectNonNull
  have absentArray := related.arrayNullTest false
  have presentArray := related.arrayNullTest true
  have references := related.referenceEqual
  have less := related.referenceLess
  have more := fun left right leftBound rightBound => less right left rightBound leftBound
  have nonnull := related.referenceNonNull
  have branch := related.branchTo frames
  have push := related.pushTest frames (pc + 1)
  cases referenceStepOperation operation family with
  | add =>
    rw [Dispatch.step_add] at observable ⊢
    rw [Dispatch.step_add, metadata.profile]
    refine .specified _ observable (.tableOffset bounds
      (fun _ _ _ => related.nativeTableAddition frames formed pc _ _ _)
      (.referenceOffset bounds (fun offset => ?_) tails))
    refine (related.referenceAddInstructionResult 1 true stack bounds offset.bind_left).bind _ _ ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨memories, rfl⟩
    exact .ok (.next memories frames)
  | sub =>
    rw [Dispatch.step_sub] at observable ⊢
    rw [Dispatch.step_sub, metadata.profile]
    exact .specified _ observable (.referenceSubtraction bounds
      (fun _ => related.referenceSubtractCall frames pc bounds)
      (fun left right _ leftBound rightBound =>
        (related.referenceDifference left right leftBound rightBound).bind _ _ fun _ _ same =>
          same ▸ .ok (.next related frames))
      tails)
  | ceq =>
    rw [Dispatch.step_ceq] at observable ⊢
    rw [Dispatch.step_ceq, metadata.profile]
    exact .specified _ observable (.comparedValues bounds types objects absentArray push
      (.referencePair bounds (related.referenceCompareCall frames .same pc bounds) tails))
  | cgt_un =>
    rw [Dispatch.step_cgt_un] at observable ⊢
    rw [Dispatch.step_cgt_un, metadata.profile]
    exact .specified _ observable (.comparedObjects bounds
      (fun left right leftBound _ => related.objectAboveNull left right leftBound)
      presentArray push
      (.referencePair bounds (related.referenceCompareCall frames .greater pc bounds) tails))
  | clt_un =>
    rw [Dispatch.step_clt_un] at observable ⊢
    rw [Dispatch.step_clt_un, metadata.profile]
    exact .specified _ observable (.referencePair bounds
      (related.referenceCompareCall frames .less pc bounds) tails)
  | beq =>
    rw [Dispatch.step_beq] at observable ⊢
    rw [Dispatch.step_beq, metadata.profile]
    exact .specified _ observable (.comparedValues bounds types objects absentArray (branch _ _)
      (.comparedReferences bounds references (branch _ _) tails))
  | bne_un =>
    rw [Dispatch.step_bne_un] at observable ⊢
    rw [Dispatch.step_bne_un, metadata.profile]
    exact .specified _ observable (.comparedValues bounds types objects absentArray (branch _ _)
      (.comparedReferences bounds references (branch _ _) tails))
  | blt_un =>
    rw [Dispatch.step_blt_un] at observable ⊢
    rw [Dispatch.step_blt_un, metadata.profile]
    exact .specified _ observable (.comparedReferences bounds less (branch _ _) tails)
  | bge_un =>
    rw [Dispatch.step_bge_un] at observable ⊢
    rw [Dispatch.step_bge_un, metadata.profile]
    exact .specified _ observable (.comparedReferences bounds less (branch _ _) tails)
  | bgt_un =>
    rw [Dispatch.step_bgt_un] at observable ⊢
    rw [Dispatch.step_bgt_un, metadata.profile]
    exact .specified _ observable (.comparedReferences bounds more (branch _ _) tails)
  | ble_un =>
    rw [Dispatch.step_ble_un] at observable ⊢
    rw [Dispatch.step_ble_un, metadata.profile]
    exact .specified _ observable (.comparedReferences bounds more (branch _ _) tails)
  | brfalse =>
    rw [Dispatch.step_brfalse] at observable ⊢
    rw [Dispatch.step_brfalse, metadata.profile]
    exact .specified _ observable (.testedObject bounds present (branch _ _)
      (.testedReference bounds nonnull presentArray (branch _ _) tails))
  | brtrue =>
    rw [Dispatch.step_brtrue] at observable ⊢
    rw [Dispatch.step_brtrue, metadata.profile]
    exact .specified _ observable (.testedObject bounds present (branch _ _)
      (.testedReference bounds nonnull presentArray (branch _ _) tails))
#print axioms Memory.Renamed.stepReference

end CIL.Safety
