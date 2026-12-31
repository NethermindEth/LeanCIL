import CIL.Safety.StepTransport
import CIL.Safety.StepComposition
import CIL.Safety.StaticInstructionRenaming
import CIL.Safety.StackAllocationRenaming
import CIL.Safety.ArrayAllocationRenaming
import CIL.Safety.InstructionRenaming
import CIL.Safety.SpanHomeRenaming
import CIL.Safety.SpanFieldRenaming

/-!
# Checked allocating instruction steps

Static storage and dynamic stack storage extend allocation maps while keeping retained frames,
operand checks and named exceptions consistent with the actual checked dispatcher.
The memory case reuses the checked step equation instead of simplifying the full dispatcher.
-/

namespace CIL.Safety

-- Stack lists are renamed by the local map of the frame that holds them.
variable {indices : LocalIndexMap}

/-- Memory dispatch reads neither the method nor the pc, so two bodies agree on it. -/
theorem staticInstruction_body (sourceBody targetBody : CIL.Method) (pc : Nat)
    (operation : CIL.MemoryOp) (stack : List Value) (memory : Memory) :
    staticInstruction targetBody pc operation stack memory =
      staticInstruction sourceBody pc operation stack memory := rfl
#print axioms staticInstruction_body

/-- Checked memory steps, span constructors over static storage included, extend the map only
    when their actual operation allocates. -/
theorem Memory.Renamed.memoryModelStep {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (sourceBody targetBody : CIL.Method)
    (operation : CIL.MemoryOp) (pc : Nat) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (modelStep (some (.memory operation)) sourceBody pc sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (modelStep (some (.memory operation)) sourceBody pc sourceFrame stack source)
        (modelStep (some (.memory operation)) targetBody pc targetFrame (stack.map (indices.value mapping)) target) := by
  simp only [modelStep_memory, indices.unspecifiedOperands mapping] at observable ⊢
  split at observable
  · cases observable
  · rename_i guard
    simp only [guard, Bool.false_eq_true, ite_false,
      staticInstruction_body sourceBody targetBody] at observable ⊢
    apply (frames.viewOperands related (viewOperandCount operation) stack bounds).bindExtending
    intro viewed otherViewed sourceViewed operandsRelated
    obtain ⟨rfl, viewedBounds⟩ := operandsRelated
    apply (related.spanFieldOperandsResult (indices := indices) sourceFormed
      (spanFieldOperandCount operation) viewed viewedBounds).bindExtending
    intro fielded otherFielded sourceFielded fieldedRelated
    obtain ⟨rfl, fieldedBounds⟩ := fieldedRelated
    obtain ⟨later, extension, operations⟩ := related.staticInstructionResult sourceFormed
      sourceBody pc operation fielded fieldedBounds
      ((observable.bind_right sourceViewed).bind_right sourceFielded).bind_left
    refine ⟨later, extension, ?_⟩
    apply operations.bind
    intro first second result
    rcases first with ⟨sourceAfter, values⟩
    rcases second with ⟨targetAfter, targetValues⟩
    rcases result with ⟨memories, rfl⟩
    exact .ok (.next memories (frames.extend extension (fun _ _ scope => scope)))
#print axioms Memory.Renamed.memoryModelStep

/-- A typed element access after its operand check touches the mapped element and keeps the
    allocation map: both bodies give the element the same shape. -/
private theorem Memory.Renamed.typedElementStep {indices : LocalIndexMap}
    {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop} {source target : Memory}
    {sourceFrame targetFrame : Frame} (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (sourceBody targetBody : CIL.Method)
    (metadata : StepMetadata sourceBody targetBody) (element : CIL.Extraction.TypeExpr)
    (store : Bool) (pc : Nat) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (do
      let (memory, values) ←
        typedElementInstruction (sourceBody.elementShape element) store stack source
      return FrameAction.next (pc + 1) values sourceFrame memory)) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (do
        let (memory, values) ←
          typedElementInstruction (sourceBody.elementShape element) store stack source
        return FrameAction.next (pc + 1) values sourceFrame memory)
      (do
        let (memory, values) ← typedElementInstruction (targetBody.elementShape element) store
          (stack.map (indices.value mapping)) target
        return FrameAction.next (pc + 1) values targetFrame memory) := by
  have shaped : targetBody.elementShape element = sourceBody.elementShape element := by
    simp only [CIL.Method.elementShape, metadata.environment]
  rw [shaped]
  apply (related.typedElementInstructionResult _ store sourceFormed stack bounds
    observable.bind_left).bind
  intro first second result
  rcases first with ⟨sourceAfter, values⟩
  rcases second with ⟨targetAfter, targetValues⟩
  rcases result with ⟨memories, rfl⟩
  exact .ok (.next memories frames)
#print axioms Memory.Renamed.typedElementStep

/-- A checked typed `ldelem` step keeps the allocation map. -/
theorem Memory.Renamed.stepLdelemAny {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (sourceBody targetBody : CIL.Method)
    (metadata : StepMetadata sourceBody targetBody) (element : CIL.Extraction.TypeExpr)
    (pc : Nat) (arguments stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody (.ldelem_any element) pc arguments sourceFrame stack source)) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (step sourceBody (.ldelem_any element) pc arguments sourceFrame stack source)
      (step targetBody (.ldelem_any element) pc (arguments.map mapping.value)
        targetFrame (stack.map (indices.value mapping)) target) := by
  simp only [step_ldelem_any_eq, indices.unspecifiedOperands mapping] at observable ⊢
  split at observable
  · cases observable
  · rename_i guard
    simp only [guard, Bool.false_eq_true, ite_false] at observable ⊢
    exact related.typedElementStep frames sourceFormed sourceBody targetBody metadata element
      false pc stack bounds observable
#print axioms Memory.Renamed.stepLdelemAny

/-- A checked typed `stelem` step keeps the allocation map. -/
theorem Memory.Renamed.stepStelemAny {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (sourceBody targetBody : CIL.Method)
    (metadata : StepMetadata sourceBody targetBody) (element : CIL.Extraction.TypeExpr)
    (pc : Nat) (arguments stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody (.stelem_any element) pc arguments sourceFrame stack source)) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (step sourceBody (.stelem_any element) pc arguments sourceFrame stack source)
      (step targetBody (.stelem_any element) pc (arguments.map mapping.value)
        targetFrame (stack.map (indices.value mapping)) target) := by
  simp only [step_stelem_any_eq, indices.unspecifiedOperands mapping] at observable ⊢
  split at observable
  · cases observable
  · rename_i guard
    simp only [guard, Bool.false_eq_true, ite_false] at observable ⊢
    exact related.typedElementStep frames sourceFormed sourceBody targetBody metadata element
      true pc stack bounds observable
#print axioms Memory.Renamed.stepStelemAny

/-- A checked `ldelema` step keeps the allocation map: both bodies give the element the same
    shape. -/
theorem Memory.Renamed.stepLdelema {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (sourceBody targetBody : CIL.Method)
    (metadata : StepMetadata sourceBody targetBody) (element : CIL.Extraction.TypeExpr)
    (readOnly : Bool) (pc : Nat) (arguments stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody (.ldelema element readOnly) pc arguments sourceFrame stack source)) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (step sourceBody (.ldelema element readOnly) pc arguments sourceFrame stack source)
      (step targetBody (.ldelema element readOnly) pc (arguments.map mapping.value)
        targetFrame (stack.map (indices.value mapping)) target) := by
  simp only [step_ldelema_eq, indices.unspecifiedOperands mapping] at observable ⊢
  split at observable
  · cases observable
  · rename_i guard
    simp only [guard, Bool.false_eq_true, ite_false] at observable ⊢
    have shaped : targetBody.elementShape element = sourceBody.elementShape element := by
      simp only [CIL.Method.elementShape, metadata.environment]
    rw [shaped]
    apply (related.elementAddressInstructionResult _ readOnly sourceFormed stack bounds
      observable.bind_left).bind
    intro first second result
    rcases first with ⟨sourceAfter, values⟩
    rcases second with ⟨targetAfter, targetValues⟩
    rcases result with ⟨memories, rfl⟩
    exact .ok (.next memories frames)
#print axioms Memory.Renamed.stepLdelema

/-- `ldsfld` reads the descriptor bound to its pc, which a step renaming keeps. -/
theorem staticLoad_metadata {sourceBody targetBody : CIL.Method}
    (metadata : StepMetadata sourceBody targetBody) (pc : Nat) (memory : Memory) :
    staticLoad targetBody pc memory = staticLoad sourceBody pc memory := by
  unfold staticLoad CIL.Method.staticAt
  rw [metadata.staticSites]
#print axioms staticLoad_metadata

/-- `ldsflda` reads the descriptor bound to its pc, which a step renaming keeps. -/
theorem staticAddress_metadata {sourceBody targetBody : CIL.Method}
    (metadata : StepMetadata sourceBody targetBody) (pc : Nat) (memory : Memory) :
    staticAddress targetBody pc memory = staticAddress sourceBody pc memory := by
  unfold staticAddress CIL.Method.staticAt
  rw [metadata.staticSites]
#print axioms staticAddress_metadata

/-- A checked `ldsfld` step extends the map only when an array field's storage is allocated. -/
theorem Memory.Renamed.stepLdsfld {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (sourceBody targetBody : CIL.Method) (metadata : StepMetadata sourceBody targetBody)
    (field : CIL.Extraction.FieldRef) (pc : Nat) (arguments stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody (.ldsfld field) pc arguments sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (step sourceBody (.ldsfld field) pc arguments sourceFrame stack source)
        (step targetBody (.ldsfld field) pc (arguments.map mapping.value) targetFrame
          (stack.map (indices.value mapping)) target) := by
  change SuccessOrThrow (do
      let (memory, value) ← staticLoad sourceBody pc source
      return FrameAction.next (pc + 1) (value :: stack) sourceFrame memory) at observable
  obtain ⟨later, extension, operations⟩ := related.staticLoadResult sourceFormed targetFormed
    staticBounds sourceBody pc observable.bind_left
  refine ⟨later, extension, ?_⟩
  show ResultRenamed later (FrameAction.Renamed indices later scopes)
    (do
      let (memory, value) ← staticLoad sourceBody pc source
      return FrameAction.next (pc + 1) (value :: stack) sourceFrame memory)
    (do
      let (memory, value) ← staticLoad targetBody pc target
      return FrameAction.next (pc + 1) (value :: stack.map (indices.value mapping)) targetFrame
        memory)
  rw [staticLoad_metadata metadata]
  apply operations.bindWithSuccess
  intro first second loaded result
  rcases first with ⟨sourceAfter, value⟩
  rcases second with ⟨targetAfter, targetValue⟩
  rcases result with ⟨memories, rfl⟩
  dsimp only
  rw [← indices.values_extends extension stack bounds,
    indices.push_of_not_home later stack (staticLoad_not_spanHome loaded)]
  exact .ok (.next memories (frames.extend extension (fun _ _ scope => scope)))
#print axioms Memory.Renamed.stepLdsfld

/-- A checked `ldsflda` or field `ldtoken` step extends the map only when the field's storage
    is allocated. -/
theorem Memory.Renamed.stepStaticAddress {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (sourceBody targetBody : CIL.Method) (metadata : StepMetadata sourceBody targetBody)
    (operation : CIL.Instruction)
    (addressed : ∀ body pc args frame stack memory,
      step body operation pc args frame stack memory = do
        let (memory, value) ← staticAddress body pc memory
        return FrameAction.next (pc + 1) (value :: stack) frame memory)
    (pc : Nat) (arguments stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody operation pc arguments sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (step sourceBody operation pc arguments sourceFrame stack source)
        (step targetBody operation pc (arguments.map mapping.value)
          targetFrame (stack.map (indices.value mapping)) target) := by
  simp only [addressed, staticAddress_metadata metadata] at observable ⊢
  obtain ⟨later, extension, operations⟩ := related.staticAddressResult sourceFormed
    targetFormed staticBounds sourceBody pc observable.bind_left
  refine ⟨later, extension, ?_⟩
  apply operations.bindWithSuccess
  intro first second addressed result
  rcases first with ⟨sourceAfter, value⟩
  rcases second with ⟨targetAfter, targetValue⟩
  rcases result with ⟨memories, rfl⟩
  dsimp only
  rw [← indices.values_extends extension stack bounds,
    indices.push_of_not_home later stack (staticAddress_not_spanHome addressed)]
  exact .ok (.next memories (frames.extend extension (fun _ _ scope => scope)))
#print axioms Memory.Renamed.stepStaticAddress

/-- An instance field load reads the related field, which both bodies resolve alike. -/
theorem Memory.Renamed.stepFieldLoad {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed)
    (sourceBody targetBody : CIL.Method) (metadata : StepMetadata sourceBody targetBody)
    (field : CIL.Extraction.FieldRef) (pc : Nat) (arguments stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody (.ldfld field) pc arguments sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (step sourceBody (.ldfld field) pc arguments sourceFrame stack source)
        (step targetBody (.ldfld field) pc (arguments.map mapping.value)
          targetFrame (stack.map (indices.value mapping)) target) := by
  refine ⟨mapping, .refl mapping, ?_⟩
  have shape : targetBody.fieldShape field = sourceBody.fieldShape field := by
    simp only [CIL.Method.fieldShape, metadata.environment]
  simp only [step_ldfld_eq, indices.unspecifiedOperands mapping] at observable ⊢
  split at observable
  · cases observable
  · rename_i guard
    simp only [guard, Bool.false_eq_true, ite_false] at observable ⊢
    unfold fieldLoad at observable ⊢
    rw [shape]
    rcases resolved : sourceBody.fieldShape field with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ | _
    all_goals simp only [resolved] at observable ⊢
    all_goals first
      | exact .error _
      | apply (related.classFieldLoadResult _ _ _ sourceFormed stack bounds
          observable.bind_left).bind
      | apply (related.classStructLoadResult sourceFormed _ _ _ stack bounds
          observable.bind_left).bind
      | apply (related.loadAggregateFieldResult sourceFormed _ _ stack bounds
          observable.bind_left).bind
      | apply (related.loadValueFieldResult sourceFormed _ _ _ stack bounds observable.bind_left).bind
      | apply (related.loadSpanFieldValueResult sourceFormed _ _ _ stack bounds
          observable.bind_left).bind
    all_goals
      intro first second result
      rcases first with ⟨sourceAfter, values⟩
      rcases second with ⟨targetAfter, targetValues⟩
      rcases result with ⟨memories, rfl⟩
      exact .ok (.next memories frames)
#print axioms Memory.Renamed.stepFieldLoad

/-- An instance field store writes the related field, which both bodies resolve alike. -/
theorem Memory.Renamed.stepFieldStore {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed)
    (sourceBody targetBody : CIL.Method) (metadata : StepMetadata sourceBody targetBody)
    (field : CIL.Extraction.FieldRef) (pc : Nat) (arguments stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody (.stfld field) pc arguments sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (step sourceBody (.stfld field) pc arguments sourceFrame stack source)
        (step targetBody (.stfld field) pc (arguments.map mapping.value)
          targetFrame (stack.map (indices.value mapping)) target) := by
  refine ⟨mapping, .refl mapping, ?_⟩
  have shape : targetBody.fieldShape field = sourceBody.fieldShape field := by
    simp only [CIL.Method.fieldShape, metadata.environment]
  simp only [step_stfld_eq, indices.unspecifiedOperands mapping] at observable ⊢
  split at observable
  · cases observable
  · rename_i guard
    simp only [guard, Bool.false_eq_true, ite_false] at observable ⊢
    unfold fieldStore at observable ⊢
    rw [shape]
    rcases resolved : sourceBody.fieldShape field with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ | _
    all_goals simp only [resolved] at observable ⊢
    all_goals first
      | exact .error _
      | apply (related.classFieldStoreResult _ _ _ sourceFormed stack bounds
          observable.bind_left).bind
      | apply (related.classStructStoreResult sourceFormed _ _ _ stack bounds
          observable.bind_left).bind
      | apply (related.storeAggregateFieldResult sourceFormed _ _ stack bounds
          observable.bind_left).bind
      | apply (related.storeValueFieldResult sourceFormed _ _ stack bounds observable.bind_left).bind
      | apply (related.storeSpanFieldValueResult sourceFormed _ _ _ stack bounds
          observable.bind_left).bind
    all_goals
      intro first second result
      rcases first with ⟨sourceAfter, values⟩
      rcases second with ⟨targetAfter, targetValues⟩
      rcases result with ⟨memories, rfl⟩
      exact .ok (.next memories frames)
#print axioms Memory.Renamed.stepFieldStore

/-- An instance field address forms the related address, which both bodies resolve alike. -/
theorem Memory.Renamed.stepFieldAddress {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed)
    (sourceBody targetBody : CIL.Method) (metadata : StepMetadata sourceBody targetBody)
    (field : CIL.Extraction.FieldRef) (pc : Nat) (arguments stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody (.ldflda field) pc arguments sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (step sourceBody (.ldflda field) pc arguments sourceFrame stack source)
        (step targetBody (.ldflda field) pc (arguments.map mapping.value)
          targetFrame (stack.map (indices.value mapping)) target) := by
  refine ⟨mapping, .refl mapping, ?_⟩
  have shape : targetBody.fieldShape field = sourceBody.fieldShape field := by
    simp only [CIL.Method.fieldShape, metadata.environment]
  simp only [step_ldflda_eq, indices.unspecifiedOperands mapping] at observable ⊢
  split at observable
  · cases observable
  · rename_i guard
    simp only [guard, Bool.false_eq_true, ite_false] at observable ⊢
    unfold fieldReference at observable ⊢
    rw [shape]
    rcases resolved : sourceBody.fieldShape field with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ | _
    all_goals simp only [resolved] at observable ⊢
    all_goals first
      | exact .error _
      | (apply (related.spanFieldReferenceResult sourceFormed _ _ _ stack bounds
           observable.bind_left).bind
         intro first second result
         rcases first with ⟨sourceAfter, values⟩
         rcases second with ⟨targetAfter, targetValues⟩
         rcases result with ⟨memories, rfl⟩
         exact .ok (.next memories frames))
      | (apply (related.structFieldAddressResult sourceFormed _ stack bounds observable.bind_left).bind
         intro first second result
         rcases first with ⟨sourceAfter, values⟩
         rcases second with ⟨targetAfter, targetValues⟩
         rcases result with ⟨memories, rfl⟩
         exact .ok (.next memories frames))
      | (apply (related.classStructAddressResult sourceFormed _ _ _ stack bounds).bind
         intro first second result
         rcases first with ⟨sourceAfter, values⟩
         rcases second with ⟨targetAfter, targetValues⟩
         rcases result with ⟨memories, rfl⟩
         exact .ok (.next memories frames))
#print axioms Memory.Renamed.stepFieldAddress

/-- Stack allocation faults are resource or memory failures, never named CLR exceptions. -/
theorem allocateStack_not_thrown (memory : Memory) (frame : Frame) (size : Nat)
    (initLocals : Bool) (exception : ExceptionType) :
    allocateStack memory frame size initLocals ≠ .error (.thrown exception) := by
  intro raised
  unfold allocateStack allocateHome checkedAt at raised
  repeat' first
    | cases raised
    | split at raised
    | simp only [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at raised
  all_goals rename_i found
  all_goals split at found <;> cases found
  all_goals rename_i found
  all_goals split at found <;> cases found
#print axioms allocateStack_not_thrown

/-- Actual dynamic stack steps extend ownership and preserve exact quota and initialization rules.
    -/
theorem Memory.Renamed.stepLocalloc {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (sourceBody targetBody : CIL.Method) (declared : targetBody.declared = sourceBody.declared)
    (pc : Nat) (arguments stack : List Value)
    (observable : SuccessOrThrow
      (step sourceBody .localloc pc arguments sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (step sourceBody .localloc pc arguments sourceFrame stack source)
        (step targetBody .localloc pc (arguments.map mapping.value)
          targetFrame (stack.map (indices.value mapping)) target) := by
  unfold step at observable ⊢
  simp only [declared, indices.unspecifiedOperands mapping] at observable ⊢
  split at observable
  · cases observable
  · rename_i guard
    simp only [guard, Bool.false_eq_true, ite_false, localAllocation] at observable ⊢
    split at observable
    · rename_i size
      simp only [List.map_cons, List.map_nil, LocalIndexMap.value]
      cases size <;> simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at observable ⊢
      all_goals try cases observable
      all_goals rename_i bits
      all_goals
        cases allocated : CIL.Safety.allocateStack source sourceFrame bits.toNat
            sourceBody.declared.initLocals with
        | error fault =>
          cases fault <;> simp only [allocated, SuccessOrThrow] at observable
          rename_i exception
          exact False.elim (allocateStack_not_thrown source sourceFrame _ _
            exception allocated)
        | ok result =>
          obtain ⟨reference, finalFrame, finalMemory⟩ := result
          obtain ⟨later, targetReference, targetFinal, targetAfter, extension, targetAllocated,
            referenceEqual, finalFrames, memories⟩ :=
            related.allocateStack frames sourceFormed targetFormed staticBounds _ _
              reference allocated
          subst targetReference
          refine ⟨later, extension, ?_⟩
          simp only [targetAllocated]
          exact .ok (.next memories finalFrames)
    · cases observable
#print axioms Memory.Renamed.stepLocalloc

/-- The CLR exceptions from array allocation depend only on its element and count. -/
theorem allocateArray_throw_independent (source target : Memory) (element : CIL.ArrayElement)
    (length : Nat) (exception : ExceptionType)
    (raised : allocateArray source element length = .error (.thrown exception)) :
    allocateArray target element length = .error (.thrown exception) := by
  by_cases large : length > maxArrayLength
  · cases supported : element.allocationSupported <;>
      simpa [allocateArray, supported, large, bind, Except.bind, pure, Except.pure] using raised
  · exfalso
    unfold allocateArray checkedAt at raised
    simp only [large, ite_false] at raised
    repeat' first
      | cases raised
      | split at raised
      | simp only [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at raised
    all_goals rename_i found
    all_goals split at found <;> cases found
#print axioms allocateArray_throw_independent


/-- Heap-budget and allocator faults of a struct field's storage are never named exceptions. -/
theorem allocateFieldStorage_not_thrown (memory : Memory) (size : Nat)
    (exception : ExceptionType) :
    allocateFieldStorage memory size ≠ .error (.thrown exception) := by
  intro raised
  unfold allocateFieldStorage checkedAt at raised
  repeat' first
    | cases raised
    | split at raised
    | simp only [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at raised
  all_goals rename_i found
  all_goals split at found <;> cases found
#print axioms allocateFieldStorage_not_thrown

/-- Allocating a new instance's struct field storage never raises a named exception. -/
theorem allocateStructFields_not_thrown (object : Reference) (fields : List (Nat × Nat))
    (memory : Memory) (exception : ExceptionType) :
    allocateStructFields object fields memory ≠ .error (.thrown exception) := by
  induction fields generalizing memory with
  | nil =>
    intro raised
    simp only [allocateStructFields, reduceCtorEq] at raised
  | cons field rest ih =>
    obtain ⟨index, size⟩ := field
    cases allocated : allocateFieldStorage memory size with
    | error fault =>
      intro raised
      simp only [allocateStructFields, allocated, Bind.bind, Except.bind] at raised
      cases raised
      exact allocateFieldStorage_not_thrown memory size exception allocated
    | ok pair =>
      obtain ⟨storage, after⟩ := pair
      intro raised
      simp only [allocateStructFields, allocated, Bind.bind, Except.bind] at raised
      exact ih _ raised
#print axioms allocateStructFields_not_thrown

/-- Giving a new instance's struct-typed fields their own allocations pairs each source field
    allocation with the target's, and the related instance's slots hold the images. -/
theorem Memory.Renamed.allocateStructFields {scopes : Nat → Nat → Prop}
    {sourceStart targetStart : Memory} {type : RuntimeType} {object targetObject : Reference}
    (sourceFormed : sourceStart.WellFormed) (targetFormed : targetStart.WellFormed)
    (fields : List (Nat × Nat)) :
    ∀ {mapping : AllocationRenaming} {source target result : Memory},
      Memory.Renamed mapping scopes source target →
      ObjectAllocationEffect sourceStart type object source →
      ObjectAllocationEffect targetStart type targetObject target →
      (∀ binding ∈ sourceStart.staticBindings, binding.2.allocation < mapping.sourceLimit) →
      object.allocation < mapping.sourceLimit →
      mapping.reference object = targetObject →
      CIL.Safety.allocateStructFields object fields source = .ok result →
      ∃ later targetResult, mapping.Extends later ∧
        CIL.Safety.allocateStructFields targetObject fields target = .ok targetResult ∧
        Memory.Renamed later scopes result targetResult := by
  induction fields with
  | nil =>
    intro mapping source target result related _ _ _ _ _ stored
    change Except.ok source = Except.ok result at stored
    cases stored
    exact ⟨mapping, target, .refl mapping, rfl, related⟩
  | cons field rest ih =>
    obtain ⟨index, size⟩ := field
    intro mapping source target result related sourceCreated targetCreated staticBounds
      objectBound image stored
    cases allocated : CIL.Safety.allocateFieldStorage source size with
    | error fault =>
      simp only [CIL.Safety.allocateStructFields, allocated, Bind.bind, Except.bind] at stored
        <;> cases stored
    | ok pair =>
      obtain ⟨storage, sourceAfter⟩ := pair
      simp only [CIL.Safety.allocateStructFields, allocated, Bind.bind, Except.bind] at stored
      have sourceBounds : ∀ binding ∈ source.staticBindings,
          binding.2.allocation < mapping.sourceLimit := by
        rw [sourceCreated.registry]
        exact staticBounds
      obtain ⟨targetAfter, targetAllocated, memories⟩ := related.allocateFieldStorage
        (sourceCreated.wellFormed sourceFormed) (targetCreated.wellFormed targetFormed)
        sourceBounds size storage sourceAfter allocated
      have extension := mapping.allocate_extends
      have laterImage : mapping.allocate.reference object = targetObject := by
        subst image
        simp only [AllocationRenaming.reference, extension.image _ objectBound]
      have fieldImage : mapping.allocate.reference ⟨object.allocation, objectFieldOffset index⟩ =
          ⟨targetObject.allocation, objectFieldOffset index⟩ := by
        subst laterImage
        rfl
      have slotted := memories.setSlot ⟨object.allocation, objectFieldOffset index⟩
        (Nat.lt_of_lt_of_le objectBound extension.source) (.address storage)
      rw [fieldImage] at slotted
      obtain ⟨later, targetResult, further, targetStored, renamed⟩ := ih slotted
        (allocateFieldStorage_effect sourceCreated allocated _)
        (allocateFieldStorage_effect targetCreated targetAllocated _)
        (fun binding member => Nat.lt_of_lt_of_le (staticBounds binding member) extension.source)
        (Nat.lt_of_lt_of_le objectBound extension.source) laterImage stored
      refine ⟨later, targetResult, extension.trans further, ?_, renamed⟩
      simp only [CIL.Safety.allocateStructFields, targetAllocated, Bind.bind, Except.bind]
      exact targetStored
#print axioms Memory.Renamed.allocateStructFields

/-- A class construction transports its fresh instance and checked arguments into the
    constructor call, and leaves the instance under the same mapped caller stack. -/
theorem Memory.Renamed.constructObject {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (callee argc : Nat) (type : RuntimeType) (size : Nat) (fields : List (Nat × Nat))
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (CIL.Safety.constructObject callee argc type size fields sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (CIL.Safety.constructObject callee argc type size fields sourceFrame stack source)
        (CIL.Safety.constructObject callee argc type size fields targetFrame
          (stack.map (indices.value mapping)) target) := by
  unfold CIL.Safety.constructObject at observable ⊢
  simp only [List.length_map, ← List.map_take, ← List.map_drop, ← List.map_reverse]
  by_cases short : stack.length < argc
  · simp only [short, ite_true]
    exact ⟨mapping, .refl mapping, .error _⟩
  · simp only [short, ite_false] at observable ⊢
    have checks := frames.callArguments related (stack.take argc).reverse (by
      intro value member
      exact bounds value (List.mem_of_mem_take (List.mem_reverse.mp member)))
    cases checked :
        (stack.take argc).reverse.mapM (CIL.Safety.callArgument sourceFrame source) with
    | error fault =>
      rw [checked] at checks
      generalize ((stack.take argc).reverse.map (indices.value mapping)).mapM
        (CIL.Safety.callArgument targetFrame target) = targetChecked at checks ⊢
      cases checks
      exact ⟨mapping, .refl mapping, .error fault⟩
    | ok operands =>
      have operandBounds : ∀ value ∈ operands, value.Below mapping.sourceLimit := by
        intro value member
        rw [related.sourceLimit]
        exact (callArguments_valid checked value member).below sourceFormed
      rw [checked] at checks
      obtain ⟨targetOperands, targetChecked, rfl⟩ := checks.success
      simp only [checked, Bind.bind, Except.bind] at observable
      cases allocated : CIL.Safety.allocateObject source type size with
      | error fault =>
        rw [allocated] at observable
        cases fault <;> simp only [SuccessOrThrow] at observable
        rename_i exception
        exact False.elim (allocateObject_not_thrown source _ _ exception allocated)
      | ok result =>
        obtain ⟨object, sourceAfter⟩ := result
        obtain ⟨targetAfter, targetAllocated, memories⟩ := related.allocateObject sourceFormed
          targetFormed staticBounds _ size object sourceAfter allocated
        have objectBound : object.allocation < mapping.allocate.sourceLimit := by
          rw [(allocateObject_effect allocated).start]
          simp [AllocationRenaming.allocate, related.sourceLimit]
        simp only [allocated, Bind.bind, Except.bind] at observable
        simp only [Bind.bind, Except.bind]
        cases stored : CIL.Safety.allocateStructFields object fields sourceAfter with
        | error fault =>
          rw [stored] at observable
          cases fault <;> simp only [SuccessOrThrow] at observable
          rename_i exception
          exact False.elim (allocateStructFields_not_thrown object fields sourceAfter exception
            stored)
        | ok sourceFinal =>
          obtain ⟨later, targetFinal, extension, targetStored, finals⟩ :=
            memories.allocateStructFields sourceFormed targetFormed fields
              (allocateObject_effect allocated) (allocateObject_effect targetAllocated)
              (fun binding member =>
                Nat.lt_of_lt_of_le (staticBounds binding member) mapping.allocate_extends.source)
              objectBound rfl stored
          have whole := mapping.allocate_extends.trans extension
          refine ⟨later, whole, ?_⟩
          simp only [targetChecked, targetAllocated, targetStored, Bind.bind, Except.bind]
          have objectSame : later.reference object = mapping.allocate.reference object := by
            simp only [AllocationRenaming.reference, extension.image _ objectBound]
          have operandsSame := whole.values operands operandBounds
          have restSame := indices.values_extends whole (stack.drop argc) (by
            intro value member
            exact bounds value (List.mem_of_mem_drop member))
          rw [← operandsSame, ← restSame, ← objectSame]
          simpa only [List.map_cons, AllocationRenaming.value, LocalIndexMap.value,
            AllocationRenaming.managedReference, Pure.pure, Except.pure] using
            ResultRenamed.ok (FrameAction.Renamed.call (indices := indices) (callee := callee)
              (arguments := .object (.address object) :: operands)
              (rest := .object (.address object) :: stack.drop argc) finals)

#print axioms Memory.Renamed.constructObject

/-- `newarr` transports its fresh heap identity and retains the current frame: both bodies give
    the element the same shape, since their layout environments are equal. -/
theorem Memory.Renamed.stepNewarr {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (sourceBody targetBody : CIL.Method) (metadata : StepMetadata sourceBody targetBody)
    (element : CIL.Extraction.TypeExpr) (pc : Nat)
    (arguments stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody (.newarr element) pc arguments sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (step sourceBody (.newarr element) pc arguments sourceFrame stack source)
        (step targetBody (.newarr element) pc (arguments.map mapping.value)
          targetFrame (stack.map (indices.value mapping)) target) := by
  have shaped : targetBody.elementShape element = sourceBody.elementShape element := by
    simp only [CIL.Method.elementShape, metadata.environment]
  rcases stack with _ | ⟨first, rest⟩
  · exact False.elim observable
  cases first
  case scalar length =>
    have arm (body : CIL.Method) (arguments : List Value) (frame : Frame) (rest : List Value)
        (memory : Memory) :
        step body (.newarr element) pc arguments frame (.scalar length :: rest) memory =
          if unspecifiedOperands 1 (.scalar length :: rest) then
            .error (.unsupported "Instruction observes unspecified vector bits")
          else do
            let (array, memory) ← allocateElements (body.elementShape element) length memory
            return .next (pc + 1) (array :: rest) frame memory := by
      cil_kernel_rfl
    simp only [List.map_cons, LocalIndexMap.value, arm, shaped] at observable ⊢
    have guarded : unspecifiedOperands 1 (.scalar length :: rest.map (indices.value mapping)) =
        unspecifiedOperands 1 (.scalar length :: rest) := rfl
    rw [guarded]
    split at observable
    · cases observable
    · rename_i guard
      simp only [guard, Bool.false_eq_true, ite_false]
      have restBounds : ∀ value ∈ rest, value.Below mapping.sourceLimit :=
        fun value member => bounds value (List.mem_cons_of_mem _ member)
      generalize sourceBody.elementShape element = shape at observable ⊢
      cases shape with
      | value inline =>
        cases length <;> simp only [allocateElements, newArray, Bind.bind, Except.bind, Pure.pure,
          Except.pure] at observable ⊢
        all_goals cases supported : inline.allocationSupported
        all_goals simp only [supported, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ite_true, ite_false] at observable ⊢
        all_goals try cases observable
        all_goals rename_i bits
        all_goals by_cases negative : bits.toInt < 0
        all_goals simp only [negative, ite_true, ite_false] at observable ⊢
        all_goals first
        | exact ⟨mapping, .refl mapping, .error _⟩
        | (cases allocated : CIL.Safety.allocateArray source inline bits.toInt.toNat with
           | error fault =>
             cases fault <;> simp only [allocated, SuccessOrThrow] at observable
             rename_i exception
             rw [allocateArray_throw_independent source target inline _ exception allocated]
             exact ⟨mapping, .refl mapping, .error _⟩
           | ok result =>
             obtain ⟨view, sourceAfter⟩ := result
             obtain ⟨targetAfter, targetAllocated, memories⟩ := related.allocateArray
               sourceFormed targetFormed staticBounds inline _ view sourceAfter allocated
             refine ⟨mapping.allocate, mapping.allocate_extends, ?_⟩
             simp only [targetAllocated]
             rw [← indices.values_extends mapping.allocate_extends rest restBounds]
             exact .ok (.next memories
               (frames.extend mapping.allocate_extends (fun _ _ scope => scope))))
      | reference classElement =>
        cases length <;> simp only [allocateElements, newReferenceArray, Bind.bind, Except.bind,
          Pure.pure, Except.pure] at observable ⊢
        all_goals try cases observable
        all_goals rename_i bits
        all_goals by_cases negative : bits.toInt < 0
        all_goals simp only [negative, ite_true, ite_false] at observable ⊢
        all_goals by_cases large : maxArrayLength < bits.toInt.toNat
        all_goals try simp only [gt_iff_lt, large, ite_true, ite_false] at observable ⊢
        all_goals first
        | exact ⟨mapping, .refl mapping, .error _⟩
        | (cases allocated : CIL.Safety.allocateObject source (referenceArrayType classElement)
              (objectFieldSlot * bits.toInt.toNat) with
           | error fault =>
             cases fault <;> simp only [allocated, SuccessOrThrow] at observable
             rename_i exception
             exact False.elim (allocateObject_not_thrown source _ _ exception allocated)
           | ok result =>
             obtain ⟨array, sourceAfter⟩ := result
             obtain ⟨targetAfter, targetAllocated, memories⟩ := related.allocateObject
               sourceFormed targetFormed staticBounds _ _ array sourceAfter allocated
             refine ⟨mapping.allocate, mapping.allocate_extends, ?_⟩
             simp only [targetAllocated]
             rw [← indices.values_extends mapping.allocate_extends rest restBounds]
             simpa only [List.map_cons, AllocationRenaming.value, LocalIndexMap.value,
               AllocationRenaming.managedReference, Pure.pure, Except.pure] using
               ResultRenamed.ok (FrameAction.Renamed.next (pc := pc + 1)
                 (stack := .object (.address array) :: rest) memories
                 (frames.extend mapping.allocate_extends (fun _ _ scope => scope))))
      | method signature => exact ⟨mapping, .refl mapping, .error _⟩
      | unsupported reason => exact ⟨mapping, .refl mapping, .error _⟩
  all_goals exact False.elim observable

#print axioms Memory.Renamed.stepNewarr

/-- Renaming transports the fresh string identity and preserves the heap budget check. -/
theorem Memory.Renamed.stepNewString {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (sourceBody targetBody : CIL.Method) (pc : Nat)
    (arguments stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody .newString pc arguments sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (step sourceBody .newString pc arguments sourceFrame stack source)
        (step targetBody .newString pc (arguments.map mapping.value)
          targetFrame (stack.map (indices.value mapping)) target) := by
  change SuccessOrThrow (do
    let (object, memory) ← newString source
    return FrameAction.next (pc + 1) (.object (.address object) :: stack) sourceFrame memory)
    at observable
  change ∃ later, mapping.Extends later ∧
    ResultRenamed later (FrameAction.Renamed indices later scopes)
      (do
        let (object, memory) ← newString source
        return FrameAction.next (pc + 1) (.object (.address object) :: stack) sourceFrame memory)
      (do
        let (object, memory) ← newString target
        return FrameAction.next (pc + 1)
          (.object (.address object) :: stack.map (indices.value mapping)) targetFrame memory)
  unfold newString at observable ⊢
  rw [related.heapBudget]
  cases budget : source.heapBudget with
  | some _ =>
    simp only [Bind.bind, Except.bind]
    exact ⟨mapping, .refl mapping, .error _⟩
  | none =>
    simp only [budget] at observable
    cases allocated : CIL.Safety.allocateObject source stringType 0 with
    | error fault =>
      simp only [allocated, Bind.bind, Except.bind] at observable
      cases fault <;> simp only [SuccessOrThrow] at observable
      rename_i exception
      exact False.elim (allocateObject_not_thrown source _ _ exception allocated)
    | ok result =>
      obtain ⟨object, sourceAfter⟩ := result
      obtain ⟨targetAfter, targetAllocated, memories⟩ := related.allocateObject sourceFormed
        targetFormed staticBounds _ _ object sourceAfter allocated
      refine ⟨mapping.allocate, mapping.allocate_extends, ?_⟩
      simp only [targetAllocated, Bind.bind, Except.bind]
      rw [← indices.values_extends mapping.allocate_extends stack bounds]
      simpa only [List.map_cons, AllocationRenaming.value, LocalIndexMap.value,
        AllocationRenaming.managedReference, Pure.pure, Except.pure] using
        ResultRenamed.ok (FrameAction.Renamed.next (pc := pc + 1)
          (stack := .object (.address object) :: stack) memories
          (frames.extend mapping.allocate_extends (fun _ _ scope => scope)))

#print axioms Memory.Renamed.stepNewString

end CIL.Safety
