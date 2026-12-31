import CIL.Safety.FixedStepHelpers
import CIL.Safety.NativeMethodTableRenaming
import CIL.Safety.SpanHomeRenaming
import CIL.Safety.SpanConstructionLemmas
import CIL.Safety.PoolRenaming
import CIL.Safety.CollectionRenaming
import CIL.Safety.ArrayResultRenaming
import CIL.Safety.SpanFieldRenaming
import CIL.Safety.StringRenaming
import CIL.Safety.StepComposition

/-! Argument loads, calls and returns preserve checked values and control flow. -/

namespace CIL.Safety

-- Stack lists are renamed by the local map of the frame that holds them.
variable {indices : LocalIndexMap}

/-- Allocation renaming preserves exactly the null managed reference. -/
private theorem managedReference_null_iff (mapping : AllocationRenaming)
    (reference : ManagedReference) :
    mapping.managedReference reference = .null ↔ reference = .null := by
  cases reference <;> simp [AllocationRenaming.managedReference]
#print axioms managedReference_null_iff

/-- Managed metadata identities are stable while checked argument references are renamed. -/
theorem Memory.Renamed.calliStep {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (signature : CIL.ManagedSignature) (tail : Bool) (link : Option CIL.Link) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (calliStep signature tail link sourceFrame stack source)) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (calliStep signature tail link sourceFrame stack source)
      (calliStep signature tail link targetFrame (stack.map (indices.value mapping)) target) := by
  unfold CIL.Safety.calliStep at observable ⊢
  split
  all_goals try simp only [*, List.map_cons, LocalIndexMap.value]
    at observable ⊢
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals try simp only [List.length_map, ← List.map_take, ← List.map_reverse, ← List.map_drop]
  all_goals repeat' first
    | exact .error _
    | exact .ok (FrameAction.Renamed.next related frames)
    | exact .ok (FrameAction.Renamed.call related)
    | exact .ok (FrameAction.Renamed.tailCall related)
    | (simp only [Bool.false_eq_true, Bool.true_eq, ite_false, ite_true] at observable ⊢)
    | contradiction
    | (apply (frames.callArguments related _ (by
        intro value member
        exact bounds value (List.mem_of_mem_take (List.mem_reverse.mp member)))).bind
       intro first second same
       subst second)
    | (split <;> try simp only [*, Bool.false_eq_true, ite_false, ite_true, Bind.bind,
        Except.bind, Pure.pure, Except.pure] at observable ⊢)
  all_goals try simp_all only [reduceCtorEq, forall_const, forall_eq', false_implies, true_implies]
  all_goals cases stack with
  | nil => simp_all [AllocationRenaming.value, LocalIndexMap.value, managedReference_null_iff]
  | cons head rest =>
    cases head <;>
      simp_all [AllocationRenaming.value, LocalIndexMap.value, managedReference_null_iff]
    all_goals cases rest with
    | nil => simp_all [AllocationRenaming.value, LocalIndexMap.value, managedReference_null_iff]
    | cons head rest =>
      cases head <;>
        simp_all [AllocationRenaming.value, LocalIndexMap.value, managedReference_null_iff] <;>
        (exfalso; solve_by_elim)
#print axioms Memory.Renamed.calliStep

/-- Renaming keeps a live object's runtime type, and maps the fault of any other reference. -/
private theorem Memory.Renamed.runtimeTypeOf {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (receiver : Reference)
    (bound : receiver.allocation < mapping.sourceLimit) :
    ResultRenamed mapping Eq (CIL.Safety.runtimeTypeOf source receiver)
      (CIL.Safety.runtimeTypeOf target (mapping.reference receiver)) := by
  have allocations := related.allocations receiver.allocation bound
  simp only [CIL.Safety.runtimeTypeOf, AllocationRenaming.reference,
    CIL.Safety.liveAllocation, checkedAt, Except.mapError, Bind.bind, Except.bind]
  generalize source.allocations receiver.allocation = sourceAllocation at allocations ⊢
  generalize target.allocations (mapping.image receiver.allocation) = targetAllocation
    at allocations ⊢
  cases allocations with
  | none => exact .error (.memory .missingAllocation (.address receiver) 0)
  | @some sourceDescriptor targetDescriptor descriptors =>
    obtain ⟨kinds, -, live, -⟩ := descriptors
    dsimp only
    rw [← live]
    cases sourceDescriptor.live with
    | false => exact .error (.memory .expiredLifetime (.address receiver) 0)
    | true =>
      simp only [ite_true, Pure.pure, Except.pure]
      revert kinds
      generalize sourceDescriptor.kind = sourceKind
      generalize targetDescriptor.kind = targetKind
      intro kinds
      cases kinds with
      | frame => exact .error .invalidState
      | same =>
        cases sourceKind
        all_goals first
          | exact .error .invalidState
          | exact .ok rfl
#print axioms Memory.Renamed.runtimeTypeOf

/-- Renaming a thrown reference preserves its runtime class and relocates memory faults. -/
private theorem Memory.Renamed.throwFault {mapping : AllocationRenaming} {indices : LocalIndexMap}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit) :
    CIL.Safety.throwFault target (stack.map (indices.value mapping)) =
      mapping.fault (CIL.Safety.throwFault source stack) := by
  cases stack with
  | nil => rfl
  | cons value rest =>
    cases value <;> try rfl
    case object reference =>
      cases reference with
      | null => rfl
      | address receiver =>
        have typed := related.runtimeTypeOf receiver (bounds _ (List.mem_cons_self ..))
        simp only [List.map_cons, LocalIndexMap.value, AllocationRenaming.value,
          AllocationRenaming.managedReference, CIL.Safety.throwFault]
        generalize CIL.Safety.runtimeTypeOf source receiver = left at typed ⊢
        generalize CIL.Safety.runtimeTypeOf target (mapping.reference receiver) = right at typed ⊢
        cases typed with
        | error => rfl
        | ok same =>
          cases same
          rename_i runtime
          dsimp only [AllocationRenaming.reference]
          by_cases away : (receiver.offset != 0) = true
          · simp only [away, ite_true]; rfl
          · simp only [away, ite_false]
            cases CIL.Extraction.runtimeException? runtime.identity with
            | some => rfl
            | none =>
              cases runtime.lineage.any fun base =>
                CIL.Safety.exceptionClasses.any (CIL.Safety.sameClass base · == some true) <;> rfl

#print axioms Memory.Renamed.throwFault

/-- Renaming keeps a live object's runtime class, so a virtual call selects the same body and
    fails with the same, renamed, fault. -/
private theorem Memory.Renamed.virtualTarget {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (receiver : Reference)
    (bound : receiver.allocation < mapping.sourceLimit)
    (targets : List (CIL.Extraction.TypeExpr × Nat)) :
    ResultRenamed mapping (fun left right => right = left)
      (CIL.Safety.virtualTarget source targets receiver)
      (CIL.Safety.virtualTarget target targets (mapping.reference receiver)) := by
  unfold CIL.Safety.virtualTarget
  apply (related.runtimeTypeOf receiver bound).bind
  intro runtime other same
  subst same
  split
  · exact .ok rfl
  · exact .error outsideDispatchTable
#print axioms Memory.Renamed.virtualTarget

/-- Renaming keeps a type test's outcome: the same runtime lineage decides it, and a passing
    reference stays the renamed reference. -/
private theorem Memory.Renamed.objectTest {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (reference : ManagedReference)
    (bound : reference.Below mapping.sourceLimit) (type : CIL.Extraction.TypeExpr)
    (throwing : Bool) :
    ResultRenamed mapping (fun left right => right = mapping.managedReference left)
      (CIL.Safety.objectTest source type throwing reference)
      (CIL.Safety.objectTest target type throwing (mapping.managedReference reference)) := by
  unfold CIL.Safety.objectTest
  apply (related.formObject reference bound).bind
  intro formed otherFormed _
  cases reference with
  | null => exact .ok rfl
  | address object =>
    simp only [AllocationRenaming.managedReference]
    apply (related.runtimeTypeOf object bound).bind
    intro runtime other same
    subst same
    split
    · exact .ok rfl
    · split
      · exact .error _
      · exact .ok rfl
#print axioms Memory.Renamed.objectTest

/-- A `castclass` (`throwing`) or `isinst` transports as a step to the next pc: renaming keeps
    null, the tested runtime class and the cast's exception. -/
private theorem Memory.Renamed.stepTypeTest {indices : LocalIndexMap}
    {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop} {source target : Memory}
    {sourceFrame targetFrame : Frame} (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceBody targetBody : CIL.Method) (operation : CIL.Instruction)
    (type : CIL.Extraction.TypeExpr) (throwing : Bool)
    (tests : operation = .castclass type ∧ throwing = true ∨
      operation = .isinst type ∧ throwing = false)
    (pc : Nat) (arguments stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (step sourceBody operation pc arguments sourceFrame stack source)
      (step targetBody operation pc (arguments.map mapping.value)
        targetFrame (stack.map (indices.value mapping)) target) := by
  have faults (first : Value) (rest : List Value) (other : ∀ reference, first ≠ .object reference)
      (operation : CIL.Instruction)
      (either : operation = .castclass type ∨ operation = .isinst type) :
      ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
        (step sourceBody operation pc arguments sourceFrame (first :: rest) source)
        (step targetBody operation pc (arguments.map mapping.value)
          targetFrame ((first :: rest).map (indices.value mapping)) target) := by
    cases first
    case object reference => exact (other reference rfl).elim
    case scalar value =>
      rcases either with rfl | rfl <;> cases value <;> exact ResultRenamed.error _
    all_goals rcases either with rfl | rfl <;> exact ResultRenamed.error _
  match stack, bounds with
  | [], _ => rcases tests with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ResultRenamed.error _
  | first :: rest, bounds =>
    by_cases tested : ∃ reference, first = .object reference
    · obtain ⟨reference, rfl⟩ := tested
      have below : reference.Below mapping.sourceLimit := bounds _ List.mem_cons_self
      have arm (body : CIL.Method) (arguments : List Value) (frame : Frame)
          (reference : ManagedReference) (rest : List Value) (memory : Memory) :
          step body operation pc arguments frame (.object reference :: rest) memory = (do
            let result ← CIL.Safety.objectTest memory type throwing reference
            return .next (pc + 1) (.object result :: rest) frame memory) := by
        rcases tests with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cil_kernel_rfl
      rw [List.map_cons, arm]
      simp only [LocalIndexMap.value]
      rw [arm]
      refine (related.objectTest reference below type _).bind _ _ ?_
      intro left right same
      subst same
      exact .ok (.next related frames)
    · exact faults first rest (fun reference same => tested ⟨reference, same⟩) operation
        (tests.imp And.left And.left)
#print axioms Memory.Renamed.stepTypeTest



/-- Running `model` for a call without a link transports under every allocation renaming:
    related bodies, well-formed source memories, frames and stacks whose source run succeeds or
    throws step to related results. -/
def _root_.CIL.RuntimeModel.FixedStepRenamed (model : CIL.RuntimeModel) : Prop :=
  ∀ {indices : LocalIndexMap} {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} {sourceFrame targetFrame : Frame},
    Memory.Renamed mapping scopes source target →
    Frame.Renamed indices mapping scopes sourceFrame targetFrame → source.WellFormed →
    ∀ (sourceBody targetBody : CIL.Method), StepMetadata sourceBody targetBody →
    ∀ (pc : Nat) (stack : List Value), (∀ value ∈ stack, value.Below mapping.sourceLimit) →
    SuccessOrThrow (modelStep (some model) sourceBody pc sourceFrame stack source) →
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (modelStep (some model) sourceBody pc sourceFrame stack source)
      (modelStep (some model) targetBody pc targetFrame (stack.map (indices.value mapping)) target)

/-- Runtime calls may extend the allocation map while retaining every earlier correspondence. -/
def _root_.CIL.RuntimeModel.StepRenamed (model : CIL.RuntimeModel) : Prop :=
  ∀ {indices : LocalIndexMap} {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} {sourceFrame targetFrame : Frame},
    Memory.Renamed mapping scopes source target →
    Frame.Renamed indices mapping scopes sourceFrame targetFrame →
    source.WellFormed → target.WellFormed →
    (∀ binding ∈ source.staticBindings, binding.2.allocation < mapping.sourceLimit) →
    ∀ (sourceBody targetBody : CIL.Method), StepMetadata sourceBody targetBody →
    ∀ (pc : Nat) (stack : List Value), (∀ value ∈ stack, value.Below mapping.sourceLimit) →
    SuccessOrThrow (modelStep (some model) sourceBody pc sourceFrame stack source) →
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (modelStep (some model) sourceBody pc sourceFrame stack source)
        (modelStep (some model) targetBody pc targetFrame
          (stack.map (indices.value mapping)) target)

/-- A runtime call that retains its allocation map also satisfies the allocating-call contract. -/
theorem _root_.CIL.RuntimeModel.FixedStepRenamed.extending {model : CIL.RuntimeModel}
    (fixed : model.FixedStepRenamed) : model.StepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames formed _ _
    sourceBody targetBody metadata pc stack bounds observable
  exact ⟨mapping, .refl _, fixed related frames formed sourceBody targetBody metadata
    pc stack bounds observable⟩

#print axioms CIL.RuntimeModel.FixedStepRenamed.extending

/-- The `System.Object` constructor's model drops the receiver alike on both sides. -/
theorem objectConstructor_stepRenamed : CIL.RuntimeModel.objectConstructor.FixedStepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames _ _ _ _ pc
    stack _ _
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel]
  split
  · exact .error _
  cases stack with
  | nil => exact .error _
  | cons value rest => exact .ok (.next related frames)

#print axioms objectConstructor_stepRenamed

/-- An intrinsic's model reads only scalar operands and the profile, which related bodies share,
    so both sides fault alike or push the same value. -/
theorem intrinsic_stepRenamed (operation : CIL.Intrinsic) (argc : Nat) :
    (CIL.RuntimeModel.intrinsic operation argc).FixedStepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames _ sourceBody
    targetBody metadata pc stack _ _
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel, intrinsicCall,
    metadata.profile, List.length_map, ← List.map_take, ← List.map_drop, ← List.map_reverse]
  split
  · exact .error _
  split
  · exact .error _
  split
  · exact .error _
  apply (indices.scalarOperands mapping _).bind
  intro values otherValues same
  subst otherValues
  apply (mapping.checkedIntrinsic _ _).bind
  intro value otherValue same
  subst otherValue
  apply (related.checkedValue _ (by trivial)).bindWithSuccess
  intro checked otherChecked checkedStep same
  subst otherChecked
  rw [indices.push_of_not_home mapping _ (checkedValue_not_spanHome checkedStep)]
  exact .ok (.next related frames)

#print axioms intrinsic_stepRenamed

/-- A memory operation's model runs as that operation, which transports its successful effect or
    named throw on the corresponding allocations. -/
theorem memory_stepRenamed (operation : CIL.MemoryOp) :
    (CIL.RuntimeModel.memory operation).FixedStepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames formed _ _ _
    pc stack bounds observable
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel,
    CIL.RuntimeModel.observerCount] at observable ⊢
  by_cases observed : unspecifiedOperands operation.argumentCount stack = true
  · simp only [observed, ite_true]
    exact .error _
  simp only [observed, Bool.false_eq_true, ite_false] at observable ⊢
  apply (frames.viewOperands related (viewOperandCount operation) stack bounds).bindWithSuccess
  intro viewed otherViewed sourceViewed operandsRelated
  obtain ⟨rfl, viewedBounds⟩ := operandsRelated
  apply (related.spanFieldOperandsResult (indices := indices) formed
    (spanFieldOperandCount operation) viewed viewedBounds).bindWithSuccess
  intro fielded otherFielded sourceFielded fieldedRelated
  obtain ⟨rfl, fieldedBounds⟩ := fieldedRelated
  apply (related.memoryInstructionResult operation formed fielded fieldedBounds
    ((observable.bind_right sourceViewed).bind_right sourceFielded).bind_left).bind
  intro left right ⟨memories, values⟩
  rw [values]
  exact .ok (.next memories frames)

#print axioms memory_stepRenamed

/-- A typed transfer reads or writes the corresponding bytes in the renamed allocations. -/
theorem typedTransfer_stepRenamed (kind : CIL.TransferKind) (store : Bool) :
    (CIL.RuntimeModel.typedTransfer kind store).FixedStepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames formed _ _ _
    pc stack bounds observable
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel,
    typedTransferCall, CIL.RuntimeModel.observerCount] at observable ⊢
  by_cases observed : unspecifiedOperands (if store then 2 else 1) stack = true
  · simp only [observed, ite_true]
    exact .error _
  simp only [observed, Bool.false_eq_true, ite_false] at observable ⊢
  apply (related.observedTransferResult kind store formed stack bounds observable.bind_left).bind
  intro left right ⟨memories, values⟩
  rw [values]
  exact .ok (.next memories frames)

#print axioms typedTransfer_stepRenamed

/-- A constant's model pushes the same scalar on both sides and touches no memory. -/
theorem constant_stepRenamed (value : CIL.W32) :
    (CIL.RuntimeModel.constant value).FixedStepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames _ _ _ _ pc
    stack _ _
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel]
  split
  · exact .error _
  exact .ok (.next related frames)

#print axioms constant_stepRenamed

/-- GetTypeFromHandle preserves the handle's type across allocation renaming. -/
theorem typeFromHandle_stepRenamed : CIL.RuntimeModel.typeFromHandle.FixedStepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames
    _ _ _ _ pc stack _ _
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel]
  split
  · exact .error _
  cases stack with
  | nil => exact .error _
  | cons head rest => cases head <;> first
    | exact .error _
    | exact .ok (FrameAction.Renamed.next related frames)

#print axioms typeFromHandle_stepRenamed

/-- Runtime type equality reads scoped type identities, which are invariant under renaming. -/
theorem typeEquality_stepRenamed (equal : Bool) :
    (CIL.RuntimeModel.typeEquality equal).FixedStepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames
    _ _ _ _ pc stack _ _
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel]
  split
  · exact .error _
  rcases stack with _ | ⟨right, _ | ⟨left, rest⟩⟩
  · exact .error _
  · cases right <;> exact .error _
  cases right <;> try exact .error _
  cases left <;> try exact .error _
  simp only [List.map_cons, LocalIndexMap.value]
  apply (mapping.runtimeTypeEqual _ _).bind
  intro first second same
  subst second
  exact .ok (.next related frames)

#print axioms typeEquality_stepRenamed

/-- A feature getter reads the common profile and preserves both frames and memories. -/
theorem feature_stepRenamed (feature : CIL.Feature) :
    (CIL.RuntimeModel.feature feature).FixedStepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames _ sourceBody
    targetBody metadata pc stack _ _
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel, featureCall,
    metadata.profile]
  split
  · exact .error _
  exact .ok (.next related frames)

#print axioms feature_stepRenamed

/-- A reference comparison reads the renamed references of the same allocations, so both sides
    fault alike or push the same flag. -/
theorem referenceCompare_stepRenamed (relation : CIL.ReferenceRelation) :
    (CIL.RuntimeModel.referenceCompare relation).FixedStepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames _ _ _ _ pc
    stack bounds _
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel,
    CIL.RuntimeModel.observerCount]
  by_cases observed : unspecifiedOperands 2 stack = true
  · simp only [observed, ite_true]
    exact .error _
  simp only [observed, Bool.false_eq_true, ite_false]
  rcases stack with _ | ⟨right, _ | ⟨left, rest⟩⟩
  · exact .error _
  · cases right <;> exact .error _
  have rightBound := bounds right (by simp)
  have leftBound := bounds left (by simp)
  cases right <;> cases left <;>
    simp only [List.map_cons, LocalIndexMap.value,
      referenceCompareCall] <;>
    first
    | exact .error _
    | (simp only [Value.Below] at rightBound leftBound
       cases relation
       · apply (related.referenceEqual _ _ leftBound rightBound).bind
         intro holds other same; cases same; exact .ok (.next related frames)
       · apply (related.referenceLess _ _ leftBound rightBound).bind
         intro holds other same; cases same; exact .ok (.next related frames)
       · apply (related.referenceLess _ _ rightBound leftBound).bind
         intro holds other same; cases same; exact .ok (.next related frames))

#print axioms referenceCompare_stepRenamed

/-- Reference subtraction preserves the mapped address and its readonly restriction. -/
theorem referenceSubtract_stepRenamed : CIL.RuntimeModel.referenceSubtract.FixedStepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames _ _ _ _ pc
    stack bounds _
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel,
    CIL.RuntimeModel.observerCount]
  by_cases observed : unspecifiedOperands 2 stack = true
  · simp only [observed, ite_true]
    exact .error _
  simp only [observed, Bool.false_eq_true, ite_false]
  rcases stack with _ | ⟨offset, _ | ⟨reference, rest⟩⟩
  · exact .error _
  · cases offset <;> exact .error _
  have bound := bounds reference (by simp)
  cases offset <;> cases reference <;>
    simp only [List.map_cons, LocalIndexMap.value,
      referenceSubtractCall] <;>
    first
    | exact .error _
    | (apply (related.referenceSubtract _ bound _).bind
       intro value other same
       cases same
       exact .ok (.next related frames))

#print axioms referenceSubtract_stepRenamed

/-- `SkipInit` forms its renamed out reference on both sides and writes nothing. -/
theorem skipInit_stepRenamed : CIL.RuntimeModel.skipInit.FixedStepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames _ _ _ _ pc
    stack bounds _
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel,
    CIL.RuntimeModel.observerCount]
  by_cases observed : unspecifiedOperands 1 stack = true
  · simp only [observed, ite_true]
    exact .error _
  simp only [observed, Bool.false_eq_true, ite_false]
  rcases stack with _ | ⟨top, rest⟩
  · exact .error _
  have bound := bounds top (by simp)
  cases top <;>
    simp only [List.map_cons, LocalIndexMap.value, skipInitCall] <;>
    first
    | exact .error _
    | (simp only [Value.Below] at bound
       apply (related.formValue _ bound).bind
       intro formed other same
       exact .ok (.next related frames))

#print axioms skipInit_stepRenamed

/-- A span constructor run in place builds related views and stores them in the slot the renamed
    home names, or faults alike on both sides. -/
theorem spanInPlace_stepRenamed (constructor : CIL.SpanConstructor) :
    (CIL.RuntimeModel.spanInPlace constructor).FixedStepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames formed _ _ _
    pc stack bounds observable
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel,
    CIL.RuntimeModel.observerCount] at observable ⊢
  by_cases observed : unspecifiedOperands constructor.operation.argumentCount stack = true
  · simp only [observed, ite_true]
    exact .error _
  simp only [observed, Bool.false_eq_true, ite_false, spanInPlaceCall] at observable ⊢
  apply (related.memoryInstructionResult _ formed stack bounds
    observable.bind_left).bindWithSuccess
  intro result otherResult constructed results
  obtain ⟨after, values⟩ := result
  obtain ⟨otherAfter, otherValues⟩ := otherResult
  obtain ⟨memories, rfl⟩ := results
  rcases values with _ | ⟨value, _ | ⟨home, rest⟩⟩
  · exact .error .invalidState
  · exact .error .invalidState
  cases home
  case spanHome position =>
    simp only [List.map_cons, LocalIndexMap.value]
    obtain ⟨rfl, valid⟩ :=
      spanConstructor_result constructor source after stack value _ constructed
    have valueBound : value.Below mapping.sourceLimit := by
      rw [related.sourceLimit]
      exact valid.below formed
    have slots := frames.locals.getElem?_all position
    generalize sourceFound : sourceFrame.locals[position]? = sourceSlot at slots ⊢
    generalize targetFound : targetFrame.locals[indices.index position]? = targetSlot at slots ⊢
    cases slots with
    | none => exact .error .invalidState
    | @some slot otherSlot slots =>
      rcases slots with ⟨bounded, rfl⟩
      cases slot with
      | span width writable view =>
        by_cases shaped : (constructor.shape != (width, writable)) = true
        · simp only [AllocationRenaming.localSlot, shaped, ite_true]
          exact .error _
        simp only [AllocationRenaming.localSlot, shaped, Bool.false_eq_true, ite_false]
        apply (memories.storeLocal (indices := indices) (.span width writable view) value bounded
          valueBound).bindWithSuccess
        intro result otherResult stored results
        obtain ⟨slotAfter, sourceAfter⟩ := result
        obtain ⟨otherSlotAfter, targetAfter⟩ := otherResult
        rcases results with ⟨slotsEqual, storedMemories⟩
        change otherSlotAfter = mapping.localSlot slotAfter at slotsEqual
        subst otherSlotAfter
        have positionBound : position < indices.sourceLength := by
          rw [← frames.locals.lengths.1]
          exact (List.getElem?_eq_some_iff.mp sourceFound).1
        exact .ok (.next storedMemories (frames.setLocal position positionBound slotAfter
          (storeLocal_below bounded valueBound stored)))
      | _ => exact .error .invalidState
  all_goals exact .error .invalidState

#print axioms spanInPlace_stepRenamed

/-- `Array.Empty<T>()` extends the allocation correspondence with its fresh empty array. -/
theorem emptyArray_stepRenamed (element : CIL.ArrayElement) :
    (CIL.RuntimeModel.emptyArray element).StepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames formed
    targetFormed staticBounds sourceBody targetBody metadata pc stack bounds observable
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel]
  split
  · exact ⟨mapping, .refl _, .error _⟩
  obtain ⟨later, extension, result⟩ :=
    related.emptyArray formed targetFormed staticBounds element
  refine ⟨later, extension, ?_⟩
  generalize emptyArray source element = left at result ⊢
  generalize emptyArray target element = right at result ⊢
  cases result with
  | error fault => exact .error fault
  | @ok left right same =>
    obtain ⟨view, memory⟩ := left
    obtain ⟨otherView, otherMemory⟩ := right
    obtain ⟨rfl, memories⟩ := same
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [← indices.values_extends extension stack bounds]
    exact .ok (.next memories (frames.extend extension (fun _ _ proof => proof)))

#print axioms emptyArray_stepRenamed

/-- `ToArray` reads the corresponding span and pairs the fresh arrays that take its bytes. -/
theorem spanToArray_stepRenamed (element : CIL.ArrayElement) :
    (CIL.RuntimeModel.spanToArray element).StepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames formed
    targetFormed staticBounds sourceBody targetBody metadata pc stack bounds observable
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel]
  split
  · exact ⟨mapping, .refl _, .error _⟩
  apply (frames.viewOperands related 1 stack bounds).bindExtending
  intro viewed otherViewed _ operandsRelated
  obtain ⟨rfl, viewedBounds⟩ := operandsRelated
  apply (related.spanFieldOperandsResult (indices := indices) formed 1 viewed
    viewedBounds).bindExtending
  intro fielded otherFielded _ fieldedRelated
  obtain ⟨rfl, fieldedBounds⟩ := fieldedRelated
  cases fielded with
  | nil => exact ⟨mapping, .refl _, .error _⟩
  | cons value rest =>
    cases value with
    | bufferSpan view =>
      have viewBound : view.reference.Below mapping.sourceLimit :=
        fieldedBounds _ (List.mem_cons_self ..)
      have restBounds : ∀ value ∈ rest, value.Below mapping.sourceLimit := fun value member =>
        fieldedBounds value (List.mem_cons_of_mem _ member)
      simp only [spanToArrayInstruction, List.map_cons, LocalIndexMap.value]
      obtain ⟨later, extension, result⟩ :=
        related.spanToArray formed targetFormed staticBounds element view viewBound
      refine ⟨later, extension, ?_⟩
      generalize spanToArray source element view = left at result ⊢
      generalize spanToArray target element (mapping.spanView view) = right at result ⊢
      cases result with
      | error fault => exact .error fault
      | @ok left right same =>
        obtain ⟨array, memory⟩ := left
        obtain ⟨otherArray, otherMemory⟩ := right
        obtain ⟨rfl, memories⟩ := same
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
        rw [← indices.values_extends extension rest restBounds]
        exact .ok (.next memories (frames.extend extension (fun _ _ proof => proof)))
    | _ => exact ⟨mapping, .refl _, .error _⟩

#print axioms spanToArray_stepRenamed

/-- Pool calls preserve checked ownership while Rent extends the allocation correspondence. -/
theorem arrayPool_stepRenamed (operation : CIL.ArrayPoolOperation) (element : CIL.ArrayElement) :
    (CIL.RuntimeModel.arrayPool operation element).StepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames formed
    targetFormed staticBounds sourceBody targetBody metadata pc stack bounds observable
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel]
  split
  · exact ⟨mapping, .refl _, .error _⟩
  rename_i guarded
  clear guarded observable
  cases operation with
  | shared =>
    refine ⟨mapping, .refl _, ?_⟩
    simp only [arrayPoolInstruction]
    have result := related.sharedPool element
    generalize sharedPool source element = left at result ⊢
    generalize sharedPool target element = right at result ⊢
    cases result with
    | error fault => exact .error fault
    | ok same =>
      subst_vars
      exact .ok (.next related frames)
  | rent =>
    cases stack with
    | nil => exact ⟨mapping, .refl _, .error _⟩
    | cons value rest =>
      cases value <;> try exact ⟨mapping, .refl _, .error _⟩
      rename_i scalar
      cases scalar <;> try exact ⟨mapping, .refl _, .error _⟩
      rename_i minimumLength
      cases rest with
      | nil => exact ⟨mapping, .refl _, .error _⟩
      | cons value rest =>
        cases value <;> try exact ⟨mapping, .refl _, .error _⟩
        rename_i receiver
        have receiverBound : receiver.Below mapping.sourceLimit :=
          bounds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have restBounds : ∀ value ∈ rest, value.Below mapping.sourceLimit := fun value member =>
          bounds value (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
        simp only [arrayPoolInstruction, List.map_cons, LocalIndexMap.value]
        obtain ⟨later, extension, result⟩ := related.rentArray formed targetFormed staticBounds
          element receiver minimumLength receiverBound
        refine ⟨later, extension, ?_⟩
        generalize rentArray source element receiver minimumLength = left at result ⊢
        generalize rentArray target element (mapping.managedReference receiver) minimumLength =
          right at result ⊢
        cases result with
        | error fault => exact .error fault
        | @ok left right same =>
          obtain ⟨view, memory⟩ := left
          obtain ⟨otherView, otherMemory⟩ := right
          obtain ⟨rfl, memories⟩ := same
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [← indices.values_extends extension rest restBounds]
          exact .ok (.next memories (frames.extend extension (fun _ _ proof => proof)))
  | release =>
    refine ⟨mapping, .refl _, ?_⟩
    cases stack with
    | nil => exact .error _
    | cons value rest =>
      cases value <;> try exact .error _
      rename_i scalar
      cases scalar <;> try exact .error _
      rename_i clear
      cases rest with
      | nil => exact .error _
      | cons value rest =>
        cases value <;> try exact .error _
        case' object reference =>
          cases reference <;> try exact .error _
          let view : ArrayView := ⟨.null, 0, element⟩
          have viewBound : view.reference.Below mapping.sourceLimit := trivial
        case' array view =>
          have viewBound : view.reference.Below mapping.sourceLimit :=
            bounds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        all_goals
          cases rest with
          | nil => exact .error _
          | cons value rest =>
            cases value <;> try exact .error _
            rename_i receiver
            have receiverBound : receiver.Below mapping.sourceLimit :=
              bounds (.object receiver) (by simp)
            simp only [arrayPoolInstruction, List.map_cons, LocalIndexMap.value,
              show mapping.managedReference .null = .null from rfl]
            have result := related.returnArray formed element receiver view (clear.setWidth 8 != 0)
              receiverBound viewBound
            generalize returnArray source element receiver view (clear.setWidth 8 != 0) = left
              at result ⊢
            generalize targetCall : returnArray target element (mapping.managedReference receiver)
              (mapping.arrayView view) (clear.setWidth 8 != 0) = right at result ⊢
            try erw [targetCall]
            cases result with
            | error fault => exact .error fault
            | ok memories => exact .ok (.next memories frames)

#print axioms arrayPool_stepRenamed

/-- List calls keep their related contents while construction extends the allocation map. -/
theorem list_stepRenamed (operation : CIL.ListOperation) (owner : CIL.Extraction.TypeExpr)
    (element : CIL.ArrayElement) :
    (CIL.RuntimeModel.list operation owner element).StepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames formed
    targetFormed staticBounds sourceBody targetBody metadata pc stack bounds observable
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel]
  split
  · exact ⟨mapping, .refl _, .error _⟩
  rename_i guarded
  clear guarded observable
  obtain ⟨later, extension, result⟩ := related.listInstruction (indices := indices) formed
    targetFormed staticBounds operation owner element stack bounds
  refine ⟨later, extension, ?_⟩
  generalize listInstruction operation owner element stack source = left at result ⊢
  generalize listInstruction operation owner element (stack.map (indices.value mapping)) target =
    right at result ⊢
  cases result with
  | error fault => exact .error fault
  | @ok left right same =>
    obtain ⟨memory, values⟩ := left
    obtain ⟨otherMemory, otherValues⟩ := right
    obtain ⟨memories, rfl⟩ := same
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    exact .ok (.next memories (frames.extend extension (fun _ _ proof => proof)))

#print axioms list_stepRenamed

/-- Related memories hold the same stack probe answers, since renaming keeps them. -/
theorem Memory.Renamed.stackProbes {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target) :
    target.pools.stackProbes = source.pools.stackProbes :=
  (congrArg PoolState.stackProbes related.pools).trans rfl

#print axioms Memory.Renamed.stackProbes

/-- Consuming the same stack probe answers keeps memories related. -/
theorem Memory.Renamed.probed {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop}
    {source target : Memory} (related : Memory.Renamed mapping scopes source target)
    (remaining : List Bool) :
    Memory.Renamed mapping scopes (probedMemory source remaining)
      (probedMemory target remaining) :=
  { related with
    pools := (congrArg (fun pools : PoolState => ({ pools with stackProbes := remaining } :
      PoolState)) related.pools).trans rfl }

#print axioms Memory.Renamed.probed

/-- A stack probe pushes the same supplied answer on both sides and consumes it alike. -/
theorem stackProbe_stepRenamed : CIL.RuntimeModel.stackProbe.FixedStepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames _ _ _ _ pc
    stack _ _
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel,
    related.stackProbes]
  split
  · exact .error _
  cases source.pools.stackProbes with
  | nil => exact .error _
  | cons _ remaining => exact .ok (.next (related.probed remaining) frames)

#print axioms stackProbe_stepRenamed

/-- `new string(char, int)` throws alike, loads the related literal or creates related strings.
    The allocation map is extended by the new string. -/
theorem stringFill_stepRenamed : CIL.RuntimeModel.stringFill.StepRenamed := by
  intro indices mapping scopes source target sourceFrame targetFrame related frames formed
    targetFormed staticBounds sourceBody targetBody metadata pc stack bounds observable
  simp only [modelStep, observedCall, indices.unspecifiedOperands mapping, runModel,
    CIL.RuntimeModel.observerCount] at observable ⊢
  by_cases observed : unspecifiedOperands 2 stack = true
  · simp only [observed, ite_true]
    exact ⟨mapping, .refl _, .error _⟩
  simp only [observed, Bool.false_eq_true, ite_false] at observable ⊢
  obtain ⟨later, extension, result⟩ := related.stringFillInstruction (indices := indices)
    formed targetFormed staticBounds stack bounds observable.bind_left
  refine ⟨later, extension, ?_⟩
  apply result.bind
  intro left right ⟨memories, values⟩
  rw [values]
  exact .ok (.next memories (frames.extend extension (fun _ _ proof => proof)))

#print axioms stringFill_stepRenamed

/-- A catalog entry whose calls do not allocate also preserves an extensible allocation map. -/
private theorem fixedEntry_stepRenamed {entry : CIL.Extraction.ModelEntry}
    (fixed : entry.Yields CIL.RuntimeModel.FixedStepRenamed) :
    entry.Yields CIL.RuntimeModel.StepRenamed := by
  intro environment method model resolved
  exact CIL.RuntimeModel.FixedStepRenamed.extending (fixed environment method model resolved)

#print axioms fixedEntry_stepRenamed

open CIL.Extraction in
/-- Every model of a registered family transports under an allocation renaming. -/
theorem runtimeModel_stepRenamed {environment : CIL.LayoutEnvironment}
    {opcode : CIL.CallOpcode} {method : CIL.Extraction.MethodRef} {model : CIL.RuntimeModel}
    (found : CIL.Extraction.runtimeModel environment opcode method = some model) :
    model.StepRenamed := by
  refine runtimeModel_yields (property := CIL.RuntimeModel.StepRenamed) ?_ found
  intro entry member
  obtain ⟨family, listed, member⟩ := List.mem_flatten.mp member
  simp only [modelFamilies, List.mem_cons, List.not_mem_nil] at listed
  repeat' rcases listed with rfl | listed
  all_goals first
    | exact arrayPoolEntries_yields arrayPool_stepRenamed entry member
    | exact listEntries_yields list_stepRenamed entry member
    | exact arrayResultEntries_yields emptyArray_stepRenamed spanToArray_stepRenamed entry member
    | (obtain rfl := List.mem_singleton.mp member
       exact ModelEntry.exact_yields.mpr stringFill_stepRenamed)
    | apply fixedEntry_stepRenamed
  · obtain rfl := List.mem_singleton.mp member
    exact ModelEntry.exact_yields.mpr objectConstructor_stepRenamed
  · exact runtimeTypeEntries_yields (property := CIL.RuntimeModel.FixedStepRenamed)
      typeFromHandle_stepRenamed typeEquality_stepRenamed entry member
  · exact vectorEntries_yields intrinsic_stepRenamed entry member
  · exact vectorHelperEntries_yields intrinsic_stepRenamed constant_stepRenamed
      memory_stepRenamed entry member
  · exact hardwareEntries_yields intrinsic_stepRenamed entry member
  · exact integerMathEntries_yields intrinsic_stepRenamed entry member
  · exact wideArithmeticEntries_yields intrinsic_stepRenamed memory_stepRenamed entry member
  · exact wideIntegerEntries_yields intrinsic_stepRenamed entry member
  · exact binaryEntries_yields memory_stepRenamed entry member
  · exact bitEntries_yields intrinsic_stepRenamed entry member
  · exact truncatingEntries_yields intrinsic_stepRenamed entry member
  · exact unsafeEntries_yields constant_stepRenamed referenceCompare_stepRenamed
      skipInit_stepRenamed entry member
  · exact platformEntries_yields feature_stepRenamed constant_stepRenamed entry member
  · exact referenceContentEntries_yields constant_stepRenamed entry member
  · exact guardEntries_yields memory_stepRenamed entry member
  · exact compareEntries_yields memory_stepRenamed entry member
  · exact nullableEntries_yields memory_stepRenamed entry member
  · exact marshalEntries_yields memory_stepRenamed entry member
  · exact unsafeReinterpretEntries_yields memory_stepRenamed entry member
  · exact unsafeReferenceEntries_yields memory_stepRenamed entry member
  · exact unsafeOffsetEntries_yields (property := CIL.RuntimeModel.FixedStepRenamed)
      memory_stepRenamed referenceSubtract_stepRenamed entry member
  · exact unsafeTransferEntries_yields memory_stepRenamed typedTransfer_stepRenamed entry member
  · exact unsafeBlockEntries_yields memory_stepRenamed entry member
  · exact spanEntries_yields memory_stepRenamed entry member
  · exact asSpanEntries_yields memory_stepRenamed entry member
  · obtain rfl := List.mem_singleton.mp member
    exact staticSpanEntry_yields memory_stepRenamed
  · exact spanBulkEntries_yields memory_stepRenamed entry member
  · exact sequenceEqualEntries_yields memory_stepRenamed entry member
  · exact spanSearchEntries_yields memory_stepRenamed entry member
  · exact spanReverseEntries_yields memory_stepRenamed entry member
  · exact spanConstructorEntries_yields memory_stepRenamed spanInPlace_stepRenamed entry member
  · exact memoryEntries_yields memory_stepRenamed entry member
  · exact memoryConstructorEntries_yields memory_stepRenamed spanInPlace_stepRenamed entry member
  · exact asMemoryEntries_yields memory_stepRenamed entry member
  · exact valueTupleEntries_yields intrinsic_stepRenamed entry member
  · obtain rfl := List.mem_singleton.mp member
    exact ModelEntry.exact_yields.mpr stackProbe_stepRenamed

#print axioms runtimeModel_stepRenamed

/-- Virtual calls preserve receiver checks and extend the allocation map for modeled rentals. -/
private theorem Memory.Renamed.stepCallvirt {indices : LocalIndexMap}
    {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop} {source target : Memory}
    {sourceFrame targetFrame : Frame} (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (formed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (sourceBody targetBody : CIL.Method) (method : CIL.Extraction.MethodRef) (pc : Nat)
    (metadata : StepMetadata sourceBody targetBody)
    (arguments stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody (.callvirt method) pc arguments sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
    ResultRenamed later (FrameAction.Renamed indices later scopes)
      (step sourceBody (.callvirt method) pc arguments sourceFrame stack source)
      (step targetBody (.callvirt method) pc (arguments.map mapping.value)
        targetFrame (stack.map (indices.value mapping)) target) := by
  unfold step at observable ⊢
  simp only [indices.unspecifiedOperands mapping, List.length_map, metadata.linkAt pc,
    metadata.environment,
    ← List.map_take, ← List.map_drop, ← List.map_reverse] at observable ⊢
  by_cases guard : unspecifiedOperands (observerCount (.callvirt method)) stack = true
  · simp only [guard, ite_true]
    exact ⟨mapping, .refl _, .error _⟩
  · simp only [guard, Bool.false_eq_true, ite_false] at observable ⊢
    -- The dispatch table is the link's; both bodies read the same one.
    generalize method.argumentCount = argc at observable ⊢
    generalize sourceBody.linkAt pc = link at observable ⊢
    rcases link with _ | link
    · cases found : CIL.Extraction.runtimeModel sourceBody.environment .callvirt method with
      | none => exact ⟨mapping, .refl _, .error _⟩
      | some model =>
        rw [found] at observable
        exact runtimeModel_stepRenamed found related frames formed targetFormed staticBounds
          sourceBody targetBody metadata pc stack bounds observable
    refine ⟨mapping, .refl _, ?_⟩
    cases link <;> try exact .error _
    case direct callee =>
      try dsimp only
      by_cases short : stack.length < argc
      · simp only [short, ite_true]
        exact .error _
      · simp only [short, ite_false]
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
          exact .error fault
        | ok operands =>
          rw [checked] at checks
          obtain ⟨targetOperands, targetChecked, rfl⟩ := checks.success
          simp only [targetChecked, Bind.bind, Except.bind]
          have called : ∀ receiver tail, ResultRenamed mapping
              (FrameAction.Renamed indices mapping scopes)
              (.ok (.call callee (.object (.address receiver) :: tail) (stack.drop argc) source))
              (.ok (.call callee ((Value.object (.address receiver) :: tail).map mapping.value)
                ((stack.drop argc).map (indices.value mapping)) target)) := fun receiver tail =>
            .ok (FrameAction.Renamed.call related)
          match operands with
          | [] => exact .error _
          | .object (.address receiver) :: tail => exact called receiver tail
          | .object .null :: _ => exact .error _
          | .scalar _ :: _ | .methodPointer _ :: _ | .methodTable _ :: _ | .reference _ :: _
          | .readOnlyReference _ :: _ | .span .. :: _ | .bufferSpan _ :: _ | .array _ :: _
          | .typeHandle _ :: _ | .runtimeType _ :: _ | .spanHome _ :: _ | .holder .. :: _ =>
            exact .error _
    case virtual targets =>
      try dsimp only
      by_cases short : stack.length < argc
      · simp only [short, ite_true]
        exact .error _
      · simp only [short, ite_false]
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
          exact .error fault
        | ok operands =>
          rw [checked] at checks
          obtain ⟨targetOperands, targetChecked, rfl⟩ := checks.success
          have operandsValid := callArguments_valid checked
          simp only [targetChecked, Bind.bind, Except.bind]
          match operands, operandsValid with
          | [], _ => exact .error _
          | .object (.address receiver) :: tail, operandsValid =>
            have below : (Value.object (.address receiver)).Below mapping.sourceLimit := by
              rw [related.sourceLimit]
              exact (operandsValid _ (List.mem_cons_self ..)).below formed
            simp only [Value.Below, ManagedReference.Below] at below
            simp only [List.map_cons, AllocationRenaming.value,
              AllocationRenaming.managedReference]
            refine (related.virtualTarget receiver below targets).bind _ _ ?_
            intro left right same
            subst same
            exact .ok (FrameAction.Renamed.call related)
          | .object .null :: _, _ => exact .error _
          | .scalar _ :: _, _ | .methodPointer _ :: _, _ | .methodTable _ :: _, _
          | .reference _ :: _, _ | .readOnlyReference _ :: _, _ | .span .. :: _, _
          | .typeHandle _ :: _, _ | .runtimeType _ :: _, _
          | .bufferSpan _ :: _, _ | .array _ :: _, _ | .spanHome _ :: _, _ | .holder .. :: _, _ =>
            exact .error _
#print axioms Memory.Renamed.stepCallvirt

/-- `String.Create` throws alike or loads the related literal in both memories.
    Otherwise both create related strings and enter the same callback with related arguments.
    The allocation map is extended by the new string. -/
private theorem Memory.Renamed.callbackCall {indices : LocalIndexMap}
    {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop} {source target : Memory}
    {sourceFrame targetFrame : Frame} (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (formed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (method : CIL.Extraction.MethodRef) (catalog : List CIL.ManagedTarget) (tail : Bool)
    (pc : Nat) (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (callbackCall method catalog tail pc sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
    ResultRenamed later (FrameAction.Renamed indices later scopes)
      (callbackCall method catalog tail pc sourceFrame stack source)
      (callbackCall method catalog tail pc targetFrame (stack.map (indices.value mapping))
        target) := by
  unfold CIL.Safety.callbackCall at observable ⊢
  cases found : CIL.Extraction.stringCreateCallback? method with
  | none => exact ⟨mapping, .refl _, .error _⟩
  | some callback =>
    simp only [found] at observable ⊢
    cases tail with
    | true => exact ⟨mapping, .refl _, .error _⟩
    | false =>
    simp only [Bool.false_eq_true, ite_false] at observable ⊢
    unfold CIL.Safety.stringCreateStep at observable ⊢
    cases stack with
    | nil => exact ⟨mapping, .refl _, .error _⟩
    | cons first rest =>
    cases first <;> try exact ⟨mapping, .refl _, .error _⟩
    rename_i pointer
    cases rest with
    | nil => exact ⟨mapping, .refl _, .error _⟩
    | cons state rest =>
    cases rest with
    | nil => exact ⟨mapping, .refl _, .error _⟩
    | cons count rest =>
    cases count <;> try exact ⟨mapping, .refl _, .error _⟩
    rename_i scalar
    cases scalar <;> try exact ⟨mapping, .refl _, .error _⟩
    rename_i length
    have stateBound := bounds state (by simp)
    have restBounds : ∀ value ∈ rest, value.Below mapping.sourceLimit := fun value member =>
      bounds value (by simp [member])
    have pointerValue :
        indices.value mapping (.methodPointer pointer) = .methodPointer pointer := rfl
    have lengthValue : indices.value mapping (.scalar (.i32 length)) = .scalar (.i32 length) := rfl
    simp only [List.map_cons, pointerValue, lengthValue]
    cases selected : indirectTarget callback catalog pointer with
    | none => exact ⟨mapping, .refl _, .error _⟩
    | some callee =>
    simp only [selected, Bind.bind, Except.bind, Pure.pure, Except.pure] at observable ⊢
    by_cases negative : length.toInt < 0
    · simp only [negative, ite_true]
      exact ⟨mapping, .refl _, .error _⟩
    simp only [negative, ite_false] at observable ⊢
    by_cases empty : length = 0
    · simp only [empty, ite_true] at observable ⊢
      refine ⟨mapping, .refl _, ?_⟩
      apply (related.stringLiteralInstructionResult (indices := indices) formed "" rest
        observable.bind_left).bind
      rintro ⟨memory, values⟩ ⟨otherMemory, otherValues⟩ ⟨memories, same⟩
      simp only at memories same
      subst same
      exact .ok (.next memories frames)
    simp only [empty, ite_false] at observable ⊢
    by_cases large : length.toNat > maxStringLength
    · simp only [large, ite_true]
      exact ⟨mapping, .refl _, .error _⟩
    simp only [large, ite_false] at observable ⊢
    cases allocated : CIL.Safety.allocateString source (List.replicate length.toNat 0) with
    | error fault =>
      rw [allocated] at observable
      cases fault <;> simp only [SuccessOrThrow] at observable
      rename_i exception
      exact False.elim (allocateString_not_thrown _ _ exception allocated)
    | ok created =>
      obtain ⟨string, sourceAfter⟩ := created
      obtain ⟨targetAfter, targetAllocated, memories⟩ := related.allocateString formed
        targetFormed staticBounds _ string sourceAfter allocated
      have extension := mapping.allocate_extends
      refine ⟨mapping.allocate, extension, ?_⟩
      simp only [targetAllocated]
      rw [← indices.value_extends extension state stateBound,
        ← indices.values_extends extension rest restBounds]
      apply (Frame.Renamed.callArgument memories (frames.extend extension (fun _ _ proof => proof))
        state (Value.Below.mono extension.source state stateBound)).bind
      intro argument otherArgument same
      subst same
      exact .ok (.call memories)

#print axioms Memory.Renamed.callbackCall

/-- A direct call transports as a call or, under `tail.`, as a tail call.
    Both bodies link its pc to the same callee.
    Both runs enter it with related arguments or fault alike.
    Without a link both run the model that one environment gives its method.
    That model continues at the next pc.
    Under a catalog link both run `String.Create` as `Memory.Renamed.callbackCall` relates. -/
private theorem Memory.Renamed.stepCall {indices : LocalIndexMap}
    {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop} {source target : Memory}
    {sourceFrame targetFrame : Frame} (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (formed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit) (sourceBody targetBody : CIL.Method)
    (method : CIL.Extraction.MethodRef) (prefixes : CIL.CallPrefixes) (pc : Nat)
    (metadata : StepMetadata sourceBody targetBody)
    (arguments stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody (.call method prefixes) pc arguments sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
    ResultRenamed later (FrameAction.Renamed indices later scopes)
      (step sourceBody (.call method prefixes) pc arguments sourceFrame stack source)
      (step targetBody (.call method prefixes) pc (arguments.map mapping.value)
        targetFrame (stack.map (indices.value mapping)) target) := by
  have unobserved : unspecifiedOperands 0 stack = false := rfl
  unfold step at observable ⊢
  simp only [observerCount, unobserved, Bool.false_eq_true, ite_false,
    observedCall, indices.unspecifiedOperands mapping, List.length_map, metadata.linkAt pc,
    metadata.environment, ← List.map_take, ← List.map_drop, ← List.map_reverse] at observable ⊢
  generalize sourceBody.linkAt pc = link at observable ⊢
  rcases link with _ | link
  · dsimp only at observable ⊢
    by_cases tail : prefixes.tail = true
    · simp only [tail, ite_true]
      exact ⟨mapping, .refl _, .error _⟩
    simp only [tail, Bool.false_eq_true, ite_false] at observable ⊢
    cases found : CIL.Extraction.runtimeModel sourceBody.environment .call method with
    | none => exact ⟨mapping, .refl _, .error _⟩
    | some model =>
      rw [found] at observable
      exact runtimeModel_stepRenamed found related frames formed targetFormed staticBounds
        sourceBody targetBody metadata
        pc stack bounds observable
  · by_cases guard : unspecifiedOperands method.argumentCount stack = true
    · simp only [guard, ite_true]
      exact ⟨mapping, .refl _, .error _⟩
    simp only [guard, Bool.false_eq_true, ite_false] at observable ⊢
    cases link <;> try exact ⟨mapping, .refl _, .error _⟩
    case indirect catalog =>
      exact related.callbackCall frames formed targetFormed staticBounds method catalog
        prefixes.tail pc stack bounds observable
    rename_i callee
    refine ⟨mapping, .refl _, ?_⟩
    try dsimp only
    by_cases tail : prefixes.tail = true
    · simp only [tail, ite_true]
      split
      · exact .error _
      · apply (frames.callArguments related _ (by
          intro value member
          exact bounds value (List.mem_reverse.mp member))).bind
        intro first second same
        subst second
        exact .ok (.tailCall related)
    · simp only [tail, Bool.false_eq_true, ite_false]
      by_cases short : stack.length < method.argumentCount
      · simp only [short, ite_true]
        exact .error _
      · simp only [short, ite_false]
        apply (frames.callArguments related _ (by
          intro value member
          exact bounds value (List.mem_of_mem_take (List.mem_reverse.mp member)))).bind
        intro first second same
        subst second
        exact .ok (.call related)
#print axioms Memory.Renamed.stepCall

/-- Bodies that read an argument from the incoming list, narrowed alike, load related values. -/
theorem Memory.Renamed.loadArgument {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target) {sourceBody targetBody : CIL.Method}
    {index : Nat} {narrow : Option NarrowKind}
    (sourceAccess : sourceBody.argumentAccess index = .value narrow)
    (targetAccess : targetBody.argumentAccess index = .value narrow) (arguments : List Value)
    (argumentBounds : ∀ value ∈ arguments, value.Below mapping.sourceLimit) :
    ResultRenamed mapping (fun left right => right = mapping.value left)
      (loadArgument sourceBody index arguments sourceFrame source)
      (loadArgument targetBody index (arguments.map mapping.value) targetFrame target) := by
  unfold CIL.Safety.loadArgument
  rw [sourceAccess, targetAccess, List.getElem?_map]
  cases found : arguments[index]? with
  | none => cases narrow <;> exact .error .invalidState
  | some value =>
    have bound := argumentBounds value (List.mem_of_getElem? found)
    cases narrow with
    | none => exact related.checkedValue value bound
    | some kind =>
      dsimp only [Option.map]
      rw [mapping.hasUnspecified]
      by_cases unspecified : value.hasUnspecified = true
      · simp only [unspecified, ↓reduceIte]
        exact .error _
      · simp only [unspecified, Bool.false_eq_true, ↓reduceIte]
        cases value <;> try exact .error .invalidState
        rename_i scalar
        cases scalar <;> try exact .error .invalidState
        exact related.checkedValue _ trivial
#print axioms Memory.Renamed.loadArgument

/-- The source body reads every argument as it arrives, so `starg` has no home to write. -/
theorem StepMetadata.storeArgument_source {sourceBody targetBody : CIL.Method}
    (metadata : StepMetadata sourceBody targetBody) (index : Nat) (value : Value) (frame : Frame)
    (memory : Memory) :
    storeArgument sourceBody index value frame memory =
      .error (.unsupported "Store to an argument without a home") := by
  obtain ⟨_, sourceAccess, -⟩ := metadata.arguments index
  simp only [storeArgument, sourceAccess]
#print axioms StepMetadata.storeArgument_source

/-- The source body reads every argument as it arrives, so `ldarga` has no home to address. -/
theorem StepMetadata.addressArgument_source {sourceBody targetBody : CIL.Method}
    (metadata : StepMetadata sourceBody targetBody) (index : Nat) (frame : Frame)
    (memory : Memory) :
    addressArgument sourceBody index frame memory =
      .error (.unsupported "Address of an argument without a home") := by
  obtain ⟨_, sourceAccess, -⟩ := metadata.arguments index
  simp only [addressArgument, sourceAccess]
#print axioms StepMetadata.addressArgument_source

/-- The target body reads every argument as it arrives, so `starg` has no home to write. -/
theorem StepMetadata.storeArgument_target {sourceBody targetBody : CIL.Method}
    (metadata : StepMetadata sourceBody targetBody) (index : Nat) (value : Value) (frame : Frame)
    (memory : Memory) :
    storeArgument targetBody index value frame memory =
      .error (.unsupported "Store to an argument without a home") := by
  obtain ⟨_, -, targetAccess⟩ := metadata.arguments index
  simp only [storeArgument, targetAccess]
#print axioms StepMetadata.storeArgument_target

/-- The target body reads every argument as it arrives, so `ldarga` has no home to address. -/
theorem StepMetadata.addressArgument_target {sourceBody targetBody : CIL.Method}
    (metadata : StepMetadata sourceBody targetBody) (index : Nat) (frame : Frame)
    (memory : Memory) :
    addressArgument targetBody index frame memory =
      .error (.unsupported "Address of an argument without a home") := by
  obtain ⟨_, -, targetAccess⟩ := metadata.arguments index
  simp only [addressArgument, targetAccess]
#print axioms StepMetadata.addressArgument_target

/-- A return checks its arity alike and returns the renamed values. -/
private theorem Memory.Renamed.returnFrom {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (narrow : Option NarrowKind)
    (returnsValue : Bool) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (returnFrom narrow returnsValue stack source)
      (returnFrom narrow returnsValue (stack.map (indices.value mapping)) target) := by
  cases narrow with
  | none =>
    simp only [CIL.Safety.returnFrom, List.length_map]
    by_cases sized : stack.length = if returnsValue then 1 else 0
    · rw [ite_eq_left sized, ite_eq_left sized]
      refine (related.checkedStack stack bounds).bind _ _ ?_
      rintro _ _ rfl
      exact .ok (.returned related)
    · rw [ite_eq_right sized, ite_eq_right sized]
      exact .error .invalidState
  | some kind =>
    rcases stack with _ | ⟨value, _ | ⟨second, rest⟩⟩
    · exact .error .invalidState
    · cases value with
      | scalar number =>
        cases number with
        | i32 bits =>
          cases returnsValue with
          | true => exact .ok (.returned related)
          | false => exact .error .invalidState
        | _ => exact .error .invalidState
      | _ => exact .error .invalidState
    · cases value with
      | scalar number => cases number <;> exact .error .invalidState
      | _ => exact .error .invalidState
#print axioms Memory.Renamed.returnFrom

/-- Argument loads, calls and returns preserve their checked values and control flow; argument
    stores and addresses cannot succeed or throw without a home. -/
theorem Memory.Renamed.stepBoundary {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (formed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit) (sourceBody targetBody : CIL.Method)
    (metadata : StepMetadata sourceBody targetBody) (operation : CIL.Instruction)
    (family : fixedStepFamily operation = .boundary) (pc : Nat) (arguments stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (argumentBounds : ∀ value ∈ arguments, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody operation pc arguments sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
    ResultRenamed later (FrameAction.Renamed indices later scopes)
      (step sourceBody operation pc arguments sourceFrame stack source)
      (step targetBody operation pc (arguments.map mapping.value)
        targetFrame (stack.map (indices.value mapping)) target) := by
  by_cases direct : ∃ method prefixes, operation = .call method prefixes
  · rcases direct with ⟨method, prefixes, rfl⟩
    exact related.stepCall frames formed targetFormed staticBounds sourceBody targetBody
      method prefixes pc metadata arguments stack bounds observable
  by_cases receiverChecked : ∃ method, operation = .callvirt method
  · rcases receiverChecked with ⟨method, rfl⟩
    exact related.stepCallvirt frames formed targetFormed staticBounds
      sourceBody targetBody method pc metadata
      arguments stack bounds observable
  refine ⟨mapping, .refl _, ?_⟩
  by_cases raising : ∃ folded, operation = .throw folded
  · obtain ⟨folded, rfl⟩ := raising
    cases folded with
    | some exception => exact .error (.thrown exception)
    | none =>
      change ResultRenamed mapping _ (.error (CIL.Safety.throwFault source stack))
        (.error (CIL.Safety.throwFault target (stack.map (indices.value mapping))))
      rw [related.throwFault stack bounds]
      exact .error _
  by_cases isAddress : ∃ identity signature, operation = .ldftn identity signature
  · rcases isAddress with ⟨identity, signature, rfl⟩
    exact .ok (.next related frames)
  by_cases indirect : ∃ signature tail, operation = .calli signature tail
  · rcases indirect with ⟨signature, tail, rfl⟩
    unfold CIL.Safety.step at observable ⊢
    rw [indices.unspecifiedOperands mapping]
    by_cases guarded : unspecifiedOperands (observerCount (.calli signature tail)) stack = true
    · simp only [guarded, ite_true]
      exact .error (.unsupported "Instruction observes unspecified vector bits")
    · simp only [guarded, Bool.false_eq_true, ite_false] at observable ⊢
      rw [metadata.linkAt pc]
      exact related.calliStep frames signature tail _ stack bounds observable
  by_cases casting : ∃ type, operation = .castclass type
  · rcases casting with ⟨type, rfl⟩
    exact related.stepTypeTest frames sourceBody targetBody _ type true (.inl ⟨rfl, rfl⟩) pc
      arguments stack bounds
  by_cases testing : ∃ type, operation = .isinst type
  · rcases testing with ⟨type, rfl⟩
    exact related.stepTypeTest frames sourceBody targetBody _ type false (.inr ⟨rfl, rfl⟩) pc
      arguments stack bounds
  cases operation <;> try cases family
  case ldarg.refl position =>
    rw [step_ldarg_eq] at observable ⊢
    rw [step_ldarg_eq]
    obtain ⟨_, sourceAccess, targetAccess⟩ := metadata.arguments position
    refine (related.loadArgument sourceAccess targetAccess arguments
      argumentBounds).bindWithSuccess _ _ ?_
    rintro first _ loaded rfl
    rw [indices.push_of_not_home mapping stack (loadArgument_not_spanHome loaded)]
    exact .ok (.next related frames)
  -- Both bodies read every argument without a home, so a store or an address faults alike.
  case starg.refl position =>
    cases stack with
    | nil => exact False.elim observable
    | cons value rest =>
      rw [List.map_cons, step_starg_eq, step_starg_eq, metadata.storeArgument_source,
        metadata.storeArgument_target]
      exact .error _
  case ldarga.refl position =>
    rw [step_ldarga_eq, step_ldarga_eq, metadata.addressArgument_source,
      metadata.addressArgument_target]
    exact .error _
  case ret.refl =>
    rw [step_ret_eq, step_ret_eq, indices.unspecifiedOperands mapping, metadata.returnNarrow,
      metadata.returnsValue]
    split
    · exact .error _
    exact related.returnFrom sourceBody.returnNarrow sourceBody.returnsValue stack bounds
  case call.refl method prefixes => exact (direct ⟨_, _, rfl⟩).elim
  case callvirt.refl method => exact (receiverChecked ⟨_, rfl⟩).elim
  case throw.refl folded => exact (raising ⟨_, rfl⟩).elim
  case ldftn.refl identity signature => exact (isAddress ⟨_, _, rfl⟩).elim
  case calli.refl signature tail => exact (indirect ⟨_, _, rfl⟩).elim
  case castclass.refl type => exact (casting ⟨_, rfl⟩).elim
  case isinst.refl type => exact (testing ⟨_, rfl⟩).elim
#print axioms Memory.Renamed.stepBoundary

end CIL.Safety
