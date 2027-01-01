import CIL.Safety.OperandSteps
import CIL.Safety.StepTransport
import CIL.Safety.PureStepRenaming
import CIL.Safety.InstructionRenaming
import CIL.Safety.NativeMethodTableRenaming

/-!
# Fixed-allocation checked steps

Reference observations and numeric computations preserve the current allocation correspondence.
Fresh allocation instructions are handled separately by the extending step simulation.
-/

namespace CIL.Safety

-- Stack lists are renamed by the local map of the frame that holds them.
variable {indices : LocalIndexMap}

/-- The ordinary dispatcher tail preserves corresponding frames and checked result stacks. -/
theorem Memory.Renamed.stepFallback {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (formed : source.WellFormed) (operation : CIL.Instruction) (pc : Nat)
    (profile : CIL.FeatureProfile)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (do
      match pureArity operation with
      | some argc =>
        if stack.length < argc then .error .invalidState else
          let values ← CIL.Safety.scalars (stack.take argc)
          let some (.next destination result _) :=
            CIL.step operation false none pc values (fun _ => none) profile |
              .error .invalidState
          let result ← (result.map Value.scalar).mapM (CIL.Safety.checkedValue source)
          return FrameAction.next destination (result ++ stack.drop argc) sourceFrame source
      | none =>
        let (memory, values) ← CIL.Safety.instruction operation stack source
        return FrameAction.next (pc + 1) values sourceFrame memory)) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (do
        match pureArity operation with
        | some argc =>
          if stack.length < argc then .error .invalidState else
            let values ← CIL.Safety.scalars (stack.take argc)
            let some (.next destination result _) :=
              CIL.step operation false none pc values (fun _ => none) profile |
                .error .invalidState
            let result ← (result.map Value.scalar).mapM (CIL.Safety.checkedValue source)
            return FrameAction.next destination (result ++ stack.drop argc) sourceFrame source
        | none =>
          let (memory, values) ← CIL.Safety.instruction operation stack source
          return FrameAction.next (pc + 1) values sourceFrame memory)
      (do
        match pureArity operation with
        | some argc =>
          if (stack.map (indices.value mapping)).length < argc then .error .invalidState else
            let values ← CIL.Safety.scalars ((stack.map (indices.value mapping)).take argc)
            let some (.next destination result _) :=
              CIL.step operation false none pc values (fun _ => none) profile |
                .error .invalidState
            let result ← (result.map Value.scalar).mapM (CIL.Safety.checkedValue target)
            return FrameAction.next destination
              (result ++ (stack.map (indices.value mapping)).drop argc)
              targetFrame target
        | none =>
          let (memory, values) ←
            CIL.Safety.instruction operation (stack.map (indices.value mapping)) target
          return FrameAction.next (pc + 1) values targetFrame memory) := by
  cases arity : pureArity operation with
  | none =>
    simp only [arity] at observable ⊢
    apply (related.instructionResult operation formed stack bounds observable.bind_left).bind
    intro first second same
    rcases first with ⟨memory, values⟩
    rcases second with ⟨otherMemory, otherValues⟩
    rcases same with ⟨memories, rfl⟩
    exact .ok (.next memories frames)
  | some argc =>
    simp only [arity, List.length_map, ← List.map_take, ← List.map_drop]
    split
    · exact .error .invalidState
    · apply (indices.scalarOperands mapping (stack.take argc)).bind
      intro values otherValues same
      subst otherValues
      split
      · rename_i destination result ignored _
        apply (related.scalarChecks result).bindWithSuccess
        intro checked otherChecked checkedStep same
        subst otherChecked
        rw [← indices.values_of_not_home mapping (checkedValues_not_spanHome checkedStep)]
        simpa only [List.map_append, pure, Except.pure] using
          ResultRenamed.ok (FrameAction.Renamed.next (pc := destination)
            (stack := checked ++ stack.drop argc) related frames)
      · exact .error .invalidState
#print axioms Memory.Renamed.stepFallback

/-- An observable native table addition selects the same cursor in the renamed memory: renaming
    keeps the table's stable binding identity and resolves it to the renamed allocation. -/
theorem Memory.Renamed.nativeTableAddition {indices : LocalIndexMap}
    {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop} {source target : Memory}
    {sourceFrame targetFrame : Frame} (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (formed : source.WellFormed) (pc : Nat) (offset : CIL.Value) (table : CIL.MethodTable)
    (rest : List Value)
    (observable : SuccessOrThrow (do
      let offset ← match offset with
        | .i32 bits => .ok (bits.signExtend 64)
        | .i64 bits => .ok bits
        | _ => .error .invalidState
      let selected ← checkedAt .null nativeMethodWidth (addNativeTable table source offset)
      return FrameAction.next (pc + 1) (.methodTable selected :: rest) sourceFrame source)) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (do
        let offset ← match offset with
          | .i32 bits => .ok (bits.signExtend 64)
          | .i64 bits => .ok bits
          | _ => .error .invalidState
        let selected ← checkedAt .null nativeMethodWidth (addNativeTable table source offset)
        return FrameAction.next (pc + 1) (.methodTable selected :: rest) sourceFrame source)
      (do
        let offset ← match offset with
          | .i32 bits => .ok (bits.signExtend 64)
          | .i64 bits => .ok bits
          | _ => .error .invalidState
        let selected ← checkedAt .null nativeMethodWidth (addNativeTable table target offset)
        return FrameAction.next (pc + 1)
          (.methodTable selected :: rest.map (indices.value mapping)) targetFrame target) := by
  cases offset
  all_goals simp only [Bind.bind, Except.bind] at observable ⊢
  all_goals try exact .error _
  all_goals
    apply checkedNative_bind _ _ _ _
      (fun value proof => related.addNativeTable_success formed _ value _ proof) observable
    intro value found observable
    exact .ok (.next related frames)
#print axioms Memory.Renamed.nativeTableAddition

/-- Nonallocating families separate reference observations, numeric and boundary steps. -/
inductive FixedStepFamily where
  | reference | numeric | boundary | other | excluded

/-- Allocating and relocated-local operations have separate concrete step proofs. -/
def fixedStepFamily : CIL.Instruction → FixedStepFamily
  | .ldloc .. | .ldloca _ | .stloc .. | .localloc | .newarr _
  | .ldobj _ | .stobj _ | .cpobj _ | .initobj _ | .sizeof _
  | .ldelem_any _ | .stelem_any _ | .ldelema ..
  | .newobj _ | .ldfld _ | .ldflda _ | .stfld _ => .excluded
  | .cpblk _ | .initblk _ | .ldstr _ | .ldsfld _ | .ldsflda _ | .stsfld _ | .ldtoken _ => .excluded
  | .newString => .excluded
  | .leave _ | .endfinally => .excluded
  | .add | .sub => .reference
  | .clt_un | .cgt_un | .ceq => .reference
  | .blt_un _ | .bge_un _ | .bgt_un _ | .ble_un _ => .reference
  | .brfalse _ | .brtrue _ | .beq _ | .bne_un _ => .reference
  | .conv_ovf _ | .conv_ovf_un _ | .div | .div_un | .rem
  | .rem_un | .add_ovf | .add_ovf_un | .sub_ovf | .sub_ovf_un | .mul_ovf | .mul_ovf_un => .numeric
  | .ldftn .. | .calli .. | .ldarg _ | .starg _ | .ldarga _ | .call .. | .callvirt ..
  | .castclass _ | .isinst _ | .throw _ | .ret => .boundary
  | _ => .other

/-- The finite reference-operation family exposes only the cases that can observe references. -/
inductive ReferenceStepOperation : CIL.Instruction → Prop where
  | add : ReferenceStepOperation .add
  | sub : ReferenceStepOperation .sub
  | clt_un : ReferenceStepOperation .clt_un
  | cgt_un : ReferenceStepOperation .cgt_un
  | ceq : ReferenceStepOperation .ceq
  | blt_un (destination : Nat) : ReferenceStepOperation (.blt_un destination)
  | bge_un (destination : Nat) : ReferenceStepOperation (.bge_un destination)
  | bgt_un (destination : Nat) : ReferenceStepOperation (.bgt_un destination)
  | ble_un (destination : Nat) : ReferenceStepOperation (.ble_un destination)
  | brfalse (destination : Nat) : ReferenceStepOperation (.brfalse destination)
  | brtrue (destination : Nat) : ReferenceStepOperation (.brtrue destination)
  | beq (destination : Nat) : ReferenceStepOperation (.beq destination)
  | bne_un (destination : Nat) : ReferenceStepOperation (.bne_un destination)

/-- Reference-family classification supplies its finite case analysis independently of step goals. -/
theorem referenceStepOperation (operation : CIL.Instruction)
    (family : fixedStepFamily operation = .reference) : ReferenceStepOperation operation := by
  cases operation <;> try cases family
  all_goals constructor
#print axioms referenceStepOperation

/-- An observable step passes a shared guard that would reject either computation. -/
theorem ResultRenamed.ofUnsupportedGuard {mapping : AllocationRenaming} {relation : α → β → Prop}
    {guard : Bool} {reason : String} {source : ExecutionResult α} {target : ExecutionResult β}
    (observable : SuccessOrThrow (if guard then .error (.unsupported reason) else source))
    (next : SuccessOrThrow source → ResultRenamed mapping relation source target) :
    ResultRenamed mapping relation (if guard then .error (.unsupported reason) else source)
      (if guard then .error (.unsupported reason) else target) := by
  cases guard with
  | false => exact next observable
  | true => exact False.elim observable
#print axioms ResultRenamed.ofUnsupportedGuard

section DispatchTests

variable {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop} {source target : Memory}
  {sourceFrame targetFrame : Frame} {stack : List Value}
  {tail tailTarget : ExecutionResult FrameAction}
  {resume resumeTarget : Bool → List Value → ExecutionResult FrameAction}
  {relation : FrameAction → FrameAction → Prop}

/-- Steps behind the same unspecified-bits guard are related when their computations are. -/
theorem ResultRenamed.specified (operation : CIL.Instruction)
    (observable : SuccessOrThrow (Dispatch.specified operation stack tail))
    (next : SuccessOrThrow tail → ResultRenamed mapping relation tail tailTarget) :
    ResultRenamed mapping relation (Dispatch.specified operation stack tail)
      (Dispatch.specified operation (stack.map (indices.value mapping)) tailTarget) := by
  unfold Dispatch.specified at observable ⊢
  rw [indices.unspecifiedOperands mapping]
  exact ofUnsupportedGuard observable next

/-- The shared tail preserves corresponding frames and checked result stacks. -/
theorem Memory.Renamed.sharedTail (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (formed : source.WellFormed) (operation : CIL.Instruction) (pc : Nat)
    (profile : CIL.FeatureProfile) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (Dispatch.sharedTail profile operation pc sourceFrame stack source)) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (Dispatch.sharedTail profile operation pc sourceFrame stack source)
      (Dispatch.sharedTail profile operation pc targetFrame
        (stack.map (indices.value mapping)) target) :=
  related.stepFallback frames formed operation pc profile stack bounds observable

/-- A branch takes the same target on both sides. -/
theorem Memory.Renamed.branchTo (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame) (first second : Nat)
    (holds : Bool) (rest : List Value) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (Dispatch.branchTo sourceFrame source first second holds rest)
      (Dispatch.branchTo targetFrame target first second holds
        (rest.map (indices.value mapping))) :=
  .ok (.next related frames)
#print axioms Memory.Renamed.branchTo

/-- A test pushes the same number on both sides. -/
theorem Memory.Renamed.pushTest (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame) (next : Nat)
    (holds : Bool) (rest : List Value) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (Dispatch.pushTest sourceFrame source next holds rest)
      (Dispatch.pushTest targetFrame target next holds (rest.map (indices.value mapping))) :=
  .ok (.next related frames)
#print axioms Memory.Renamed.pushTest

/-- Both sides answer a comparison of corresponding references or objects alike. -/
abbrev ComparedAlike (mapping : AllocationRenaming)
    (compare compareTarget : ManagedReference → ManagedReference → ExecutionResult Bool) : Prop :=
  ∀ left right, left.Below mapping.sourceLimit → right.Below mapping.sourceLimit →
    ResultRenamed mapping Eq (compare left right)
      (compareTarget (mapping.managedReference left) (mapping.managedReference right))

/-- Both sides answer a test of corresponding references or objects alike. -/
abbrev TestedAlike (mapping : AllocationRenaming)
    (test testTarget : ManagedReference → ExecutionResult Bool) : Prop :=
  ∀ value, value.Below mapping.sourceLimit →
    ResultRenamed mapping Eq (test value) (testTarget (mapping.managedReference value))

/-- A value array keeps its nullness and extent check when allocation identities change. -/
abbrev ArrayTestsAlike (mapping : AllocationRenaming)
    (test testTarget : ArrayView → ManagedReference → ExecutionResult Bool) : Prop :=
  ∀ view other, view.reference.Below mapping.sourceLimit →
    ResultRenamed mapping Eq (test view other)
      (testTarget (mapping.arrayView view) (mapping.managedReference other))

/-- Renaming preserves array null tests and the rejection of comparisons with non-null objects. -/
theorem Memory.Renamed.arrayNullTest (related : Memory.Renamed mapping scopes source target)
    (present : Bool) : ArrayTestsAlike mapping (arrayNullTest source present)
      (arrayNullTest target present) := by
  intro view other bound
  cases other with
  | address _ => exact .error .invalidState
  | null =>
    apply (related.checkedArray view bound view.reference 0).bind
    intro left right same
    obtain ⟨reference, _, _⟩ := view
    cases reference <;> exact .ok rfl
#print axioms Memory.Renamed.arrayNullTest

-- Each lemma below relates one operand test over a stack and over the stack it is renamed to.
-- Operands the test does not name leave the related tails.

set_option hygiene false in
/-- Relates an operand test at every kind of its first two operands: `arm` proves the operands
    the test names, with `firstBound` and `secondBound` for their references. -/
local macro "operand_test" "(" arm:tacticSeq ")" : tactic => `(tactic| (
  rcases stack with _ | ⟨first, _ | ⟨second, rest⟩⟩
  · exact tails observable
  · have firstBound := bounds first List.mem_cons_self
    cases first <;> first | exact tails observable | ($arm)
  · have firstBound := bounds first List.mem_cons_self
    have secondBound := bounds second (List.mem_cons_of_mem _ List.mem_cons_self)
    cases first <;> first
      | exact tails observable
      | (cases second <;> first | exact tails observable | ($arm))
      | ($arm)))

/-- Comparisons of type identities and of objects agree on both sides. -/
theorem ResultRenamed.comparedValues
    {types : Extraction.TypeExpr → Extraction.TypeExpr → ExecutionResult Bool}
    {objects objectsTarget : ManagedReference → ManagedReference → ExecutionResult Bool}
    {arrays arraysTarget : ArrayView → ManagedReference → ExecutionResult Bool}
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (typesAlike : ∀ left right, ResultRenamed mapping Eq (types left right) (types left right))
    (objectsAlike : ComparedAlike mapping objects objectsTarget)
    (arraysAlike : ArrayTestsAlike mapping arrays arraysTarget)
    (resumes : ∀ holds rest, ResultRenamed mapping relation (resume holds rest)
      (resumeTarget holds (rest.map (indices.value mapping))))
    (tails : SuccessOrThrow tail → ResultRenamed mapping relation tail tailTarget)
    (observable :
      SuccessOrThrow (Dispatch.comparedValues types objects arrays resume tail stack)) :
    ResultRenamed mapping relation (Dispatch.comparedValues types objects arrays resume tail stack)
      (Dispatch.comparedValues types objectsTarget arraysTarget resumeTarget tailTarget
        (stack.map (indices.value mapping))) := by
  operand_test (first
    | exact (typesAlike _ _).bind _ _ fun _ _ same => same ▸ resumes _ _
    | exact (arraysAlike _ _ secondBound).bind _ _ fun _ _ same => same ▸ resumes _ _
    | exact (arraysAlike _ _ firstBound).bind _ _ fun _ _ same => same ▸ resumes _ _
    | exact (objectsAlike _ _ secondBound firstBound).bind _ _ fun _ _ same => same ▸ resumes _ _)

/-- Comparisons of objects agree on both sides. -/
theorem ResultRenamed.comparedObjects
    {objects objectsTarget : ManagedReference → ManagedReference → ExecutionResult Bool}
    {arrays arraysTarget : ArrayView → ManagedReference → ExecutionResult Bool}
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (objectsAlike : ComparedAlike mapping objects objectsTarget)
    (arraysAlike : ArrayTestsAlike mapping arrays arraysTarget)
    (resumes : ∀ holds rest, ResultRenamed mapping relation (resume holds rest)
      (resumeTarget holds (rest.map (indices.value mapping))))
    (tails : SuccessOrThrow tail → ResultRenamed mapping relation tail tailTarget)
    (observable : SuccessOrThrow (Dispatch.comparedObjects objects arrays resume tail stack)) :
    ResultRenamed mapping relation (Dispatch.comparedObjects objects arrays resume tail stack)
      (Dispatch.comparedObjects objectsTarget arraysTarget resumeTarget tailTarget
        (stack.map (indices.value mapping))) := by
  operand_test (first
    | exact (arraysAlike _ _ secondBound).bind _ _ fun _ _ same => same ▸ resumes _ _
    | exact (objectsAlike _ _ secondBound firstBound).bind _ _ fun _ _ same => same ▸ resumes _ _)
#print axioms ResultRenamed.comparedObjects

/-- Comparisons of references agree on both sides. -/
theorem ResultRenamed.comparedReferences
    {references referencesTarget : ManagedReference → ManagedReference → ExecutionResult Bool}
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (referencesAlike : ComparedAlike mapping references referencesTarget)
    (resumes : ∀ holds rest, ResultRenamed mapping relation (resume holds rest)
      (resumeTarget holds (rest.map (indices.value mapping))))
    (tails : SuccessOrThrow tail → ResultRenamed mapping relation tail tailTarget)
    (observable : SuccessOrThrow (Dispatch.comparedReferences references resume tail stack)) :
    ResultRenamed mapping relation (Dispatch.comparedReferences references resume tail stack)
      (Dispatch.comparedReferences referencesTarget resumeTarget tailTarget
        (stack.map (indices.value mapping))) := by
  operand_test (exact (referencesAlike _ _ secondBound firstBound).bind _ _ fun _ _ same =>
      same ▸ resumes _ _)
#print axioms ResultRenamed.comparedReferences

/-- Tests of an object agree on both sides. -/
theorem ResultRenamed.testedObject
    {objects objectsTarget : ManagedReference → ExecutionResult Bool}
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (objectsAlike : TestedAlike mapping objects objectsTarget)
    (resumes : ∀ holds rest, ResultRenamed mapping relation (resume holds rest)
      (resumeTarget holds (rest.map (indices.value mapping))))
    (tails : SuccessOrThrow tail → ResultRenamed mapping relation tail tailTarget)
    (observable : SuccessOrThrow (Dispatch.testedObject objects resume tail stack)) :
    ResultRenamed mapping relation (Dispatch.testedObject objects resume tail stack)
      (Dispatch.testedObject objectsTarget resumeTarget tailTarget
        (stack.map (indices.value mapping))) := by
  operand_test (exact (objectsAlike _ firstBound).bind _ _ fun _ _ same => same ▸ resumes _ _)
#print axioms ResultRenamed.testedObject

/-- Tests of a reference agree on both sides. -/
theorem ResultRenamed.testedReference
    {references referencesTarget : ManagedReference → ExecutionResult Bool}
    {arrays arraysTarget : ArrayView → ManagedReference → ExecutionResult Bool}
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (referencesAlike : TestedAlike mapping references referencesTarget)
    (arraysAlike : ArrayTestsAlike mapping arrays arraysTarget)
    (resumes : ∀ holds rest, ResultRenamed mapping relation (resume holds rest)
      (resumeTarget holds (rest.map (indices.value mapping))))
    (tails : SuccessOrThrow tail → ResultRenamed mapping relation tail tailTarget)
    (observable : SuccessOrThrow (Dispatch.testedReference references arrays resume tail stack)) :
    ResultRenamed mapping relation (Dispatch.testedReference references arrays resume tail stack)
      (Dispatch.testedReference referencesTarget arraysTarget resumeTarget tailTarget
        (stack.map (indices.value mapping))) := by
  operand_test (first
    | exact (arraysAlike _ .null firstBound).bind _ _ fun _ _ same => same ▸ resumes _ _
    | exact (referencesAlike _ firstBound).bind _ _ fun _ _ same => same ▸ resumes _ _)
#print axioms ResultRenamed.testedReference

/-- A computation over two references is related where the operands are references. -/
theorem ResultRenamed.referencePair
    {pair pairTarget : ExecutionResult FrameAction}
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (pairs : SuccessOrThrow pair → ResultRenamed mapping relation pair pairTarget)
    (tails : SuccessOrThrow tail → ResultRenamed mapping relation tail tailTarget)
    (observable : SuccessOrThrow (Dispatch.referencePair pair tail stack)) :
    ResultRenamed mapping relation (Dispatch.referencePair pair tail stack)
      (Dispatch.referencePair pairTarget tailTarget (stack.map (indices.value mapping))) := by
  operand_test (exact pairs observable)
#print axioms ResultRenamed.referencePair

/-- A computation over a reference and a number is related where the operands are. -/
theorem ResultRenamed.referenceOffset
    {offset offsetTarget : ExecutionResult FrameAction}
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (offsets : SuccessOrThrow offset → ResultRenamed mapping relation offset offsetTarget)
    (tails : SuccessOrThrow tail → ResultRenamed mapping relation tail tailTarget)
    (observable : SuccessOrThrow (Dispatch.referenceOffset offset tail stack)) :
    ResultRenamed mapping relation (Dispatch.referenceOffset offset tail stack)
      (Dispatch.referenceOffset offsetTarget tailTarget (stack.map (indices.value mapping))) := by
  operand_test (exact offsets observable)
#print axioms ResultRenamed.referenceOffset

/-- Offsets of a reference and differences of two agree on both sides. -/
theorem ResultRenamed.referenceSubtraction
    {offset offsetTarget : ExecutionResult FrameAction}
    {difference differenceTarget :
      ManagedReference → ManagedReference → List Value → ExecutionResult FrameAction}
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (offsets : SuccessOrThrow offset → ResultRenamed mapping relation offset offsetTarget)
    (differences : ∀ left right rest, left.Below mapping.sourceLimit →
      right.Below mapping.sourceLimit → ResultRenamed mapping relation (difference left right rest)
        (differenceTarget (mapping.managedReference left) (mapping.managedReference right)
          (rest.map (indices.value mapping))))
    (tails : SuccessOrThrow tail → ResultRenamed mapping relation tail tailTarget)
    (observable : SuccessOrThrow (Dispatch.referenceSubtraction offset difference tail stack)) :
    ResultRenamed mapping relation (Dispatch.referenceSubtraction offset difference tail stack)
      (Dispatch.referenceSubtraction offsetTarget differenceTarget tailTarget
        (stack.map (indices.value mapping))) := by
  operand_test (first
    | exact offsets observable
    | exact differences _ _ _ secondBound firstBound)

/-- Offsets of a native table agree on both sides. -/
theorem ResultRenamed.tableOffset
    {advance advanceTarget :
      CIL.Value → CIL.MethodTable → List Value → ExecutionResult FrameAction}
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (advances : ∀ offset table rest, SuccessOrThrow (advance offset table rest) →
      ResultRenamed mapping relation (advance offset table rest)
        (advanceTarget offset table (rest.map (indices.value mapping))))
    (tails : SuccessOrThrow tail → ResultRenamed mapping relation tail tailTarget)
    (observable : SuccessOrThrow (Dispatch.tableOffset advance tail stack)) :
    ResultRenamed mapping relation (Dispatch.tableOffset advance tail stack)
      (Dispatch.tableOffset advanceTarget tailTarget (stack.map (indices.value mapping))) := by
  operand_test (exact advances _ _ _ observable)

/-- Arithmetic over two numbers agrees on both sides. -/
theorem ResultRenamed.arithmeticPair
    {operate : CIL.Value → CIL.Value → Except CIL.ArithmeticFault CIL.Value}
    {push pushTarget : Except CIL.ArithmeticFault CIL.Value → List Value →
      ExecutionResult FrameAction}
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (pushes : ∀ result rest, ResultRenamed mapping relation (push result rest)
      (pushTarget result (rest.map (indices.value mapping))))
    (tails : SuccessOrThrow tail → ResultRenamed mapping relation tail tailTarget)
    (observable : SuccessOrThrow (Dispatch.arithmeticPair operate push tail stack)) :
    ResultRenamed mapping relation (Dispatch.arithmeticPair operate push tail stack)
      (Dispatch.arithmeticPair operate pushTarget tailTarget
        (stack.map (indices.value mapping))) := by
  operand_test (exact pushes _ _)
#print axioms ResultRenamed.arithmeticPair

/-- Conversions of one number agree on both sides. -/
theorem ResultRenamed.convertedNumber
    {convert : CIL.Value → Except CIL.ArithmeticFault CIL.Value}
    {push pushTarget : Except CIL.ArithmeticFault CIL.Value → List Value →
      ExecutionResult FrameAction}
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (pushes : ∀ result rest, ResultRenamed mapping relation (push result rest)
      (pushTarget result (rest.map (indices.value mapping))))
    (tails : SuccessOrThrow tail → ResultRenamed mapping relation tail tailTarget)
    (observable : SuccessOrThrow (Dispatch.convertedNumber convert push tail stack)) :
    ResultRenamed mapping relation (Dispatch.convertedNumber convert push tail stack)
      (Dispatch.convertedNumber convert pushTarget tailTarget
        (stack.map (indices.value mapping))) := by
  operand_test (exact pushes _ _)
#print axioms ResultRenamed.convertedNumber

/-- A reference comparison pushes the same answer on both sides. -/
theorem Memory.Renamed.referenceCompareCall (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (comparison : CIL.ReferenceRelation) (pc : Nat)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (referenceCompareCall comparison pc sourceFrame stack source)) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (referenceCompareCall comparison pc sourceFrame stack source)
      (referenceCompareCall comparison pc targetFrame (stack.map (indices.value mapping))
        target) := by
  cases comparison with
  | same =>
    have view (frame : Frame) (stack : List Value) (memory : Memory) :
        CIL.Safety.referenceCompareCall .same pc frame stack memory =
          Dispatch.comparedReferences (CIL.Safety.referenceEqual memory)
            (Dispatch.pushTest frame memory (pc + 1)) (.error .invalidState) stack := by
      cil_kernel_rfl
    rw [view] at observable ⊢
    rw [view]
    exact .comparedReferences bounds related.referenceEqual
      (related.pushTest frames _) (fun _ => .error _) observable
  | less =>
    have view (frame : Frame) (stack : List Value) (memory : Memory) :
        CIL.Safety.referenceCompareCall .less pc frame stack memory =
          Dispatch.comparedReferences (CIL.Safety.referenceLess memory)
            (Dispatch.pushTest frame memory (pc + 1)) (.error .invalidState) stack := by
      cil_kernel_rfl
    rw [view] at observable ⊢
    rw [view]
    exact .comparedReferences bounds related.referenceLess
      (related.pushTest frames _) (fun _ => .error _) observable
  | greater =>
    have view (frame : Frame) (stack : List Value) (memory : Memory) :
        CIL.Safety.referenceCompareCall .greater pc frame stack memory =
          Dispatch.comparedReferences
            (fun left right => CIL.Safety.referenceLess memory right left)
            (Dispatch.pushTest frame memory (pc + 1)) (.error .invalidState) stack := by
      cil_kernel_rfl
    rw [view] at observable ⊢
    rw [view]
    exact .comparedReferences bounds (fun left right leftBound rightBound =>
      related.referenceLess right left rightBound leftBound)
      (related.pushTest frames _) (fun _ => .error _) observable

/-- A reference moves back by the same offset on both sides. -/
theorem Memory.Renamed.referenceSubtractCall
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame) (pc : Nat)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (referenceSubtractCall pc sourceFrame stack source)
      (referenceSubtractCall pc targetFrame (stack.map (indices.value mapping)) target) := by
  rcases stack with _ | ⟨offset, _ | ⟨reference, rest⟩⟩
  · exact .error _
  · cases offset <;> exact .error _
  have bound := bounds reference (by simp)
  cases offset with
  | scalar offset =>
    cases reference with
    | reference _ | readOnlyReference _ =>
      exact (related.referenceSubtract _ bound _).bind _ _ fun _ _ same =>
        same ▸ .ok (.next related frames)
    | _ => exact .error _
  | _ => exact .error _
#print axioms Memory.Renamed.referenceSubtractCall

/-- The checked result of faulting arithmetic is pushed alike on both sides. -/
theorem Memory.Renamed.pushArithmetic (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame) (pc : Nat)
    (result : Except CIL.ArithmeticFault CIL.Value) (rest : List Value) :
    ResultRenamed mapping (FrameAction.Renamed indices mapping scopes)
      (Dispatch.pushArithmetic pc sourceFrame source result rest)
      (Dispatch.pushArithmetic pc targetFrame target result
        (rest.map (indices.value mapping))) := by
  refine (ResultRenamed.arithmetic mapping result).bind _ _ ?_
  rintro value _ rfl
  refine (related.checkedValue (.scalar value) trivial).bindWithSuccess _ _ ?_
  rintro checked _ checkedStep rfl
  rw [indices.push_of_not_home mapping rest (checkedValue_not_spanHome checkedStep)]
  exact .ok (.next related frames)

end DispatchTests

#print axioms ResultRenamed.specified
#print axioms Memory.Renamed.sharedTail
#print axioms ResultRenamed.comparedValues
#print axioms ResultRenamed.referenceSubtraction
#print axioms ResultRenamed.tableOffset
#print axioms Memory.Renamed.referenceCompareCall
#print axioms Memory.Renamed.pushArithmetic

end CIL.Safety
