import CIL.Safety.CheckedValueRenaming
import CIL.Safety.ViewPositionRenaming
import CIL.Safety.ValueMemoryRenaming
import CIL.Safety.ReferenceRenaming
import CIL.Safety.CheckedReferenceBounds

/-!
# Memory instruction simulation

Successful memory instructions transport their checked effects and evaluation stacks across
an allocation renaming. Local-home insertion does not change scalar computation or access checks.
-/

namespace CIL.Safety

-- Stack lists are renamed by the local map of the frame that holds them.
variable {indices : LocalIndexMap}

/-- Closes a renamed push whose pushed value came from `formValue`, `formObject`,
    `loadSlot` or `loadArraySlot`, none of which yields a home. -/
macro "push_renamed" related:term : tactic => `(tactic| first
  | exact .ok ⟨$related, rfl⟩
  | exact .ok ⟨$related, LocalIndexMap.push_of_not_home _ _ _ (by first
      | exact formValue_not_spanHome (by assumption)
      | exact formObject_not_spanHome (by assumption)
      | exact loadSlot_not_spanHome (by assumption)
      | exact loadArraySlot_not_spanHome (by assumption))⟩)

/-- An observable checked outcome is successful or raises a named CLR exception. -/
def SuccessOrThrow : ExecutionResult α → Prop
  | .ok _ => True
  | .error (.thrown _) => True
  | .error _ => False

/-- A successful or throwing sequence continues observably after a successful first step. -/
theorem SuccessOrThrow.bind_right {first : ExecutionResult α} {next : α → ExecutionResult β}
    {value : α} (observable : SuccessOrThrow (first >>= next)) (success : first = .ok value) :
    SuccessOrThrow (next value) := by
  subst success
  exact observable
#print axioms SuccessOrThrow.bind_right

/-- A successful or throwing sequence cannot start with an unobservable failure. -/
theorem SuccessOrThrow.bind_left {first : ExecutionResult α}
    {next : α → ExecutionResult β} (observable : SuccessOrThrow (first >>= next)) :
    SuccessOrThrow first := by
  cases first with
  | ok value => trivial
  | error fault => cases fault <;> exact observable
#print axioms SuccessOrThrow.bind_left

/-- Validating a byte view preserves both the checked fault and its allocation-relative location. -/
theorem Memory.Renamed.checkedSpanValidate {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (view : SpanView)
    (bound : view.reference.Below mapping.sourceLimit) (width : Nat := 0) :
    ResultRenamed mapping Eq (checkedAt view.reference width (view.validate source))
      (checkedAt (mapping.managedReference view.reference) width
        ((mapping.spanView view).validate target)) := by
  rw [related.spanValidate view bound]
  exact (ResultEquivalent.eq_refl _).checkedAt _ _
#print axioms Memory.Renamed.checkedSpanValidate

/-- Snapshot copies transport source reads, destination writes and the exact success flag. -/
private theorem Memory.Renamed.spanCopyInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (width : Nat) (tryCopy : Bool)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (spanCopyInstruction width tryCopy stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (spanCopyInstruction width tryCopy stack source)
      (spanCopyInstruction width tryCopy (stack.map (indices.value mapping)) target) := by
  unfold CIL.Safety.spanCopyInstruction at observable ⊢
  split at observable
  · rename_i destinationView sourceView rest
    simp only [List.map_cons, LocalIndexMap.value]
    dsimp only [AllocationRenaming.spanView]
    simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
    obtain ⟨destinationBound, sourceBound, restBound⟩ := bounds
    apply (related.checkedSpanValidate sourceView sourceBound).bindWithSuccess
    intro first second sourceStep same
    subst second
    apply (related.checkedSpanValidate destinationView destinationBound).bindWithSuccess
    intro first second destinationStep same
    subst second
    cases sourceAddress : sourceView.reference <;>
      cases destinationAddress : destinationView.reference
    all_goals simp only [sourceAddress, destinationAddress, ManagedReference.Below]
      at sourceBound destinationBound
    all_goals cases tryCopy <;>
      simp only [sourceAddress, destinationAddress, AllocationRenaming.managedReference,
        writeIndexed_eq, Bool.false_eq_true, Bool.true_eq, ite_true, ite_false]
    all_goals repeat' first
      | exact .ok ⟨related, rfl⟩
      | exact .error _
      | (apply (related.checkedRead _ (by assumption) _ _ _ _).bindWithSuccess
         intro first second sourceStep same
         subst second)
      | (apply (related.checkedWrite _ (by assumption) _ _ _ _).bindWithSuccess
         intro first second sourceStep memoryRelated
         exact .ok ⟨memoryRelated, rfl⟩)
      | (split <;> try simp only [*, Bind.bind, Except.bind])
  · repeat first | contradiction | cases observable | split at observable
#print axioms Memory.Renamed.spanCopyInstructionResult

/-- Comparisons read the same bytes through renamed views and push the same flag. -/
private theorem Memory.Renamed.spanEqualInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (width : Nat)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (spanEqualInstruction width stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (spanEqualInstruction width stack source)
      (spanEqualInstruction width (stack.map (indices.value mapping)) target) := by
  unfold CIL.Safety.spanEqualInstruction at observable ⊢
  split at observable
  · rename_i rightView leftView rest
    simp only [List.map_cons, LocalIndexMap.value]
    dsimp only [AllocationRenaming.spanView]
    simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
    obtain ⟨rightBound, leftBound, restBound⟩ := bounds
    apply (related.checkedSpanValidate leftView leftBound).bindWithSuccess
    intro first second leftStep same
    subst second
    apply (related.checkedSpanValidate rightView rightBound).bindWithSuccess
    intro first second rightStep same
    subst second
    cases leftAddress : leftView.reference <;> cases rightAddress : rightView.reference
    all_goals simp only [leftAddress, rightAddress, ManagedReference.Below] at leftBound rightBound
    all_goals simp only [leftAddress, rightAddress, AllocationRenaming.managedReference]
    all_goals repeat' first
      | exact .ok ⟨related, rfl⟩
      | exact .error _
      | (apply (related.checkedRead _ (by assumption) _ _ _ _).bindWithSuccess
         intro first second readStep same
         subst second)
      | (split <;> try simp only [*, Bind.bind, Except.bind])
  · repeat first | contradiction | cases observable | split at observable
#print axioms Memory.Renamed.spanEqualInstructionResult

/-- A byte span search reads the same bytes at the renamed view and pushes the same index. -/
private theorem Memory.Renamed.spanIndexOfAnyExceptInstructionResult
    {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (spanIndexOfAnyExceptInstruction stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (spanIndexOfAnyExceptInstruction stack source)
      (spanIndexOfAnyExceptInstruction (stack.map (indices.value mapping)) target) := by
  unfold CIL.Safety.spanIndexOfAnyExceptInstruction at observable ⊢
  split at observable
  · rename_i value view rest
    simp only [List.map_cons, LocalIndexMap.value]
    dsimp only [AllocationRenaming.spanView]
    simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
    obtain ⟨_, viewBound, restBound⟩ := bounds
    apply (related.checkedSpanValidate view viewBound).bindWithSuccess
    intro first second validated same
    subst second
    cases address : view.reference
    all_goals simp only [address, ManagedReference.Below] at viewBound
    all_goals simp only [SpanView.bytes, address, AllocationRenaming.managedReference]
    all_goals repeat' first
      | exact .ok ⟨related, rfl⟩
      | exact .error _
      | (apply (related.checkedRead _ (by assumption) _ _ _ _).bindWithSuccess
         intro first second loaded same
         subst second)
      | (split <;> try simp only [*, Bind.bind, Except.bind, Pure.pure, Except.pure])
  · repeat first | contradiction | cases observable | split at observable

#print axioms Memory.Renamed.spanIndexOfAnyExceptInstructionResult

/-- Repeating snapshot bytes preserves allocation renaming and initialization masks. -/
theorem Memory.Renamed.spanFillSnapshot {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (view : SpanView)
    (bound : view.reference.Below mapping.sourceLimit) (element : List (BitVec 8 × Bool)) :
    ResultEquivalent (Memory.Renamed mapping scopes)
      (view.fillSnapshot source element) ((mapping.spanView view).fillSnapshot target element) := by
  unfold SpanView.fillSnapshot SpanView.fillWith
  rw [related.spanValidate view bound]
  apply ResultEquivalent.bind_same
  intro checked
  dsimp only [AllocationRenaming.spanView]
  repeat' first
    | exact .error _
    | exact .ok related
    | (apply ResultEquivalent.bind_same; intro)
    | (split <;> simp only [*, Bind.bind, Except.bind, Pure.pure, Except.pure,
        Bool.false_eq_true, ite_true, ite_false])
    | (cases reference : view.reference <;>
        simp only [AllocationRenaming.managedReference])
    | exact related.writeSnapshot _
        (by simpa only [*, ManagedReference.Below] using bound) _ _
#print axioms Memory.Renamed.spanFillSnapshot

/-- Fill and clear preserve their exact checked write under allocation renaming. -/
private theorem Memory.Renamed.spanFillInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (width : Nat) (clear : Bool)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (spanFillInstruction width clear stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (spanFillInstruction width clear stack source)
      (spanFillInstruction width clear (stack.map (indices.value mapping)) target) := by
  cases clear <;> simp only [CIL.Safety.spanFillInstruction] at observable ⊢
  all_goals split at observable
  all_goals try simp only [List.map_cons, LocalIndexMap.value]
  all_goals try dsimp only [AllocationRenaming.spanView]
  all_goals try solve | repeat first | contradiction | cases observable | split at observable
  all_goals clear observable
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals repeat first
    | (apply ((related.spanFillSnapshot _ (by assumption) _).checkedAt _ _).bindWithSuccess
       intro first second sourceStep memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | exact .error _
    | (apply ((related.spanFill _ (by assumption) _).checkedAt _ _).bindWithSuccess
       intro first second sourceStep memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | (split <;> try simp only [*, Bind.bind, Except.bind])
#print axioms Memory.Renamed.spanFillInstructionResult

/-- Array filling transports through the existing slice and fill allocation-renaming rules. -/
private theorem Memory.Renamed.arrayFillInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (element : CIL.ArrayElement) (counted : Bool)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (arrayFillInstruction element counted stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (arrayFillInstruction element counted stack source)
      (arrayFillInstruction element counted (stack.map (indices.value mapping)) target) := by
  unfold arrayFillInstruction at observable ⊢
  split at observable
  · rename_i value input rest
    simp only [List.map_cons, LocalIndexMap.value, Bind.bind,
      Except.bind, Pure.pure, Except.pure] at observable ⊢
    split at observable
    · rename_i view
      dsimp +instances only [AllocationRenaming.arrayView]
      simp only [mapping.isNull]
      split at observable
      · simp only [*, ite_true]; exact .error _
      · simp only [*, Bool.false_eq_true, ite_false]
        apply (related.checkedSpanValidate view.storage
          (by simpa only [List.mem_cons, forall_eq_or_imp, Value.Below, ArrayView.storage] using
            (bounds (.array view) (by simp)))).bindWithSuccess
        intro checked renamed sourceStep same
        cases checked
        cases renamed
        change checkedAt view.reference 0 (view.validate source) = .ok () at sourceStep
        simp only [sourceStep, Bind.bind, Except.bind] at observable
        split at observable
        · simp only [*, ite_true]; exact .error _
        · simp only [*, Bool.false_eq_true, ite_false]
          have renamed :=
            related.spanFillInstructionResult (indices := indices) element.width false
              (.scalar value :: .bufferSpan view.storage :: rest)
              (by simpa only [List.mem_cons, forall_eq_or_imp, Value.Below, ArrayView.storage]
                    using bounds) observable
          simpa only [List.map_cons, AllocationRenaming.value, LocalIndexMap.value,
            AllocationRenaming.spanView, ArrayView.storage] using renamed
    · simp only [AllocationRenaming.managedReference]
      exact .error _
    · cases observable
  · rename_i count start value input rest
    simp only [List.map_cons, LocalIndexMap.value, Bind.bind,
      Except.bind, Pure.pure, Except.pure] at observable ⊢
    split at observable
    · rename_i view
      dsimp +instances only [AllocationRenaming.arrayView]
      simp only [mapping.isNull]
      simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
      split at observable
      · simp only [*, ite_true]; exact .error _
      · simp only [*, Bool.false_eq_true, ite_false]
        apply (related.checkedSpanValidate view.storage bounds.2.2.2.1).bindWithSuccess
        intro checked renamed sourceStep same
        cases checked
        cases renamed
        change checkedAt view.reference 0 (view.validate source) = .ok () at sourceStep
        simp only [sourceStep, Bind.bind, Except.bind] at observable
        split at observable
        · simp only [*, ite_true]; exact .error _
        · simp only [*, Bool.false_eq_true, ite_false]
          split at observable
          · rename_i validRange
            simp only [validRange, ite_true, Bind.bind, Except.bind,
              Pure.pure, Except.pure]
            apply ((related.spanSlice view.storage bounds.2.2.2.1
              start.toNat count.toNat).checkedAt view.reference 0).bindWithSuccess
            intro first second sourceStep same
            subst second
            have slicedBound : first.reference.Below mapping.sourceLimit := by
              rw [related.sourceLimit]
              exact formed.span_below first (checkedSpanSlice_valid _ _ _ _ _ sourceStep)
            have renamed :=
              related.spanFillInstructionResult (indices := indices) element.width false
              (.scalar value :: .bufferSpan first :: rest)
              (by simpa only [List.mem_cons, forall_eq_or_imp, Value.Below]
                    using And.intro trivial (And.intro slicedBound bounds.2.2.2.2))
              (by simpa only [sourceStep, Bind.bind, Except.bind] using observable)
            simpa only [List.map_cons, AllocationRenaming.value, LocalIndexMap.value] using renamed
          · rename_i invalidRange
            simp only [invalidRange, ite_false, Bind.bind, Except.bind]
            exact .error _
    · simp only [AllocationRenaming.managedReference]
      exact .error _
    · cases observable
  · simp only [Bind.bind, Except.bind] at observable
    cases observable
#print axioms Memory.Renamed.arrayFillInstructionResult

/-- Typed array loads and stores transport the exact snapshot mask and checked authority. -/
theorem Memory.Renamed.arrayTransferInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (element : CIL.ArrayElement) (store : Bool) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (arrayTransferInstruction element store stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (arrayTransferInstruction element store stack source)
      (arrayTransferInstruction element store (stack.map (indices.value mapping)) target) := by
  cases store <;> simp only [arrayTransferInstruction, Bool.false_eq_true, ite_false, ite_true]
    at observable ⊢
  all_goals simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at observable ⊢
  all_goals split at observable
  all_goals repeat' first
    | contradiction
    | cases observable
    | exact .error _
    | exact .ok ⟨by assumption, rfl⟩
    | (try simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
       rcases bounds with ⟨_, bounds⟩)
    | (apply (related.arrayElement _ (by assumption) _ _).bindWithSuccess
       intro first second sourceStep same
       have addressBound : first.allocation < mapping.sourceLimit := by
         rw [related.sourceLimit]
         exact (checkedArrayElement_valid _ _ _ _ _ sourceStep).below formed
       subst second)
    | (apply (related.loadTransfer _ (by assumption) _).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (related.storeTransfer _ (by assumption) _ _).bindWithSuccess
       intro first second sourceStep memoryRelated)
    | (split at observable <;> try simp only [*, List.map_cons, AllocationRenaming.value,
        LocalIndexMap.value, AllocationRenaming.arrayView, AllocationRenaming.managedReference,
        Bool.false_eq_true, ite_false, ite_true, Bind.bind, Except.bind, Pure.pure, Except.pure]
        at observable ⊢)
#print axioms Memory.Renamed.arrayTransferInstructionResult
/-- Checked reference addition transports either operand order to the same allocation. -/
theorem Memory.Renamed.referenceAddInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (size : Nat) (signed : Bool)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (referenceAddInstruction size signed stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (referenceAddInstruction size signed stack source)
      (referenceAddInstruction size signed (stack.map (indices.value mapping)) target) := by
  unfold CIL.Safety.referenceAddInstruction at observable ⊢
  split at observable
  all_goals try simp only [List.map_cons, LocalIndexMap.value]
  all_goals try solve | cases observable
  all_goals clear observable
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals repeat first
    | exact .error _
    | exact .ok ⟨related, rfl⟩
    | (apply (related.displaceReference _ (by assumption) _ _).bind
       intro first second same
       subst second
       exact .ok ⟨related, rfl⟩)
    | (split <;> try simp only [*, Bind.bind, Except.bind])
#print axioms Memory.Renamed.referenceAddInstructionResult

/-- Wide multiplication and out-reference division store through the renamed reference. -/
private theorem Memory.Renamed.wideArithmeticInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (operation : CIL.MemoryOp)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (wideArithmeticInstruction operation stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (wideArithmeticInstruction operation stack source)
      (wideArithmeticInstruction operation (stack.map (indices.value mapping)) target) := by
  unfold wideArithmeticInstruction at observable ⊢
  split at observable
  all_goals try simp only [List.map_cons, LocalIndexMap.value]
  all_goals try solve | repeat first | contradiction | cases observable | split at observable
  all_goals clear observable
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals repeat first
    | exact .ok ⟨related, rfl⟩
    | exact .error _
    | (apply (related.storeValue _ (by assumption) _).bindWithSuccess
       intro first second sourceStep memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | (apply (mapping.referenceAt _).bindWithSuccess
       intro first second sourceStep same
       have addressBound := referenceAt_below (by assumption) sourceStep
       subst second)
    | (apply (related.checkedWrite _ (by assumption) _ _ _ _).bindWithSuccess
       intro first second sourceStep memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | (split <;> try simp only [*, AllocationRenaming.managedReference, Bind.bind, Except.bind])
#print axioms Memory.Renamed.wideArithmeticInstructionResult

/-- Locating an object field maps the object's allocation and keeps every check and fault. -/
theorem Memory.Renamed.objectFieldAddress {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (reference : ManagedReference)
    (bound : reference.Below mapping.sourceLimit) (owner : CIL.Extraction.TypeExpr)
    (offset : Nat) :
    ResultRenamed mapping (fun left right => right = mapping.reference left)
      (CIL.Safety.objectFieldAddress source reference owner offset)
      (CIL.Safety.objectFieldAddress target (mapping.managedReference reference) owner
        offset) := by
  cases reference with
  | null => exact .error _
  | address reference =>
    have allocations := related.allocations reference.allocation bound
    have moved := related.checkedAdd reference bound 1 (BitVec.ofNat 64 offset)
      (.address reference) 0
    simp only [CIL.Safety.objectFieldAddress, AllocationRenaming.managedReference,
      AllocationRenaming.reference, CIL.Safety.liveAllocation, checkedAt, Except.mapError,
      Bind.bind, Except.bind] at moved ⊢
    generalize source.allocations reference.allocation = sourceAllocation at allocations ⊢
    generalize target.allocations (mapping.image reference.allocation) = targetAllocation
      at allocations ⊢
    cases allocations with
    | none => exact .error (.memory .missingAllocation (.address reference) 0)
    | @some sourceDescriptor targetDescriptor descriptors =>
      obtain ⟨kinds, -, live, -⟩ := descriptors
      dsimp only
      rw [← live]
      cases sourceDescriptor.live with
      | false => exact .error (.memory .expiredLifetime (.address reference) 0)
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
            | (rename_i type
               by_cases origin : reference.offset = 0 <;>
                 by_cases typed : owner ∈ type.lineage <;>
                 simp only [origin, typed, ne_eq, not_true_eq_false, not_false_eq_true,
                   ite_true, ite_false]
               all_goals first | exact .error _ | (simp only [origin] at moved; exact moved))
#print axioms Memory.Renamed.objectFieldAddress

/-- Locating an array of class references maps its origin and keeps its element class, its
    length, and every check and fault. -/
theorem Memory.Renamed.referenceArrayOf {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (array : ManagedReference)
    (bound : array.Below mapping.sourceLimit) :
    ResultRenamed mapping (fun left right => right = (mapping.reference left.1, left.2))
      (CIL.Safety.referenceArrayOf source array)
      (CIL.Safety.referenceArrayOf target (mapping.managedReference array)) := by
  cases array with
  | null => exact .error _
  | address address =>
    have found := related.liveAllocation address.allocation bound
    simp only [CIL.Safety.referenceArrayOf, AllocationRenaming.managedReference,
      AllocationRenaming.reference, checkedAt, Except.mapError, Bind.bind, Except.bind]
    revert found
    generalize CIL.Safety.liveAllocation source address.allocation = sourceFound
    generalize CIL.Safety.liveAllocation target (mapping.image address.allocation) =
      targetFound
    intro found
    cases found with
    | error fault => exact .error (.memory fault (.address address) 0)
    | @ok sourceDescriptor targetDescriptor descriptors =>
      obtain ⟨kinds, layouts, -, -⟩ := descriptors
      dsimp only
      rw [← layouts]
      revert kinds
      generalize sourceDescriptor.kind = sourceKind
      generalize targetDescriptor.kind = targetKind
      intro kinds
      cases kinds with
      | frame => exact .error .invalidState
      | same =>
        split
        · by_cases origin : address.offset = 0
          · simp only [origin, ite_true]
            exact .ok (by simp only [origin])
          · simp only [origin, ite_false]
            exact .error .invalidState
        · exact .error .invalidState
#print axioms Memory.Renamed.referenceArrayOf

/-- Locating an element slot maps the array's allocation and keeps every check and fault. -/
theorem Memory.Renamed.referenceArraySlot {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (array : ManagedReference)
    (bound : array.Below mapping.sourceLimit) (index : Nat) :
    ResultRenamed mapping (fun left right => right = (mapping.reference left.1, left.2))
      (CIL.Safety.referenceArraySlot source array index)
      (CIL.Safety.referenceArraySlot target (mapping.managedReference array) index) := by
  unfold CIL.Safety.referenceArraySlot
  apply (related.referenceArrayOf array bound).bind
  intro left right same
  subst same
  by_cases inside : index < left.2.2 <;> simp only [inside, ite_true, ite_false]
  · exact .ok rfl
  · exact .error _
#print axioms Memory.Renamed.referenceArraySlot

/-- The covariance check gives the same answer for the mapped value: related allocations keep
    their runtime type. -/
theorem Memory.Renamed.storableIn {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (element : CIL.Extraction.TypeExpr)
    (value : ManagedReference) (bound : value.Below mapping.sourceLimit) :
    ResultRenamed mapping Eq (CIL.Safety.storableIn source element value)
      (CIL.Safety.storableIn target element (mapping.managedReference value)) := by
  cases value with
  | null => exact .ok rfl
  | address address =>
    have found := related.liveAllocation address.allocation bound
    simp only [CIL.Safety.storableIn, AllocationRenaming.managedReference,
      AllocationRenaming.reference, checkedAt, Except.mapError, Bind.bind, Except.bind]
    revert found
    generalize CIL.Safety.liveAllocation source address.allocation = sourceFound
    generalize CIL.Safety.liveAllocation target (mapping.image address.allocation) =
      targetFound
    intro found
    cases found with
    | error fault => exact .error (.memory fault (.address address) 0)
    | @ok sourceDescriptor targetDescriptor descriptors =>
      obtain ⟨kinds, -, -, -⟩ := descriptors
      dsimp only
      revert kinds
      generalize sourceDescriptor.kind = sourceKind
      generalize targetDescriptor.kind = targetKind
      intro kinds
      cases kinds with
      | frame => exact .error .invalidState
      | same =>
        repeat first
          | exact .ok rfl
          | exact .error _
          | split
#print axioms Memory.Renamed.storableIn

/-- Changing the mapped field to the mapped reference keeps the memories related. -/
theorem Memory.Renamed.setSlot {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (field : Reference)
    (bound : field.allocation < mapping.sourceLimit) (value : ManagedReference) :
    Memory.Renamed mapping scopes (CIL.Safety.setSlot source field value)
      (CIL.Safety.setSlot target (mapping.reference field) (mapping.managedReference value)) := by
  refine { related with slots := ?_ }
  intro identity identityBound offset
  simp only [CIL.Safety.setSlot, AllocationRenaming.reference]
  by_cases same : identity = field.allocation
  · subst same
    by_cases located : offset = field.offset <;>
      simp only [located, ite_true, ite_false, related.slots _ identityBound]
  · have apart : mapping.image identity ≠ mapping.image field.allocation :=
      fun images => same (mapping.injective _ _ identityBound bound images)
    simp only [same, apart, ite_false, related.slots _ identityBound]
#print axioms Memory.Renamed.setSlot

/-- Loading the mapped field yields the mapped reference, or the same fault. -/
theorem Memory.Renamed.loadSlot {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (field : Reference) (bound : field.allocation < mapping.sourceLimit) :
    ResultRenamed mapping (fun left right => right = mapping.value left)
      (CIL.Safety.loadSlot source field)
      (CIL.Safety.loadSlot target (mapping.reference field)) := by
  unfold CIL.Safety.loadSlot
  rw [related.access field bound]
  have held : target.slots (mapping.reference field).allocation
      (mapping.reference field).offset =
      mapping.managedReference (source.slots field.allocation field.offset) :=
    related.slots field.allocation bound field.offset
  rw [held]
  apply ((ResultEquivalent.eq_refl _).checkedAt (.address field) objectFieldSlot).bind
  intro _ _ _
  apply related.formObject
  cases stored : source.slots field.allocation field.offset with
  | null => trivial
  | address reference =>
    rw [related.sourceLimit]
    exact formed.slots _ _ _ stored
#print axioms Memory.Renamed.loadSlot

/-- Storing the mapped reference into the mapped field relates the memories, or faults alike. -/
theorem Memory.Renamed.storeSlot {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (field : Reference)
    (bound : field.allocation < mapping.sourceLimit) (value : ManagedReference)
    (valueBound : value.Below mapping.sourceLimit) :
    ResultRenamed mapping (Memory.Renamed mapping scopes)
      (CIL.Safety.storeSlot source field value)
      (CIL.Safety.storeSlot target (mapping.reference field)
        (mapping.managedReference value)) := by
  unfold CIL.Safety.storeSlot
  rw [related.access field bound]
  apply ((ResultEquivalent.eq_refl _).checkedAt (.address field) objectFieldSlot).bind
  intro _ _ _
  apply (related.formObject value valueBound).bind
  intro _ _ _
  exact .ok (related.setSlot field bound value)
#print axioms Memory.Renamed.storeSlot

/-- The array a value-array field holds maps to the array of the mapped reference, with the
    same length and the same faults. -/
theorem Memory.Renamed.arrayOfSlot {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (held : ManagedReference)
    (bound : held.Below mapping.sourceLimit) (element : CIL.ArrayElement) :
    ResultRenamed mapping (fun left right => right = mapping.value left)
      (CIL.Safety.arrayOfSlot source held element)
      (CIL.Safety.arrayOfSlot target (mapping.managedReference held) element) := by
  cases held with
  | null =>
    have validated : ArrayView.validate ⟨.null, 0, element⟩ target =
        ArrayView.validate ⟨.null, 0, element⟩ source :=
      related.arrayValidate ⟨.null, 0, element⟩ trivial
    simp only [CIL.Safety.arrayOfSlot, AllocationRenaming.managedReference, validated]
    generalize ArrayView.validate ⟨.null, 0, element⟩ source = checked
    cases checked <;> simp only [checkedAt, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
    · exact .error _
    · exact .ok rfl
  | address address =>
    have found := related.liveAllocation address.allocation bound
    have validated := fun length =>
      related.arrayValidate ⟨.address address, length, element⟩ bound
    simp only [AllocationRenaming.arrayView, AllocationRenaming.managedReference,
      AllocationRenaming.reference] at validated
    simp only [CIL.Safety.arrayOfSlot, AllocationRenaming.managedReference,
      AllocationRenaming.reference, checkedAt, Except.mapError, Bind.bind, Except.bind]
    revert found
    generalize CIL.Safety.liveAllocation source address.allocation = sourceFound
    generalize CIL.Safety.liveAllocation target (mapping.image address.allocation) =
      targetFound
    intro found
    cases found with
    | error fault => exact .error (.memory fault (.address address) 0)
    | @ok sourceDescriptor targetDescriptor descriptors =>
      obtain ⟨kinds, layouts, -, -⟩ := descriptors
      dsimp only
      rw [← layouts]
      revert kinds
      generalize sourceDescriptor.kind = sourceKind
      generalize targetDescriptor.kind = targetKind
      intro kinds
      cases kinds with
      | frame => simp only [reduceCtorEq, false_and, ite_false]; exact .error .invalidState
      | same =>
        split
        · rw [validated]
          generalize ArrayView.validate _ source = checked
          cases checked <;> simp only [Pure.pure, Except.pure]
          · exact .error _
          · exact .ok rfl
        · exact .error .invalidState
#print axioms Memory.Renamed.arrayOfSlot

/-- Loading the mapped value-array field yields the mapped array, or the same fault. -/
theorem Memory.Renamed.loadArraySlot {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (field : Reference) (bound : field.allocation < mapping.sourceLimit)
    (element : CIL.ArrayElement) :
    ResultRenamed mapping (fun left right => right = mapping.value left)
      (CIL.Safety.loadArraySlot source field element)
      (CIL.Safety.loadArraySlot target (mapping.reference field) element) := by
  unfold CIL.Safety.loadArraySlot
  rw [related.access field bound]
  have held : target.slots (mapping.reference field).allocation
      (mapping.reference field).offset =
      mapping.managedReference (source.slots field.allocation field.offset) :=
    related.slots field.allocation bound field.offset
  rw [held]
  apply ((ResultEquivalent.eq_refl _).checkedAt (.address field) objectFieldSlot).bind
  intro _ _ _
  apply related.arrayOfSlot
  cases stored : source.slots field.allocation field.offset with
  | null => trivial
  | address reference =>
    rw [related.sourceLimit]
    exact formed.slots _ _ _ stored
#print axioms Memory.Renamed.loadArraySlot

/-- The reference kept for the mapped array is the mapped reference, with the same faults. -/
theorem Memory.Renamed.arraySlotValue {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (view : ArrayView)
    (bound : view.reference.Below mapping.sourceLimit) (element : CIL.ArrayElement) :
    ResultRenamed mapping (fun left right => right = mapping.managedReference left)
      (CIL.Safety.arraySlotValue source view element)
      (CIL.Safety.arraySlotValue target (mapping.arrayView view) element) := by
  rcases view with ⟨held, length, elementType⟩
  cases held with
  | null => exact .ok rfl
  | address address =>
    have found := related.liveAllocation address.allocation bound
    simp only [CIL.Safety.arraySlotValue, AllocationRenaming.arrayView,
      AllocationRenaming.managedReference, AllocationRenaming.reference, checkedAt,
      Except.mapError, Bind.bind, Except.bind]
    revert found
    generalize CIL.Safety.liveAllocation source address.allocation = sourceFound
    generalize CIL.Safety.liveAllocation target (mapping.image address.allocation) =
      targetFound
    intro found
    cases found with
    | error fault => exact .error (.memory fault (.address address) 0)
    | @ok sourceDescriptor targetDescriptor descriptors =>
      obtain ⟨kinds, layouts, -, -⟩ := descriptors
      dsimp only
      rw [← layouts]
      revert kinds
      generalize sourceDescriptor.kind = sourceKind
      generalize targetDescriptor.kind = targetKind
      intro kinds
      cases kinds with
      | frame => simp only [reduceCtorEq, false_and, ite_false]; exact .error .invalidState
      | same =>
        split <;> rename_i checks <;> simp only [checks, ↓reduceIte]
        · exact .ok (by simp only [checks])
        · exact .error .invalidState
#print axioms Memory.Renamed.arraySlotValue

/-- Storing the mapped array into the mapped value-array field relates the memories, or faults
    alike. -/
theorem Memory.Renamed.storeArraySlot {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (field : Reference)
    (bound : field.allocation < mapping.sourceLimit) (view : ArrayView)
    (viewBound : view.reference.Below mapping.sourceLimit) (element : CIL.ArrayElement) :
    ResultRenamed mapping (Memory.Renamed mapping scopes)
      (CIL.Safety.storeArraySlot source field view element)
      (CIL.Safety.storeArraySlot target (mapping.reference field) (mapping.arrayView view)
        element) := by
  unfold CIL.Safety.storeArraySlot
  rw [related.access field bound]
  apply ((ResultEquivalent.eq_refl _).checkedAt (.address field) objectFieldSlot).bind
  intro _ _ _
  apply (related.arraySlotValue view viewBound element).bind
  intro left right same
  subst same
  exact .ok (related.setSlot field bound left)
#print axioms Memory.Renamed.storeArraySlot

/-- Class field loads read the mapped field and leave the related memories as they were. -/
theorem Memory.Renamed.classFieldLoadResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (owner : CIL.Extraction.TypeExpr)
    (offset : Nat) (slot : CIL.ClassSlot) (formed : source.WellFormed)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (classFieldLoad owner offset slot stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (classFieldLoad owner offset slot stack source)
      (classFieldLoad owner offset slot (stack.map (indices.value mapping)) target) := by
  unfold classFieldLoad at observable ⊢
  split at observable
  all_goals try simp only [List.map_cons, LocalIndexMap.value]
  all_goals try solve | repeat first | contradiction | cases observable | split at observable
  all_goals clear observable
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals repeat first
    | exact .ok ⟨related, rfl⟩
    | exact .error _
    | (apply (related.objectFieldAddress _ (by assumption) _ _).bindWithSuccess
       intro first second sourceStep same
       have addressBound := objectFieldAddress_below (by assumption) sourceStep
       subst second)
    | (apply (related.loadValue (.address _) (by assumption) _ _).bindWithSuccess
       intro first second sourceStep same
       subst second
       exact .ok ⟨related, rfl⟩)
    | (apply (related.checkedWrite _ (by assumption) _ _ _ _).bindWithSuccess
       intro first second sourceStep memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | (apply (related.loadSlot formed _ (by assumption)).bindWithSuccess
       intro first second sourceStep same
       subst second
       push_renamed related)
    | (apply (related.referenceArrayOf _ (by assumption)).bind
       intro first second same
       subst second
       exact .ok ⟨related, rfl⟩)
    | (apply (related.referenceArraySlot _ (by assumption) _).bindWithSuccess
       intro first second sourceStep same
       have slotBound := referenceArraySlot_below (by assumption) sourceStep
       subst second)
    | (apply (related.storableIn _ _ (by assumption)).bind
       intro first second same
       subst second)
    | (apply (related.storeSlot _ (by assumption) _ (by assumption)).bind
       intro first second memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | (apply (related.loadArraySlot formed _ (by assumption) _).bindWithSuccess
       intro first second sourceStep same
       subst second
       push_renamed related)
    | (apply (related.storeArraySlot _ (by assumption) _ (by assumption) _).bind
       intro first second memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | (split <;> try simp only [*, AllocationRenaming.managedReference, Bind.bind, Except.bind])
#print axioms Memory.Renamed.classFieldLoadResult

/-- Class field stores write the mapped field and relate the memories after the write. -/
theorem Memory.Renamed.classFieldStoreResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (owner : CIL.Extraction.TypeExpr)
    (offset : Nat) (slot : CIL.ClassSlot) (formed : source.WellFormed)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (classFieldStore owner offset slot stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (classFieldStore owner offset slot stack source)
      (classFieldStore owner offset slot (stack.map (indices.value mapping)) target) := by
  unfold classFieldStore at observable ⊢
  split at observable
  all_goals try simp only [List.map_cons, LocalIndexMap.value]
  all_goals try solve | repeat first | contradiction | cases observable | split at observable
  all_goals clear observable
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals repeat first
    | exact .ok ⟨related, rfl⟩
    | exact .error _
    | (apply (related.objectFieldAddress _ (by assumption) _ _).bindWithSuccess
       intro first second sourceStep same
       have addressBound := objectFieldAddress_below (by assumption) sourceStep
       subst second)
    | (apply (related.loadValue (.address _) (by assumption) _ _).bindWithSuccess
       intro first second sourceStep same
       subst second
       exact .ok ⟨related, rfl⟩)
    | (apply (related.checkedWrite _ (by assumption) _ _ _ _).bindWithSuccess
       intro first second sourceStep memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | (apply (related.loadSlot formed _ (by assumption)).bindWithSuccess
       intro first second sourceStep same
       subst second
       push_renamed related)
    | (apply (related.referenceArrayOf _ (by assumption)).bind
       intro first second same
       subst second
       exact .ok ⟨related, rfl⟩)
    | (apply (related.referenceArraySlot _ (by assumption) _).bindWithSuccess
       intro first second sourceStep same
       have slotBound := referenceArraySlot_below (by assumption) sourceStep
       subst second)
    | (apply (related.storableIn _ _ (by assumption)).bind
       intro first second same
       subst second)
    | (apply (related.storeSlot _ (by assumption) _ (by assumption)).bind
       intro first second memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | (apply (related.loadArraySlot formed _ (by assumption) _).bindWithSuccess
       intro first second sourceStep same
       subst second
       push_renamed related)
    | (apply (related.storeArraySlot _ (by assumption) _ (by assumption) _).bind
       intro first second memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | (split <;> try simp only [*, AllocationRenaming.managedReference, Bind.bind, Except.bind])
#print axioms Memory.Renamed.classFieldStoreResult

/-- Loading the mapped span field yields the mapped view, or the same fault. -/
theorem Memory.Renamed.loadSpanSlot {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (field : Reference) (bound : field.allocation < mapping.sourceLimit) (width : Nat)
    (writable : Bool) :
    ResultRenamed mapping (fun left right => right = mapping.spanView left)
      (CIL.Safety.loadSpanSlot source field width writable)
      (CIL.Safety.loadSpanSlot target (mapping.reference field) width writable) := by
  have held : target.slots (mapping.reference field).allocation
      (mapping.reference field).offset =
      mapping.managedReference (source.slots field.allocation field.offset) :=
    related.slots field.allocation bound field.offset
  have slotBound : (source.slots field.allocation field.offset).Below mapping.sourceLimit := by
    cases stored : source.slots field.allocation field.offset with
    | null => trivial
    | address reference =>
      rw [related.sourceLimit]
      exact formed.slots _ _ _ stored
  unfold CIL.Safety.loadSpanSlot
  rw [held]
  apply (related.checkedAccess field bound _ _ _ (.address field) objectFieldSlot).bind
  intro _ _ _
  apply (related.checkedAdd field bound 1 _ (.address field) 0).bindWithSuccess
  intro length mappedLength added same
  subst same
  have lengthBound : length.allocation < mapping.sourceLimit := by
    rw [related.sourceLimit]
    exact formed.form_below (checked_add_result_valid _ _ _ _ _ _ _ added)
  apply (related.loadValue (.address length) lengthBound 4 false).bind
  intro value mappedValue same
  rw [← same]
  cases value with
  | i32 bits =>
    apply (related.checkedSpanValidate
      ⟨source.slots field.allocation field.offset, bits.toNat, width, writable⟩ slotBound 0).bind
    intro _ _ _
    exact .ok rfl
  | _ => exact .error _
#print axioms Memory.Renamed.loadSpanSlot

/-- Storing the mapped view into the mapped span field relates the memories, or faults alike. -/
theorem Memory.Renamed.storeSpanSlot {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (field : Reference) (bound : field.allocation < mapping.sourceLimit) (view : SpanView)
    (viewBound : view.reference.Below mapping.sourceLimit) :
    ResultRenamed mapping (Memory.Renamed mapping scopes)
      (CIL.Safety.storeSpanSlot source field view)
      (CIL.Safety.storeSpanSlot target (mapping.reference field) (mapping.spanView view)) := by
  unfold CIL.Safety.storeSpanSlot
  apply (related.checkedAccess field bound _ _ _ (.address field) objectFieldSlot).bind
  intro _ _ _
  apply (related.checkedAdd field bound 1 _ (.address field) 0).bindWithSuccess
  intro length mappedLength added same
  subst same
  have lengthBound : length.allocation < mapping.sourceLimit := by
    rw [related.sourceLimit]
    exact formed.form_below (checked_add_result_valid _ _ _ _ _ _ _ added)
  apply (related.checkedWrite length lengthBound _ _ (.address length) 4).bind
  intro written mappedWritten writtenRelated
  apply (writtenRelated.checkedSpanValidate view viewBound 0).bind
  intro _ _ _
  exact .ok (writtenRelated.setSlot field bound view.reference)
#print axioms Memory.Renamed.storeSpanSlot

/-- Loading the mapped span holder keeps its bytes and yields the mapped view, or the same
    fault. -/
theorem Memory.Renamed.loadHolder {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (home : Reference) (bound : home.allocation < mapping.sourceLimit) (shape : CIL.SpanHolder)
    (bytes : List (BitVec 8)) :
    ResultRenamed mapping (fun left right => right = mapping.value left)
      (CIL.Safety.loadHolder source home shape bytes)
      (CIL.Safety.loadHolder target (mapping.reference home) shape bytes) := by
  unfold CIL.Safety.loadHolder
  apply (related.checkedAdd home bound 1 _ (.address home) 0).bindWithSuccess
  intro field mappedField added same
  subst same
  have fieldBound : field.allocation < mapping.sourceLimit := by
    rw [add_preserves_provenance _ _ _ _ _ (checkedAt_ok added)]
    exact bound
  apply (related.loadSpanSlot formed field fieldBound shape.width shape.writable).bind
  intro view mappedView same
  subst same
  exact .ok rfl
#print axioms Memory.Renamed.loadHolder

/-- Storing a span holder into the mapped home with the mapped view relates the memories, or
    faults alike. -/
theorem Memory.Renamed.storeHolder {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (home : Reference)
    (bound : home.allocation < mapping.sourceLimit) (shape : CIL.SpanHolder)
    (bytes : List (BitVec 8)) (view : SpanView)
    (viewBound : view.reference.Below mapping.sourceLimit) :
    ResultRenamed mapping (Memory.Renamed mapping scopes)
      (CIL.Safety.storeHolder source home shape bytes view)
      (CIL.Safety.storeHolder target (mapping.reference home) shape bytes
        (mapping.spanView view)) := by
  have sameWidth : (mapping.spanView view).width = view.width := rfl
  have sameWritable : (mapping.spanView view).writable = view.writable := rfl
  unfold CIL.Safety.storeHolder
  rw [sameWidth, sameWritable]
  by_cases mismatch : (bytes.length != shape.size.val || view.width != shape.width ||
    (shape.writable && !view.writable)) = true
  all_goals simp only [mismatch, ite_true, ite_false]
  · exact .error .invalidState
  apply (related.checkedWrite home bound bytes 1 (.address home) shape.size.val).bind
  intro written mappedWritten writtenRelated
  apply (writtenRelated.checkedAdd home bound 1 _ (.address home) 0).bindWithSuccess
  intro field mappedField added same
  subst same
  have fieldBound : field.allocation < mapping.sourceLimit := by
    rw [add_preserves_provenance _ _ _ _ _ (checkedAt_ok added)]
    exact bound
  unfold CIL.Safety.storeSpanSlot
  apply (writtenRelated.checkedAccess field fieldBound _ _ _ (.address field)
    objectFieldSlot).bind
  intro _ _ _
  apply (writtenRelated.checkedAdd field fieldBound 1 _ (.address field) 0).bindWithSuccess
  intro length mappedLength lengthAdded same
  subst same
  have lengthBound : length.allocation < mapping.sourceLimit := by
    rw [add_preserves_provenance _ _ _ _ _ (checkedAt_ok lengthAdded)]
    exact fieldBound
  apply (writtenRelated.checkedWrite length lengthBound _ _ (.address length) 4).bind
  intro lengthWritten mappedLengthWritten lengthRelated
  apply (lengthRelated.checkedSpanValidate view viewBound 0).bind
  intro _ _ _
  exact .ok (lengthRelated.setSlot field fieldBound view.reference)
#print axioms Memory.Renamed.storeHolder

/-- Span field loads read the mapped field and leave the related memories as they were. -/
theorem Memory.Renamed.loadSpanFieldResult {indices : LocalIndexMap}
    {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (offset width : Nat) (writable : Bool) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (loadSpanField offset width writable stack source)
      (loadSpanField offset width writable (stack.map (indices.value mapping)) target) := by
  unfold CIL.Safety.loadSpanField
  rcases stack with _ | ⟨head, rest⟩
  · exact .error _
  have headBound := bounds _ (List.mem_cons_self ..)
  cases head
  all_goals try exact .error _
  all_goals
    rename_i reference
    cases reference
  all_goals try exact .error _
  all_goals
    rename_i receiver
    have receiverBound : receiver.allocation < mapping.sourceLimit := headBound
    simp only [List.map_cons, LocalIndexMap.value, AllocationRenaming.managedReference]
    apply (related.checkedAdd receiver receiverBound 1 _ (.address receiver) 0).bindWithSuccess
    intro field mappedField added same
    subst same
    have fieldBound : field.allocation < mapping.sourceLimit := by
      rw [related.sourceLimit]
      exact formed.form_below (checked_add_result_valid _ _ _ _ _ _ _ added)
    apply (related.loadSpanSlot formed field fieldBound width writable).bind
    intro view mappedView same
    subst same
    exact .ok ⟨related, rfl⟩
#print axioms Memory.Renamed.loadSpanFieldResult

/-- Span field stores write the mapped field and relate the memories after the write. -/
theorem Memory.Renamed.storeSpanFieldResult {indices : LocalIndexMap}
    {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (offset width : Nat) (writable : Bool) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (storeSpanField offset width writable stack source)
      (storeSpanField offset width writable (stack.map (indices.value mapping)) target) := by
  unfold CIL.Safety.storeSpanField
  rcases stack with _ | ⟨stored, _ | ⟨holder, rest⟩⟩
  · exact .error _
  · cases stored <;> exact .error _
  have storedBound := bounds _ (List.mem_cons_self ..)
  have holderBound := bounds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  cases holder
  all_goals try (cases stored <;> exact .error _)
  rename_i reference
  cases reference
  · cases stored <;> exact .error _
  rename_i receiver
  have receiverBound : receiver.allocation < mapping.sourceLimit := holderBound
  cases stored
  all_goals try exact .error _
  rename_i view
  have viewBound : view.reference.Below mapping.sourceLimit := storedBound
  simp only [List.map_cons, LocalIndexMap.value, AllocationRenaming.managedReference,
    AllocationRenaming.spanView]
  by_cases mismatch : (view.width != width || (writable && !view.writable)) = true
  · simp only [if_pos mismatch]
    exact .error _
  · simp only [if_neg mismatch]
    apply (related.checkedAdd receiver receiverBound 1 _ (.address receiver) 0).bindWithSuccess
    intro field mappedField added same
    subst same
    have fieldBound : field.allocation < mapping.sourceLimit := by
      rw [related.sourceLimit]
      exact formed.form_below (checked_add_result_valid _ _ _ _ _ _ _ added)
    apply (related.storeSpanSlot formed field fieldBound view viewBound).bind
    intro written mappedWritten writtenRelated
    exact .ok ⟨writtenRelated, rfl⟩
#print axioms Memory.Renamed.storeSpanFieldResult

/-- A span field's address is taken at the mapped field and pushed renamed. -/
theorem Memory.Renamed.spanFieldAddressResult {indices : LocalIndexMap}
    {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target)
    (offset width : Nat) (writable : Bool) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (spanFieldAddress offset width writable stack source)
      (spanFieldAddress offset width writable (stack.map (indices.value mapping)) target) := by
  unfold CIL.Safety.spanFieldAddress
  rcases stack with _ | ⟨head, rest⟩
  · exact .error _
  have headBound := bounds _ (List.mem_cons_self ..)
  cases head
  all_goals try exact .error _
  all_goals
    rename_i reference
    cases reference
  all_goals try exact .error _
  all_goals
    rename_i receiver
    have receiverBound : receiver.allocation < mapping.sourceLimit := headBound
    simp only [List.map_cons, LocalIndexMap.value, AllocationRenaming.managedReference]
    apply (related.checkedAdd receiver receiverBound 1 _ (.address receiver) 0).bindWithSuccess
    intro field mappedField added same
    subst same
    exact .ok ⟨related, rfl⟩
#print axioms Memory.Renamed.spanFieldAddressResult


/-- Looking up a renamed literal table gives the renamed binding. -/
theorem lookup_renamedLiterals (bindings : List (String × Reference))
    (mapping : AllocationRenaming) (text : String) :
    (bindings.map (fun binding => (binding.1, mapping.reference binding.2))).lookup text =
      (bindings.lookup text).map mapping.reference := by
  induction bindings with
  | nil => rfl
  | cons binding rest previous =>
    simp only [List.map_cons, List.lookup]
    split <;> simp_all
#print axioms lookup_renamedLiterals

/-- An observable formation of an address cannot fail. -/
private theorem formObject_observable {memory : Memory} {reference : Reference}
    (observable : SuccessOrThrow (formObject memory (.address reference))) :
    ∃ value, formObject memory (.address reference) = .ok value := by
  revert observable
  simp only [formObject, checkedAt, Except.mapError, Bind.bind, Except.bind]
  cases liveAllocation memory reference.allocation with
  | error fault => intro observable; cases observable
  | ok allocation =>
    dsimp only
    split
    · split
      · exact fun _ => ⟨_, rfl⟩
      · intro observable; cases observable
    · intro observable; cases observable
#print axioms formObject_observable

/-- A string literal loads the renamed binding of its text, formed alike. -/
theorem Memory.Renamed.stringLiteralInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (text : String) (stack : List Value)
    (observable : SuccessOrThrow (stringLiteralInstruction text stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (stringLiteralInstruction text stack source)
      (stringLiteralInstruction text (stack.map (indices.value mapping)) target) := by
  unfold stringLiteralInstruction literalObject at observable ⊢
  rw [related.literals, lookup_renamedLiterals]
  cases bound : source.literals.lookup text with
  | none => simp only [bound] at observable; cases observable
  | some reference =>
    simp only [bound, Option.map_some] at observable ⊢
    obtain ⟨value, sourceFormed⟩ := formObject_observable (SuccessOrThrow.bind_left observable)
    have issued : reference.allocation < mapping.sourceLimit := by
      rw [related.sourceLimit]
      exact formObject_issued sourceFormed formed
    apply (related.formObject (.address reference) issued).bindWithSuccess
    intro first second sourceStep same
    subst second
    push_renamed related
#print axioms Memory.Renamed.stringLiteralInstructionResult

/-- Renaming keeps null and non-null objects apart, so a null guard decides alike. -/
private theorem Memory.Renamed.throwIfNullInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (stack : List Value)
    (observable : SuccessOrThrow (throwIfNullInstruction stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (throwIfNullInstruction stack source)
      (throwIfNullInstruction (stack.map (indices.value mapping)) target) := by
  unfold CIL.Safety.throwIfNullInstruction at observable ⊢
  split at observable
  all_goals try simp only [List.map, LocalIndexMap.value,
    AllocationRenaming.managedReference]
  · exact .error _
  · exact .ok ⟨related, rfl⟩
  · cases observable
#print axioms Memory.Renamed.throwIfNullInstructionResult

/-- Renaming keeps scalars, so a zero guard decides alike. -/
private theorem Memory.Renamed.zeroGuardInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (guard : ZeroGuard)
    (width : Nat) (signed : Bool) (stack : List Value)
    (observable : SuccessOrThrow (zeroGuardInstruction guard width signed stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (zeroGuardInstruction guard width signed stack source)
      (zeroGuardInstruction guard width signed (stack.map (indices.value mapping)) target) := by
  unfold CIL.Safety.zeroGuardInstruction at observable ⊢
  split at observable
  all_goals try simp only [List.map, LocalIndexMap.value]
  all_goals repeat first
    | exact .error _
    | exact .ok ⟨related, rfl⟩
    | cases observable
    | split
#print axioms Memory.Renamed.zeroGuardInstructionResult

/-- Renaming keeps scalars, so a comparison guard decides alike. -/
private theorem Memory.Renamed.comparisonGuardInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (guard : ComparisonGuard)
    (width : Nat) (signed : Bool) (stack : List Value)
    (observable : SuccessOrThrow (comparisonGuardInstruction guard width signed stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (comparisonGuardInstruction guard width signed stack source)
      (comparisonGuardInstruction guard width signed (stack.map (indices.value mapping))
        target) := by
  unfold CIL.Safety.comparisonGuardInstruction at observable ⊢
  split at observable
  all_goals try simp only [List.map, LocalIndexMap.value]
  all_goals repeat first
    | exact .error _
    | exact .ok ⟨related, rfl⟩
    | cases observable
    | split
#print axioms Memory.Renamed.comparisonGuardInstructionResult
/-- Copying or initializing bytes commutes with allocation renaming, including the overlap
    check on two bounded references. -/
theorem Memory.Renamed.blockBytesResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (copy : Bool) (alignment : Nat)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      ((if copy then copyBlockBytes else initBlockBytes) alignment stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      ((if copy then copyBlockBytes else initBlockBytes) alignment stack source)
      ((if copy then copyBlockBytes else initBlockBytes) alignment
        (stack.map (indices.value mapping)) target) := by
  cases copy <;> simp only [Bool.false_eq_true, ↓reduceIte, copyBlockBytes, initBlockBytes]
    at observable ⊢
  all_goals split at observable
  all_goals try solve | cases observable
  all_goals simp only [List.map_cons, LocalIndexMap.value]
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals have imageEquality : ∀ left right, left < mapping.sourceLimit →
      right < mapping.sourceLimit → (mapping.image left = mapping.image right ↔ left = right) :=
    fun left right leftBound rightBound =>
      ⟨mapping.injective left right leftBound rightBound, congrArg mapping.image⟩
  all_goals repeat first
    | exact .ok ⟨related, rfl⟩
    | exact .error _
    | (apply (mapping.referenceAt _).bindWithSuccess
       intro first second sourceStep same
       have addressBound := referenceAt_below (by assumption) sourceStep
       subst second)
    | (apply (related.checkedRead _ (by assumption) _ _ _ _).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (related.checkedAccess _ (by assumption) _ _ _ _ _).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (related.checkedWrite _ (by assumption) _ _ _ _).bindWithSuccess
       intro first second sourceStep memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | dsimp +instances only [AllocationRenaming.reference]
    | simp only [mapping.isNull, imageEquality]
    | (split <;> try simp only [*, mapping.isNull, AllocationRenaming.managedReference,
        Bind.bind, Except.bind])
#print axioms Memory.Renamed.blockBytesResult

/-- Ordinary memory effects transport independently of the whole-span dispatch families. -/
private theorem Memory.Renamed.otherMemoryInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (operation : CIL.MemoryOp)
    (formed : source.WellFormed)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (otherMemoryInstruction operation stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (otherMemoryInstruction operation stack source)
      (otherMemoryInstruction operation (stack.map (indices.value mapping)) target) := by
  unfold otherMemoryInstruction at observable ⊢
  split at observable
  all_goals first
    | exact related.blockBytesResult true _ _ bounds observable
    | exact related.blockBytesResult false _ _ bounds observable
    | skip
  all_goals try simp only [List.map_cons, LocalIndexMap.value]
  all_goals try dsimp +instances only [AllocationRenaming.arrayView, AllocationRenaming.spanView]
  all_goals try solve | repeat first | contradiction | cases observable | split at observable
  all_goals clear observable
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals have imageEquality : ∀ left right, left < mapping.sourceLimit →
      right < mapping.sourceLimit → (mapping.image left = mapping.image right ↔ left = right) :=
    fun left right leftBound rightBound =>
      ⟨mapping.injective left right leftBound rightBound, congrArg mapping.image⟩
  all_goals try solve
    | apply (related.checkedSpanValidate _ (by first | assumption | trivial)).bindWithSuccess
      intro first second sourceStep same
      subst second
      repeat first
        | exact .ok ⟨by assumption, rfl⟩
        | exact .error _
        | (apply (related.loadTransfer _ (by assumption) _).bindWithSuccess
           intro first second sourceStep same
           subst second)
        | (apply (related.storeTransfer _ (by assumption) _ _).bindWithSuccess
           intro first second sourceStep memoryRelated)
        | (split <;> try simp only [*, AllocationRenaming.managedReference, Bind.bind, Except.bind])
  all_goals repeat first
    | exact .ok ⟨related, rfl⟩
    | exact .error _
    | (apply ((related.spanFill _ (by assumption) _).checkedAt _ _).bindWithSuccess
       intro first second sourceStep memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | (apply (related.referenceDifference _ _ (by assumption) (by assumption)).bindWithSuccess
       intro first second sourceStep same
       subst second
       exact .ok ⟨related, rfl⟩)
    | (apply (related.formValue _ (by assumption)).bindWithSuccess
       intro first second sourceStep same
       subst second
       first | (split <;> push_renamed related) | push_renamed related)
    | (apply (related.storeValue _ (by assumption) _).bindWithSuccess
       intro first second sourceStep memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | (apply (related.loadValue _ (by assumption) _ _).bindWithSuccess
       intro first second sourceStep same
       subst second
       exact .ok ⟨related, rfl⟩)
    | (apply (mapping.bitcastValue _ _ _).bindWithSuccess
       intro first second sourceStep same
       subst second
       exact .ok ⟨related, rfl⟩)
    | (apply ((related.spanSlice _ (by assumption) _ _).checkedAt _ _).bindWithSuccess
       intro first second sourceStep same
       subst second
       exact .ok ⟨related, rfl⟩)
    | (apply ((related.spanElement _ (by assumption) _).checkedAt _ _).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (mapping.referenceAt _).bindWithSuccess
       intro first second sourceStep same
       have addressBound := referenceAt_below (by assumption) sourceStep
       subst second)
    | (apply (related.checkedAdd _ (by assumption) _ _ _ _).bindWithSuccess
       intro first second sourceStep same
       subst second
       exact .ok ⟨related, rfl⟩)
    | (apply (related.checkedRead _ (by assumption) _ _ _ _).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (related.checkedAccess _ (by assumption) _ _ _ _ _).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (related.checkedWrite _ (by assumption) _ _ _ _).bindWithSuccess
       intro first second sourceStep memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
    | (apply (related.checkedSpan _ (by assumption) _ _).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (related.checkedArray _ (by assumption) _ _).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (related.arrayElement _ (by assumption) _ _).bindWithSuccess
       intro first second sourceStep same
       have addressBound : first.allocation < mapping.sourceLimit := by
         rw [related.sourceLimit]
         exact (checkedArrayElement_valid _ _ _ _ _ sourceStep).below formed
       subst second)
    | dsimp +instances only [AllocationRenaming.reference]
    | simp only [mapping.isNull, imageEquality]
    | (split <;> try simp only [*, mapping.isNull, AllocationRenaming.managedReference,
        Bind.bind, Except.bind])
#print axioms Memory.Renamed.otherMemoryInstructionResult

/-- View observations preserve reference provenance under allocation renaming. -/
private theorem Memory.Renamed.viewObservationInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (observation : CIL.ViewObservation)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (viewObservationInstruction observation stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (viewObservationInstruction observation stack source)
      (viewObservationInstruction observation (stack.map (indices.value mapping)) target) := by
  unfold viewObservationInstruction at observable ⊢
  split at observable
  all_goals try simp only [List.map_cons, LocalIndexMap.value]
  all_goals try dsimp only [AllocationRenaming.arrayView, AllocationRenaming.spanView]
  all_goals try solve | repeat first | contradiction | cases observable | split at observable
  all_goals clear observable
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals repeat first
    | push_renamed related
    | exact .error _
    | (apply (related.checkedSpanValidate _ (by assumption)).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (related.checkedArray _ (by assumption) _ _).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (related.formValue _ (by first | assumption | trivial)).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | simp only [mapping.isNull]
    | (split <;> try simp only [*, Bool.false_eq_true, Bool.true_eq, ite_false, ite_true,
        AllocationRenaming.managedReference, Bind.bind, Except.bind])
  all_goals try simp_all [CIL.Safety.formValue, Pure.pure, Except.pure, Bind.bind, Except.bind]
  all_goals subst_vars
  all_goals try solve | split <;> push_renamed related
  all_goals
    apply (related.formValue _ (by assumption)).bindWithSuccess
    intro first second sourceStep same
    subst second
    split <;> push_renamed related
#print axioms Memory.Renamed.viewObservationInstructionResult

/-- Byte reordering cannot introduce a fault containing allocation identities. -/
private theorem AllocationRenaming.endianValue (mapping : AllocationRenaming)
    (width : Nat) (signed bigEndian : Bool) (value : CIL.Value) :
    ResultRenamed mapping Eq (endianValue width signed bigEndian value)
      (endianValue width signed bigEndian value) := by
  unfold CIL.Safety.endianValue
  split <;> first | exact .ok rfl | exact .error _
#print axioms AllocationRenaming.endianValue

/-- Fixed-width endian transfers preserve checked reads and writes under allocation renaming. -/
private theorem Memory.Renamed.binaryTransferInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target)
    (width : Nat) (signed bigEndian read trying : Bool)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (binaryTransferInstruction width signed bigEndian read trying stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (binaryTransferInstruction width signed bigEndian read trying stack source)
      (binaryTransferInstruction width signed bigEndian read trying
        (stack.map (indices.value mapping)) target) := by
  unfold binaryTransferInstruction at observable ⊢
  split at observable
  all_goals try simp only [List.map_cons, LocalIndexMap.value]
  all_goals try dsimp only [AllocationRenaming.spanView]
  all_goals try solve | repeat first | contradiction | cases observable | split at observable
  all_goals clear observable
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals repeat first
    | exact .ok ⟨by assumption, rfl⟩
    | exact .error _
    | (apply (related.checkedSpanValidate _ (by assumption)).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (related.loadTransfer _ (by assumption) _).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (related.storeTransfer _ (by assumption) _ _).bindWithSuccess
       intro first second sourceStep memoryRelated)
    | (apply (mapping.endianValue _ _ _ _).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (split <;> try simp only [*, Bool.false_eq_true, Bool.true_eq, ite_false, ite_true,
        AllocationRenaming.managedReference, Bind.bind, Except.bind])
#print axioms Memory.Renamed.binaryTransferInstructionResult

/-- A single-reference view preserves its allocation identity under renaming. -/
private theorem Memory.Renamed.singleSpanInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (width : Nat) (writable : Bool)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (singleSpanInstruction width writable stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (singleSpanInstruction width writable stack source)
      (singleSpanInstruction width writable (stack.map (indices.value mapping)) target) := by
  unfold singleSpanInstruction at observable ⊢
  split at observable
  all_goals try simp only [List.map_cons, LocalIndexMap.value]
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals repeat first
    | exact .ok ⟨related, rfl⟩
    | exact .error _
    | (apply (related.checkedSpanValidate _ (by assumption) width).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (split <;> try simp only [*, Bind.bind, Except.bind])
  all_goals repeat first | contradiction | cases observable | split at observable
#print axioms Memory.Renamed.singleSpanInstructionResult

/-- Aligned pointer transfers preserve allocation-relative accesses and typed values. -/
private theorem Memory.Renamed.pointerTransferInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (kind : CIL.TransferKind)
    (alignment : Nat) (store : Bool) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (pointerTransferInstruction kind alignment store stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (pointerTransferInstruction kind alignment store stack source)
      (pointerTransferInstruction kind alignment store (stack.map (indices.value mapping))
        target) := by
  unfold pointerTransferInstruction at observable ⊢
  split at observable
  all_goals try simp only [List.map_cons, LocalIndexMap.value]
  all_goals try solve | repeat first | contradiction | cases observable | split at observable
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals repeat first
    | exact .ok ⟨related, rfl⟩
    | exact .error _
    | (apply (mapping.referenceAt _).bindWithSuccess
       intro first second sourceStep same
       have addressBound := referenceAt_below (by assumption) sourceStep
       subst second)
    | (apply (related.checkedAccess _ (by assumption) _ _ _ _ _).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (related.loadTransfer _ (by assumption) _).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | (apply (related.storeTransfer _ (by assumption) _ _).bindWithSuccess
       intro first second sourceStep memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
#print axioms Memory.Renamed.pointerTransferInstructionResult

/-- A successful displacement stays in the allocation it started from. -/
private theorem displaceReference_below {limit : Nat} {memory : Memory}
    {reference moved : ManagedReference} {size : Nat} {displacement : Int}
    (bound : reference.Below limit)
    (success : displaceReference memory reference size displacement = .ok moved) :
    moved.Below limit := by
  cases reference with
  | null => cases success
  | address address =>
    simp only [displaceReference, referenceAt, Bind.bind, Except.bind, Pure.pure,
      Except.pure] at success
    split at success
    · cases success
    · rename_i result added
      cases success
      have provenance := add_preserves_provenance _ _ _ _ _ (checkedAt_ok added)
      simp only [ManagedReference.Below] at bound ⊢
      exact provenance ▸ bound
#print axioms displaceReference_below

/-- Unsafe vector transfers preserve their outcomes when allocation identities are renamed. -/
private theorem Memory.Renamed.vectorUnsafeInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target)
    (width : CIL.UnsafeVectorWidth) (elementSize : Nat) (store offset : Bool)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (vectorUnsafeInstruction width elementSize store offset stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (vectorUnsafeInstruction width elementSize store offset stack source)
      (vectorUnsafeInstruction width elementSize store offset
        (stack.map (indices.value mapping)) target) := by
  unfold vectorUnsafeInstruction at observable ⊢
  split at observable
  all_goals try simp only [List.map_cons, LocalIndexMap.value]
  all_goals try solve | repeat first | contradiction | cases observable | split at observable
  all_goals clear observable
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals repeat first
    | exact .ok ⟨related, rfl⟩
    | exact .error _
    | (apply (related.displaceReference _ (by assumption) _ _).bindWithSuccess
       intro first second sourceStep same
       have movedBound := displaceReference_below (by assumption) sourceStep
       subst second)
    | (apply (related.loadValue _ (by assumption) _ _).bind
       intro first second same
       subst second
       exact .ok ⟨related, rfl⟩)
    | (apply (related.storeValue _ (by assumption) _).bind
       intro first second memoryRelated
       exact .ok ⟨memoryRelated, rfl⟩)
#print axioms Memory.Renamed.vectorUnsafeInstructionResult

/-- A static span keeps the allocation identity of its base under renaming. -/
private theorem Memory.Renamed.staticSpanInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (operation : CIL.MemoryOp)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (staticSpanInstruction operation stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (staticSpanInstruction operation stack source)
      (staticSpanInstruction operation (stack.map (indices.value mapping)) target) := by
  unfold staticSpanInstruction at observable ⊢
  split at observable
  all_goals try simp only [List.map_cons, LocalIndexMap.value,
    AllocationRenaming.managedReference]
  all_goals simp only [List.mem_cons, forall_eq_or_imp, Value.Below,
    ManagedReference.Below] at bounds
  all_goals repeat' rcases bounds with ⟨_, bounds⟩
  all_goals repeat first
    | exact .ok ⟨related, rfl⟩
    | exact .error _
    | (apply ((related.liveAllocation _ (by assumption)).checkedAt _ _).bindWithSuccess
       intro first second sourceStep descriptors
       rw [← descriptors.layout, ← descriptors.kind.immutable]
       try (unfold staticSpanAligned; rw [← descriptors.layout]))
    | (apply (related.formValue _ (by assumption)).bindWithSuccess
       intro first second sourceStep same
       subst second)
    | dsimp +instances only [AllocationRenaming.reference]
    | (split <;> try simp only [*, Bind.bind, Except.bind])
  all_goals repeat first
    | contradiction
    | cases observable
    | split at observable
    | simp only [SuccessOrThrow] at observable
#print axioms Memory.Renamed.staticSpanInstructionResult

/-- A memory instruction's successful effect is preserved on the corresponding allocations. -/
theorem Memory.Renamed.memoryInstructionResult {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (operation : CIL.MemoryOp)
    (formed : source.WellFormed)
    (stack : List Value) (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (memoryInstruction operation stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (memoryInstruction operation stack source)
      (memoryInstruction operation (stack.map (indices.value mapping)) target) := by
  unfold CIL.Safety.memoryInstruction at observable ⊢
  rw [indices.unspecifiedOperands mapping]
  split at observable
  · cases observable
  · rename_i observed
    simp only [observed, Bool.false_eq_true, ite_false]
    -- Each arm is routed by the helper it calls, so arm order does not matter.
    split at observable <;> first
      | with_reducible exact related.referenceAddInstructionResult _ _ _ bounds observable
      | with_reducible exact related.pointerTransferInstructionResult _ _ _ _ bounds observable
      | with_reducible exact related.vectorUnsafeInstructionResult _ _ _ _ _ bounds observable
      | with_reducible exact related.binaryTransferInstructionResult _ _ _ _ _ _ bounds observable
      | with_reducible exact related.singleSpanInstructionResult _ _ _ bounds observable
      | with_reducible exact related.viewObservationInstructionResult _ _ bounds observable
      | with_reducible exact related.spanCopyInstructionResult _ _ _ bounds observable
      | with_reducible exact related.spanEqualInstructionResult _ _ bounds observable
      | with_reducible exact related.spanFillInstructionResult _ _ _ bounds observable
      | with_reducible exact related.spanIndexOfAnyExceptInstructionResult _ bounds observable
      | with_reducible exact related.arrayFillInstructionResult formed _ _ _ bounds observable
      | with_reducible exact related.wideArithmeticInstructionResult _ _ bounds observable
      | with_reducible exact related.staticSpanInstructionResult _ _ bounds observable
      | with_reducible exact related.throwIfNullInstructionResult _ observable
      | with_reducible exact related.zeroGuardInstructionResult _ _ _ _ observable
      | with_reducible exact related.comparisonGuardInstructionResult _ _ _ _ observable
      | with_reducible exact related.otherMemoryInstructionResult _ formed _ bounds observable

#print axioms Memory.Renamed.memoryInstructionResult

end CIL.Safety
