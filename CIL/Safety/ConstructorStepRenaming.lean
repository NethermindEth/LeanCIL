import CIL.Safety.BoundaryStepRenaming
import CIL.Safety.StepTransport
import CIL.Safety.CheckedValueRenaming
import CIL.Safety.CheckedReferenceBounds
import CIL.Safety.ValueMemoryRenaming
import CIL.Safety.FrameHomeRenaming
import CIL.Safety.LocalStoreRenaming
import CIL.Safety.AllocatingStepRenaming

/-!+# Constructions under allocation renaming

A construction's storage, a caller-owned temporary or a fresh instance, extends the current
correspondence before the child invocation, and both initial argument lists refer to the same
mapped older allocations.
-/

namespace CIL.Safety

-- Stack lists are renamed by the local map of the frame that holds them.
variable {indices : LocalIndexMap}

/-- A failed checked prefix reports the corresponding fault before any allocation occurs. -/
private theorem renamed_failure {mapping : AllocationRenaming} {relation : α → β → Prop}
    {fault : ExecutionFault} {target : ExecutionResult β}
    (related : ResultRenamed mapping relation (.error fault) target) :
    target = .error (mapping.fault fault) := by cases related; rfl
#print axioms renamed_failure

/-- A value-type construction reserves corresponding initialized storage owned by the caller. -/
theorem Memory.Renamed.constructAggregate {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (callee argc : Nat) (size : Fin (2 ^ 64)) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (CIL.Safety.constructAggregate callee argc size sourceFrame stack source)
        (CIL.Safety.constructAggregate callee argc size targetFrame
          (stack.map (indices.value mapping))
          target) := by
  unfold CIL.Safety.constructAggregate
  simp only [List.length_map, ← List.map_take, ← List.map_drop, ← List.map_reverse]
  split
  · exact ⟨mapping, .refl mapping, .error _⟩
  · have checks := frames.callArguments related (stack.take argc).reverse (by
      intro value member
      exact bounds value (List.mem_of_mem_take (List.mem_reverse.mp member)))
    cases checked :
        (stack.take argc).reverse.mapM (CIL.Safety.callArgument sourceFrame source) with
    | error fault =>
      rw [checked] at checks
      rw [renamed_failure checks]
      exact ⟨mapping, .refl mapping, .error fault⟩
    | ok operands =>
      have operandBounds : ∀ value ∈ operands, value.Below mapping.sourceLimit := by
        intro value member
        rw [related.sourceLimit]
        exact (callArguments_valid checked value member).below sourceFormed
      rw [checked] at checks
      obtain ⟨targetOperands, targetChecked, rfl⟩ := checks.success
      obtain ⟨sourceHome, targetHome, sourceMade, targetMade, homes⟩ :=
        related.allocateHome sourceFormed targetFormed staticBounds sourceFrame.activation
          targetFrame.activation size 1 frames.activation frames.labels size.isLt (by decide)
      have freshBound : source.nextIdentity < mapping.allocate.sourceLimit := by
        rw [← related.sourceLimit]
        exact Nat.lt_succ_self _
      have freshImage : mapping.allocate.image source.nextIdentity = target.nextIdentity := by
        rw [← related.sourceLimit, mapping.allocate_fresh, related.targetLimit]
      have owned := (frames.extend mapping.allocate_extends (fun _ _ scope => scope)).addOwned
        source.nextIdentity freshBound 0
      simp only [Nat.add_zero, freshImage] at owned
      have stored := homes.storeLocal (indices := .nil)
        (.bytes (.aggregate size) ⟨source.nextIdentity, 0⟩)
        (.scalar (.aggregate (List.replicate size 0))) freshBound (by trivial)
      simp only [AllocationRenaming.localSlot, LocalIndexMap.value,
        AllocationRenaming.reference, freshImage] at stored
      refine ⟨mapping.allocate, mapping.allocate_extends, ?_⟩
      simp only [targetChecked, sourceMade, targetMade, Bind.bind, Except.bind]
      apply stored.bind
      intro sourceResult targetResult results
      rcases sourceResult with ⟨sourceSlot, sourceStored⟩
      rcases targetResult with ⟨targetSlot, targetStored⟩
      have memories := results.2
      have operandsSame := mapping.allocate_extends.values operands operandBounds
      have restSame := indices.values_extends mapping.allocate_extends (stack.drop argc) (by
        intro value member
        exact bounds value (List.mem_of_mem_drop member))
      rw [← operandsSame, ← restSame]
      simpa only [List.map_cons, AllocationRenaming.value, LocalIndexMap.value,
        AllocationRenaming.managedReference, AllocationRenaming.reference, freshImage,
        Pure.pure, Except.pure] using
        ResultRenamed.ok (FrameAction.Renamed.construct (callee := callee)
          (arguments := .reference (.address ⟨source.nextIdentity, 0⟩) :: operands)
          (rest := stack.drop argc) (temporary := ⟨source.nextIdentity, 0⟩)
          (kind := .aggregate size) memories owned freshBound)
#print axioms Memory.Renamed.constructAggregate

/-- A holder construction reserves the corresponding typed field in each temporary. -/
theorem Memory.Renamed.constructHolder {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (callee argc : Nat) (size : Fin (2 ^ 64)) (field : SpanField) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (CIL.Safety.constructHolder callee argc size field sourceFrame stack source)
        (CIL.Safety.constructHolder callee argc size field targetFrame
          (stack.map (indices.value mapping))
          target) := by
  unfold CIL.Safety.constructHolder
  simp only [List.length_map, ← List.map_take, ← List.map_drop, ← List.map_reverse]
  split
  · exact ⟨mapping, .refl mapping, .error _⟩
  · rename_i fits
    have within : field.offset + spanFieldSize ≤ size.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at fits
      exact Nat.le_of_not_lt fits.1
    have checks := frames.callArguments related (stack.take argc).reverse (by
      intro value member
      exact bounds value (List.mem_of_mem_take (List.mem_reverse.mp member)))
    cases checked :
        (stack.take argc).reverse.mapM (CIL.Safety.callArgument sourceFrame source) with
    | error fault =>
      rw [checked] at checks
      rw [renamed_failure checks]
      exact ⟨mapping, .refl mapping, .error fault⟩
    | ok operands =>
      have operandBounds : ∀ value ∈ operands, value.Below mapping.sourceLimit := by
        intro value member
        rw [related.sourceLimit]
        exact (callArguments_valid checked value member).below sourceFormed
      rw [checked] at checks
      obtain ⟨targetOperands, targetChecked, rfl⟩ := checks.success
      obtain ⟨sourceHome, targetHome, sourceMade, targetMade, homes⟩ :=
        related.allocateHome sourceFormed targetFormed staticBounds sourceFrame.activation
          targetFrame.activation size 1 frames.activation frames.labels size.isLt (by decide)
          [(field.offset, spanFieldSize)] (by
            intro slot member
            obtain rfl := List.mem_singleton.mp member
            exact ⟨show 0 < spanFieldSize by decide, within⟩)
      have freshBound : source.nextIdentity < mapping.allocate.sourceLimit := by
        rw [← related.sourceLimit]
        exact Nat.lt_succ_self _
      have freshImage : mapping.allocate.image source.nextIdentity = target.nextIdentity := by
        rw [← related.sourceLimit, mapping.allocate_fresh, related.targetLimit]
      have owned := (frames.extend mapping.allocate_extends (fun _ _ scope => scope)).addOwned
        source.nextIdentity freshBound 0
      simp only [Nat.add_zero, freshImage] at owned
      have memories := homes.initStructHome (home := ⟨source.nextIdentity, 0⟩)
        freshBound size [field] true
      simp only [AllocationRenaming.reference, freshImage] at memories
      refine ⟨mapping.allocate, mapping.allocate_extends, ?_⟩
      simp only [targetChecked, sourceMade, targetMade, Bind.bind, Except.bind]
      have operandsSame := mapping.allocate_extends.values operands operandBounds
      have restSame := indices.values_extends mapping.allocate_extends (stack.drop argc) (by
        intro value member
        exact bounds value (List.mem_of_mem_drop member))
      rw [← operandsSame, ← restSame]
      simpa only [List.map_cons, AllocationRenaming.value, LocalIndexMap.value,
        AllocationRenaming.managedReference, AllocationRenaming.reference, freshImage,
        Pure.pure, Except.pure] using
        ResultRenamed.ok (FrameAction.Renamed.construct (callee := callee)
          (arguments := .reference (.address ⟨source.nextIdentity, 0⟩) :: operands)
          (rest := stack.drop argc) (temporary := ⟨source.nextIdentity, 0⟩)
          (kind := .structWithSpans size [field]) memories owned freshBound)
#print axioms Memory.Renamed.constructHolder

/-- Related bodies construct with the same link or runtime model and retain earlier mappings. -/
theorem Memory.Renamed.stepNewobj {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory} {sourceFrame targetFrame : Frame}
    (related : Memory.Renamed mapping scopes source target)
    (frames : Frame.Renamed indices mapping scopes sourceFrame targetFrame)
    (sourceFormed : source.WellFormed) (targetFormed : target.WellFormed)
    (staticBounds : ∀ binding ∈ source.staticBindings,
      binding.2.allocation < mapping.sourceLimit)
    (sourceBody targetBody : CIL.Method) (constructor : CIL.Extraction.MethodRef) (pc : Nat)
    (metadata : StepMetadata sourceBody targetBody) (arguments stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow
      (step sourceBody (.newobj constructor) pc arguments sourceFrame stack source)) :
    ∃ later, mapping.Extends later ∧
      ResultRenamed later (FrameAction.Renamed indices later scopes)
        (step sourceBody (.newobj constructor) pc arguments sourceFrame stack source)
        (step targetBody (.newobj constructor) pc (arguments.map mapping.value) targetFrame
          (stack.map (indices.value mapping)) target) := by
  unfold step at observable ⊢
  simp only [indices.unspecifiedOperands mapping, metadata.linkAt pc] at observable ⊢
  by_cases guard : unspecifiedOperands (observerCount (.newobj constructor)) stack = true
  · simp only [guard, ite_true, SuccessOrThrow] at observable
  · simp only [guard, Bool.false_eq_true, ite_false] at observable ⊢
    unfold newobjStep at observable ⊢
    generalize sourceBody.linkAt pc = link at observable ⊢
    rcases link with _ | link
    · dsimp only at observable ⊢
      rw [metadata.environment]
      cases found : CIL.Extraction.runtimeModel sourceBody.environment .newobj constructor with
      | none => exact ⟨mapping, .refl _, .error _⟩
      | some model =>
        rw [found] at observable
        exact runtimeModel_stepRenamed found related frames sourceFormed targetFormed staticBounds
          sourceBody targetBody metadata pc stack bounds observable
    cases link <;> try exact ⟨mapping, .refl mapping, .error _⟩
    · exact related.constructAggregate frames sourceFormed targetFormed staticBounds _ _ _ stack
        bounds
    · exact related.constructHolder frames sourceFormed targetFormed staticBounds _ _ _ _ stack
        bounds
    · exact related.constructObject frames sourceFormed targetFormed staticBounds _ _ _ _ _ stack
        bounds observable

#print axioms Memory.Renamed.stepNewobj

end CIL.Safety
