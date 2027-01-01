import CIL.Safety.ExecutionTrace
import CIL.Safety.OperandSteps
import CIL.Safety.StepFlow
import CIL.Safety.OutcomeTrace
import CIL.Safety.FrameSetupLemmas
import CIL.Safety.StaticMemoryLemmas
import CIL.Safety.StackAllocationLemmas
import CIL.Safety.ArrayAllocationLemmas
import CIL.Safety.ArrayResultLemmas
import CIL.Safety.ArrayPoolEffects
import CIL.Safety.ObjectAllocationLemmas
import CIL.Safety.SpanConstructionLemmas
import CIL.Safety.CollectionEffects
import CIL.Safety.StringLemmas

/-!
# What one checked step may change

`step_contract` classifies every successful checked step by its effect on memory and frame
(`StepEffect`) and shows that it pushes only values valid in the resulting memory. The
memory-preservation lemmas below, from `step_preserves_wellFormed` up to
`invoke_preserves_wellFormed`, are all derived from this one dispatcher proof, so a new
instruction needs a contract here before anything above it can be proved.
-/

namespace CIL.Safety

/-- The memory a step leaves behind, whatever it asks the driver to do next. -/
def FrameAction.memory : FrameAction → Memory
  | .next _ _ _ m | .call _ _ _ m | .tailCall _ _ m
  | .construct _ _ _ _ _ _ m | .returned _ m | .raise _ _ _ m => m

/-- Calls and returns keep the current frame until the run dispatcher acts;
    ordinary steps and constructor allocation supply their updated frame. -/
def FrameAction.frameAfter (action : FrameAction) (current : Frame) : Frame :=
  match action with
  | .next _ _ frame _ | .construct _ _ _ frame _ _ _ | .raise _ _ frame _ => frame
  | .call _ _ _ _ | .tailCall _ _ _ | .returned _ _ => current

/-- The runtime type of the closed class a list constructor creates, with no bases. -/
def modelCreatedType : CIL.RuntimeModel → Option RuntimeType
  | .list (.create _) owner _ => some ⟨owner, []⟩
  | _ => none

/-- The runtime type of a linked object, a runtime model allocation, a reference array
    or a fresh string created by the instruction at `pc`. -/
def objectSiteType (body : CIL.Method) (pc : Nat) : CIL.Instruction → Option RuntimeType
  | .newobj constructor => match body.linkAt pc with
    | some (.object _ bases _ _) => some ⟨constructor.owner, bases⟩
    | none =>
      (CIL.Extraction.runtimeModel body.environment .newobj constructor).bind modelCreatedType
    | _ => none
  | .call method _ => match body.linkAt pc with
    | none => (CIL.Extraction.runtimeModel body.environment .call method).bind modelCreatedType
    | some _ => none
  | .callvirt method => match body.linkAt pc with
    | none =>
      (CIL.Extraction.runtimeModel body.environment .callvirt method).bind modelCreatedType
    | some _ => none
  | .newarr element => match body.elementShape element with
    | .reference element => some (referenceArrayType element)
    | _ => none
  | .newString => some stringType
  | _ => none

/-- An unlinked `newobj` creates the instance its runtime model creates. -/
theorem objectSiteType_newobj {body : CIL.Method} {pc : Nat}
    {constructor : CIL.Extraction.MethodRef} (unlinked : body.linkAt pc = none) :
    ∀ found type, CIL.Extraction.runtimeModel body.environment .newobj constructor = some found →
      modelCreatedType found = some type →
      objectSiteType body pc (.newobj constructor) = some type := by
  intro found type modelled made
  simp only [objectSiteType, unlinked, modelled, Option.bind_some, made]

#print axioms objectSiteType_newobj

/-- An unlinked `call` creates the instance its runtime model creates. -/
theorem objectSiteType_call {body : CIL.Method} {pc : Nat} {method : CIL.Extraction.MethodRef}
    {prefixes : CIL.CallPrefixes} (unlinked : body.linkAt pc = none) :
    ∀ found type, CIL.Extraction.runtimeModel body.environment .call method = some found →
      modelCreatedType found = some type →
      objectSiteType body pc (.call method prefixes) = some type := by
  intro found type modelled made
  simp only [objectSiteType, unlinked, modelled, Option.bind_some, made]

#print axioms objectSiteType_call

/-- An unlinked `callvirt` creates the instance its runtime model creates. -/
theorem objectSiteType_callvirt {body : CIL.Method} {pc : Nat}
    {method : CIL.Extraction.MethodRef} (unlinked : body.linkAt pc = none) :
    ∀ found type, CIL.Extraction.runtimeModel body.environment .callvirt method = some found →
      modelCreatedType found = some type →
      objectSiteType body pc (.callvirt method) = some type := by
  intro found type modelled made
  simp only [objectSiteType, unlinked, modelled, Option.bind_some, made]

#print axioms objectSiteType_callvirt

/-- A step's memory and frame changes, with successful primitive operations as evidence.
    Value-stack validity is independent of this effect classification.
    Only the `operation` executed at `site` may create an instance.
    It has the type `objectSiteType` gives it there, or it is a string from a string constructor.
-/
inductive StepEffect (body : CIL.Method) (site : Nat) (operation : CIL.Instruction) (frame : Frame)
    (m : Memory) :
    Frame → Memory → Prop where
  | arrayAllocation {view result} (effect : ArrayAllocationEffect m view result) :
      StepEffect body site operation frame m frame result
  /-- A fresh array and the checked write that copies a span's bytes into its payload. -/
  | arrayCopy {view allocated result} (effect : ArrayAllocationEffect m view allocated)
      (copied : InstructionEffect allocated result) :
      StepEffect body site operation frame m frame result
  | pool {result} (effect : PoolEffect m result) :
      StepEffect body site operation frame m frame result
  | objectAllocation {type object result} (effect : ObjectAllocationEffect m type object result)
      (created : objectSiteType body site operation = some type ∨ type = stringType) :
      StepEffect body site operation frame m frame result
  | stackAllocation {reference final result}
      (effect : StackAllocationEffect m frame reference final result) :
      StepEffect body site operation frame m final result
  | memory {result} (effect : StaticInstructionEffect body m result) :
      StepEffect body site operation frame m frame result
  | store {index slot final value result}
      (found : frame.locals[index]? = some slot)
      (stored : storeLocal m slot value = .ok (final, result)) :
      StepEffect body site operation frame m { frame with locals := frame.locals.set index final }
        result
  | valueHome {home result r width value}
      (allocated : allocateHome m frame.activation width = .ok (r, home))
      (stored : storeValue home (.address r) value = .ok result) :
      StepEffect body site operation frame m { frame with owned := r.allocation :: frame.owned }
        result
  | localHome {home result r width slot final value}
      (allocated : allocateHome m frame.activation width = .ok (r, home))
      (stored : storeLocal home slot value = .ok (final, result)) :
      StepEffect body site operation frame m { frame with owned := r.allocation :: frame.owned }
        result
  | holderHome {home r width} {field : SpanField}
      (allocated : allocateHome m frame.activation width 1 [(field.offset, spanFieldSize)] =
        .ok (r, home)) :
      StepEffect body site operation frame m { frame with owned := r.allocation :: frame.owned }
        (initStructHome home r width [field] true)
  /-- Leaving a protected range or finally handler changes only the pending resumptions. -/
  | resume {resumptions : List (Nat × Resumption)} :
      StepEffect body site operation frame m { frame with resumptions } m
  /-- A collection model replaces the contents of an instance that already holds some. -/
  | collection {id previous state} (held : m.collections id = some previous) :
      StepEffect body site operation frame m frame (setCollection m id state)
  /-- A collection constructor creates its instance, of the type `objectSiteType` gives, and
      starts its contents. -/
  | collectionAllocation {type object allocated state}
      (effect : ObjectAllocationEffect m type object allocated)
      (created : objectSiteType body site operation = some type) :
      StepEffect body site operation frame m frame
        (setCollection allocated object.allocation state)

/-- A step keeps memory well formed when its frame's activation is issued, so every home it
    allocates carries an issued label. -/
theorem StepEffect.wellFormed {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame final : Frame}
    {m result : Memory} (effect : StepEffect body site operation frame m final result)
    (hm : m.WellFormed) (issued : frame.activation ≤ m.nextIdentity) : result.WellFormed := by
  cases effect with
  | arrayAllocation effect => exact effect.wellFormed hm
  | arrayCopy effect copied => exact copied.wellFormed (effect.wellFormed hm)
  | pool effect => exact effect.wellFormed hm
  | objectAllocation effect => exact effect.wellFormed hm
  | stackAllocation effect => exact effect.wellFormed hm issued
  | memory effect => exact effect.wellFormed hm
  | store _ stored => exact storeLocal_preserves_wellFormed _ _ _ _ _ hm stored
  | valueHome allocated stored =>
    exact storeValue_preserves_wellFormed _ _ _ _
      (allocateHome_preserves_wellFormed _ _ _ _ _ hm allocated issued) stored
  | localHome allocated stored =>
    exact storeLocal_preserves_wellFormed _ _ _ _ _
      (allocateHome_preserves_wellFormed _ _ _ _ _ hm allocated issued) stored
  | holderHome allocated =>
    exact initStructHome_wellFormed
      (allocateHome_preserves_wellFormed _ _ _ _ _ hm allocated issued)
  | resume => exact hm
  | collection held => exact setCollection_wellFormed hm (hm.collectionIssued held) _
  | collectionAllocation effect _ =>
    have ready := effect.wellFormed hm
    exact setCollection_wellFormed ready (effect.issued ready) _

/-- A step keeps the activation of the frame it continues with. -/
theorem StepEffect.activation {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame final : Frame} {m result : Memory}
    (effect : StepEffect body site operation frame m final result) :
    final.activation = frame.activation := by
  cases effect with
  | stackAllocation effect => exact effect.activation
  | _ => rfl
#print axioms StepEffect.activation

/-- A step that keeps its frame's owned list allocated no frame home, so it keeps memory well
    formed from any frame. -/
theorem StepEffect.wellFormed_of_owned {body : CIL.Method} {site : Nat}
    {operation : CIL.Instruction} {frame final : Frame} {m result : Memory}
    (effect : StepEffect body site operation frame m final result)
    (same : final.owned = frame.owned) (hm : m.WellFormed) : result.WellFormed := by
  cases effect with
  | arrayAllocation effect => exact effect.wellFormed hm
  | arrayCopy effect copied => exact copied.wellFormed (effect.wellFormed hm)
  | pool effect => exact effect.wellFormed hm
  | objectAllocation effect => exact effect.wellFormed hm
  | stackAllocation effect =>
    cases effect with
    | empty => exact hm
    | fresh => exact (List.cons_ne_self _ _ same).elim
  | memory effect => exact effect.wellFormed hm
  | store _ stored => exact storeLocal_preserves_wellFormed _ _ _ _ _ hm stored
  | valueHome | localHome | holderHome => exact (List.cons_ne_self _ _ same).elim
  | resume => exact hm
  | collection held => exact setCollection_wellFormed hm (hm.collectionIssued held) _
  | collectionAllocation effect _ =>
    have ready := effect.wellFormed hm
    exact setCollection_wellFormed ready (effect.issued ready) _
#print axioms StepEffect.wellFormed_of_owned

theorem StepEffect.allocations {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame final : Frame}
    {m result : Memory} (effect : StepEffect body site operation frame m final result) :
    AllocationExtension m result := by
  cases effect with
  | arrayAllocation effect => exact effect.allocations
  | arrayCopy effect copied => exact effect.allocations.trans copied.allocations
  | pool effect => exact effect.allocations
  | objectAllocation effect => exact effect.allocations
  | stackAllocation effect => exact effect.allocations
  | memory effect => exact effect.allocations
  | store _ stored => exact storeLocal_extends_allocations _ _ _ _ _ stored
  | valueHome allocated stored =>
    exact (allocateHome_fresh _ _ _ _ _ allocated).1.trans
      (storeValue_effect _ _ _ _ stored).allocations
  | localHome allocated stored =>
    exact (allocateHome_fresh _ _ _ _ _ allocated).1.trans
      (storeLocal_extends_allocations _ _ _ _ _ stored)
  | holderHome allocated =>
    exact (allocateHome_fresh _ _ _ _ _ allocated).1.trans (initStructHome_extension _ _ _ _ _)
  | resume => exact .refl _
  | collection _ => exact setCollection_extension _ _ _
  | collectionAllocation effect _ => exact effect.allocations.trans (setCollection_extension _ _ _)

/-- A value loaded from a local is valid in the memory it was loaded from. -/
theorem loadLocal_result_valid (m : Memory) (slot : LocalSlot) (value : Value)
    (h : loadLocal m slot = .ok value) : value.Valid m := by
  unfold loadLocal at h
  split at h <;> try exact (loadHolder_valid h).1
  all_goals try simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  all_goals
    repeat' first
      | rfl
      | exact True.intro
      | solve | cases ‹Opaque128Value› <;> rfl
      | solve | exact loadSnapshot_numeric (by assumption)
      | solve | apply formValue_result_valid; assumption
      | solve | apply formValue_readOnly_valid; assumption
      | solve | exact formObject_result_valid (by assumption)
      | solve | exact checkedAt_ok (by assumption)
      | cases h
      | split at h

/-- An argument load pushes a value valid in the memory it was read from, from its home or
    checked from the incoming arguments. -/
theorem loadArgument_result_valid (body : CIL.Method) (index : Nat) (args : List Value)
    (frame : Frame) (m : Memory) (value : Value)
    (h : loadArgument body index args frame m = .ok value) : value.Valid m := by
  unfold loadArgument at h
  split at h <;> try simp only [Bind.bind, Except.bind] at h
  all_goals repeat' first
    | solve | exact (checkedValue_valid _ _ _ h).2
    | solve | exact loadLocal_result_valid _ _ _ h
    | cases h
    | split at h
#print axioms loadArgument_result_valid

/-- A successful argument store writes its home's frame slot, as `stloc` of that slot does. -/
theorem storeArgument_stores {body : CIL.Method} {index : Nat} {value : Value} {frame : Frame}
    {m : Memory} {stored : Frame × Memory}
    (h : storeArgument body index value frame m = .ok stored) :
    ∃ slot home final, frame.locals[slot]? = some home ∧
      storeLocal m home value = .ok (final, stored.2) ∧
      stored.1 = { frame with locals := frame.locals.set slot final } := by
  unfold storeArgument at h
  split at h
  · rename_i slot _
    cases found : frame.locals[slot]? with
    | none => simp only [found] at h; cases h
    | some home =>
      simp only [found, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      cases written : storeLocal m home value with
      | error _ => simp only [written] at h; cases h
      | ok result =>
        simp only [written, Except.ok.injEq] at h
        subst h
        exact ⟨slot, home, result.1, found, by rw [written], rfl⟩
  · cases h
#print axioms storeArgument_stores

theorem localAddress_result_valid (m : Memory) (index : Nat) (slot : LocalSlot) (value : Value)
    (h : localAddress m index slot = .ok value) : value.Valid m := by
  cases slot with
  | root root => cases h
  | readOnlyRoot _ => cases h
  | opaque128 _ => cases h
  | span _ _ _ => cases h; trivial
  | array _ _ => cases h
  | methodPointer _ _ | methodTable _ _ | object _ => cases h
  | bytes _ r | structWithSpans _ _ r => exact formValue_result_valid m (.address r) value h

/-- An argument address is valid in the memory it was taken in, as its home's address is. -/
theorem addressArgument_result_valid (body : CIL.Method) (index : Nat) (frame : Frame)
    (m : Memory) (value : Value) (h : addressArgument body index frame m = .ok value) :
    value.Valid m := by
  unfold addressArgument at h
  split at h
  · split at h
    · exact localAddress_result_valid _ _ _ _ h
    · cases h
  · cases h
#print axioms addressArgument_result_valid

theorem ValuesValid.drop {m : Memory} {values : List Value}
    (valid : ValuesValid m values) (count : Nat) : ValuesValid m (values.drop count) :=
  fun _ member => valid _ (List.mem_of_mem_drop member)

theorem checkedValues_preserved (m result : Memory) (values checked : List Value)
    (hm : m.WellFormed) (ext : AllocationExtension m result)
    (h : values.mapM (checkedValue m) = .ok checked) : ValuesValid result checked :=
  (checkedValues_valid _ _ _ h).2.preserve hm ext

/-- A call argument is a checked value: valid in the memory it was read in, and never a home. -/
theorem callArgument_checked {frame : Frame} {m : Memory} {value result : Value}
    (h : callArgument frame m value = .ok result) : result.Valid m ∧ result.isHome = false := by
  unfold callArgument at h
  cases viewed : spanView frame m value with
  | error _ => simp [viewed, Bind.bind, Except.bind] at h
  | ok projected =>
    simp only [viewed, Bind.bind, Except.bind] at h
    exact ⟨(checkedValue_valid _ _ _ h).2, checkedValue_not_spanHome h⟩

#print axioms callArgument_checked

/-- A call's arguments, read from `frame`, are valid in the memory they were read in. -/
theorem callArguments_valid {frame : Frame} {m : Memory} {values checked : List Value}
    (h : values.mapM (callArgument frame m) = .ok checked) : ValuesValid m checked :=
  mapM_ok_forall (fun _ _ read => (callArgument_checked read).1) h

#print axioms callArguments_valid

/-- A call's arguments, read from `frame`, stay valid as memory only gains allocations. -/
theorem callArguments_preserved (m result : Memory) (frame : Frame) (values checked : List Value)
    (hm : m.WellFormed) (ext : AllocationExtension m result)
    (h : values.mapM (callArgument frame m) = .ok checked) : ValuesValid result checked :=
  (callArguments_valid h).preserve hm ext

#print axioms callArguments_preserved

/-- A call argument has unspecified bits exactly when the value it was read from has them; a
    home stands for a view, which has none. -/
theorem callArgument_hasUnspecified {frame : Frame} {m : Memory} {value result : Value}
    (h : callArgument frame m value = .ok result) :
    result.hasUnspecified = value.hasUnspecified := by
  unfold callArgument at h
  cases viewed : spanView frame m value with
  | error _ => simp [viewed, Bind.bind, Except.bind] at h
  | ok projected =>
    simp only [viewed, Bind.bind, Except.bind] at h
    rw [(checkedValue_valid _ _ _ h).1]
    cases value <;> simp only [spanView, Pure.pure, Except.pure, Except.ok.injEq] at viewed
    all_goals first
      | (subst viewed; rfl)
      | (split at viewed
         · simp only [loadLocal, Bind.bind, Except.bind, Pure.pure, Except.pure] at viewed
           repeat' (first | (cases viewed; rfl) | contradiction | split at viewed)
         · cases viewed)

#print axioms callArgument_hasUnspecified

/-- A call's arguments have unspecified bits exactly when the values they were read from have. -/
theorem callArguments_hasUnspecified {frame : Frame} {m : Memory} :
    ∀ {values checked : List Value}, values.mapM (callArgument frame m) = .ok checked →
      checked.any Value.hasUnspecified = values.any Value.hasUnspecified
  | [], checked, mapped => by cases mapped; rfl
  | value :: rest, checked, mapped => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at mapped
    cases head : callArgument frame m value with
    | error _ => simp [head] at mapped
    | ok produced =>
      cases tail : rest.mapM (callArgument frame m) with
      | error _ => simp [head, tail] at mapped
      | ok others =>
        simp only [head, tail, Except.ok.injEq] at mapped
        subst mapped
        simp only [List.any_cons, callArgument_hasUnspecified head,
          callArguments_hasUnspecified tail]

#print axioms callArguments_hasUnspecified

/-- The view a home stands for is valid where it was read, and every other value is unchanged. -/
theorem spanView_valid {frame : Frame} {m : Memory} {value result : Value}
    (h : spanView frame m value = .ok result) (valid : value.Valid m) : result.Valid m := by
  cases value with
  | spanHome index =>
    simp only [spanView] at h
    split at h
    · exact loadLocal_result_valid _ _ _ h
    · cases h
  | _ => cases h; exact valid

#print axioms spanView_valid

/-- Reading the homes among a stack's top operands keeps every value valid. -/
theorem viewOperands_valid {frame : Frame} {m : Memory} :
    ∀ {count : Nat} {stack operands : List Value},
      viewOperands frame m count stack = .ok operands → ValuesValid m stack →
        ValuesValid m operands
  | 0, _, _, h, valid => by cases h; exact valid
  | _ + 1, [], _, h, _ => by cases h; intro _ member; cases member
  | count + 1, value :: rest, operands, h, valid => by
    simp only [viewOperands, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases viewed : spanView frame m value with
    | error _ => simp [viewed] at h
    | ok produced =>
      cases others : viewOperands frame m count rest with
      | error _ => simp [viewed, others] at h
      | ok tail =>
        simp only [viewed, others, Except.ok.injEq] at h
        subst h
        exact ValuesValid.cons (spanView_valid viewed (valid value (List.mem_cons_self ..)))
          (viewOperands_valid others valid.tail)

#print axioms viewOperands_valid

/-- A home stays formed after a store into it: the store keeps its fresh allocation. -/
theorem allocated_store_reference_valid (m home result : Memory) (activation width : Nat)
    (r : Reference) (value : CIL.Value)
    (allocation : allocateHome m activation width = .ok (r, home))
    (store : storeValue home (.address r) value = .ok result) : form result r = .ok r := by
  rw [form_allocation_congr _ _ _ ((storeValue_effect _ _ _ _ store).allocations.lookup _
    (allocateHome_fresh _ _ _ _ _ allocation).2.2)]
  exact allocateHome_reference_valid _ _ _ _ _ allocation

/-- A home stays formed after a local store: the store keeps its fresh allocation. -/
theorem allocated_storeLocal_reference_valid (m home result : Memory) (activation width : Nat)
    (r : Reference) (slot finalSlot : LocalSlot) (value : Value)
    (allocation : allocateHome m activation width = .ok (r, home))
    (store : storeLocal home slot value = .ok (finalSlot, result)) : form result r = .ok r := by
  rw [form_allocation_congr _ _ _ ((storeLocal_extends_allocations _ _ _ _ _ store).lookup _
    (allocateHome_fresh _ _ _ _ _ allocation).2.2)]
  exact allocateHome_reference_valid _ _ _ _ _ allocation

/-- The zeroed holder temporary retains its allocated reference. -/
theorem allocated_holder_reference_valid {before home : Memory} {activation size : Nat}
    {reference : Reference} {field : SpanField}
    (allocated : allocateHome before activation size 1 [(field.offset, spanFieldSize)] =
      .ok (reference, home)) :
    form (initStructHome home reference size [field] true) reference = .ok reference :=
  allocateHome_reference_valid before home activation size reference allocated
#print axioms allocated_holder_reference_valid

/-- Every value the action carries is valid in its memory: the new stack, the returned
    values, or a child's arguments together with the caller stack left behind. -/
def FrameAction.LiveValues (action : FrameAction) : Prop :=
  match action with
  | .next _ values _ memory | .tailCall _ values memory | .returned values memory =>
    ValuesValid memory values
  | .call _ args rest memory | .construct _ args rest _ _ _ memory =>
    ValuesValid memory args ∧ ValuesValid memory rest
  | .raise .. => True

/-- One dispatcher proof supplies memory/frame effects and conditional value validity. -/
structure StepContract (body : CIL.Method) (site : Nat) (operation : CIL.Instruction)
    (frame : Frame)
    (stack : List Value) (m : Memory) (action : FrameAction) : Prop where
  effect : StepEffect body site operation frame m (action.frameAfter frame) action.memory
  values : m.WellFormed → ValuesValid m stack → action.LiveValues

theorem StepContract.of_effect {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame : Frame}
    {stack : List Value}
    {m : Memory} {action : FrameAction}
    (effect : StepEffect body site operation frame m (action.frameAfter frame) action.memory)
    (preserve : m.WellFormed → AllocationExtension m action.memory →
      ValuesValid action.memory stack → action.LiveValues) :
    StepContract body site operation frame stack m action :=
  ⟨effect, fun hm valid => preserve hm effect.allocations (valid.preserve hm effect.allocations)⟩

/-- A successful argument store has the effect of a local store to the argument's home. -/
theorem StepContract.storeArgument {body : CIL.Method} {site : Nat} {index : Nat} {frame : Frame}
    {value : Value} {rest : List Value} {m : Memory} {stored : Frame × Memory} {pc : Nat}
    (h : storeArgument body index value frame m = .ok stored) :
    StepContract body site (.starg index) frame (value :: rest) m
      (.next pc rest stored.1 stored.2) := by
  obtain ⟨slot, home, final, found, written, same⟩ := storeArgument_stores h
  rw [same]
  refine StepContract.of_effect (.store found written) ?_
  intro _ _ retained
  exact retained.tail
#print axioms StepContract.storeArgument

theorem StepContract.instruction {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame : Frame}
    {stack values : List Value}
    {m result : Memory} {pc : Nat} (contract : InstructionContract m result stack values) :
    StepContract body site operation frame stack m (.next pc values frame result) :=
  ⟨.memory (.ordinary contract.effect), contract.values⟩

/-- A step that runs on the stack with its homes read as views has that step's contract. -/
theorem StepContract.viewed {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame : Frame} {stack operands : List Value} {m : Memory} {action : FrameAction}
    {count : Nat} (viewed : viewOperands frame m count stack = .ok operands)
    (contract : StepContract body site operation frame operands m action) :
    StepContract body site operation frame stack m action :=
  ⟨contract.effect, fun hm valid => contract.values hm (viewOperands_valid viewed valid)⟩

#print axioms StepContract.viewed

/-- A step that reads span fields among its operands has the contract of its converted stack. -/
theorem StepContract.spanFields {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame : Frame} {stack operands : List Value} {m : Memory} {action : FrameAction}
    {count : Nat} (converted : spanFieldOperands m count stack = .ok operands)
    (contract : StepContract body site operation frame operands m action) :
    StepContract body site operation frame stack m action :=
  ⟨contract.effect,
    fun hm valid => contract.values hm (spanFieldOperands_valid converted valid)⟩

#print axioms StepContract.spanFields

theorem StepContract.staticInstruction {body : CIL.Method} {site : Nat}
    {operation : CIL.Instruction}
    {frame : Frame}
    {stack values : List Value} {m result : Memory} {pc : Nat}
    (contract : StaticInstructionContract body m result stack values) :
    StepContract body site operation frame stack m (.next pc values frame result) :=
  ⟨.memory contract.effect, contract.values⟩

/-- Dynamic allocation supplies a live reference and preserves existing memory. -/
theorem StepContract.stackAllocation {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame final : Frame}
    {stack : List Value} {memory result : Memory} {reference : ManagedReference}
    {size pc : Nat} {initLocals : Bool}
    (success : allocateStack memory frame size initLocals = .ok (reference, final, result)) :
    StepContract body site operation frame stack memory
      (.next pc [.reference reference] final result) := by
  have effect := allocateStack_effect success
  refine ⟨.stackAllocation effect, ?_⟩
  intro _ _ value member
  obtain rfl := List.mem_singleton.mp member
  exact effect.reference_valid

#print axioms StepContract.stackAllocation

/-- Heap arrays stay live independently of frame-owned storage. -/
theorem StepContract.arrayAllocation {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame : Frame}
    {stack : List Value} {memory result : Memory} {view : ArrayView}
    {element : CIL.ArrayElement} {length : CIL.Value} {pc : Nat}
    (success : newArray memory element length = .ok (view, result)) :
    StepContract body site operation frame (.scalar length :: stack) memory
      (.next pc (.array view :: stack) frame result) := by
  have effect := newArray_effect success
  apply StepContract.of_effect (.arrayAllocation effect)
  intro _ _ retained
  exact ValuesValid.cons effect.view_valid retained.tail

#print axioms StepContract.arrayAllocation

/-- `newobj` under an `.object` link hands the constructor a fresh instance of its owner with the
    link's bases, its struct-typed fields given their own storage, ahead of arguments checked
    before the allocation, and leaves the same instance under the caller's remaining stack. -/
theorem StepContract.objectAllocation {body : CIL.Method} {site : Nat} {frame : Frame}
    {stack arguments : List Value} {memory allocated result : Memory} {object : Reference}
    {constructor : CIL.Extraction.MethodRef} {bases : List CIL.Extraction.TypeExpr}
    {size linkedSize index callee argc : Nat} {linkedFields fields : List (Nat × Nat)}
    (linked : body.linkAt site = some (.object index bases linkedSize linkedFields))
    (checked : (stack.take argc).reverse.mapM (callArgument frame memory) = .ok arguments)
    (success : allocateObject memory ⟨constructor.owner, bases⟩ size = .ok (object, allocated))
    (stored : allocateStructFields object fields allocated = .ok result) :
    StepContract body site (.newobj constructor) frame stack memory
      (.call callee (.object (.address object) :: arguments)
        (.object (.address object) :: stack.drop argc) result) := by
  have effect := allocateStructFields_effect (allocateObject_effect success) stored
  apply StepContract.of_effect
    (.objectAllocation effect (.inl (by simp only [objectSiteType, linked])))
  intro hm extension retained
  exact ⟨ValuesValid.cons effect.object_valid
      (callArguments_preserved _ _ _ _ _ hm extension checked),
    ValuesValid.cons effect.object_valid (retained.drop _)⟩

#print axioms StepContract.objectAllocation

/-- `newarr` pushes a fresh array of the shape the body's layouts give its element: inline
    storage, or an instance of the array type of a class element. -/
theorem StepContract.newarr {body : CIL.Method} {site : Nat} {frame : Frame}
    {stack : List Value} {memory result : Memory} {array : Value}
    {element : CIL.Extraction.TypeExpr} {length : CIL.Value} {pc : Nat}
    (success : allocateElements (body.elementShape element) length memory = .ok (array, result)) :
    StepContract body site (.newarr element) frame (.scalar length :: stack) memory
      (.next pc (array :: stack) frame result) := by
  cases shaped : body.elementShape element with
  | value inline =>
    simp only [shaped, allocateElements, Bind.bind, Except.bind, Pure.pure, Except.pure]
      at success
    split at success
    · cases success
    · rename_i allocated
      cases success
      exact StepContract.arrayAllocation allocated
  | reference classElement =>
    simp only [shaped, allocateElements, Bind.bind, Except.bind, Pure.pure, Except.pure]
      at success
    split at success
    · cases success
    · rename_i allocated
      cases success
      obtain ⟨size, created⟩ := newReferenceArray_allocation allocated
      have effect := allocateObject_effect created
      apply StepContract.of_effect (.objectAllocation effect
        (.inl (by simp only [objectSiteType, shaped])))
      intro _ _ retained
      exact ValuesValid.cons effect.object_valid retained.tail
  | method signature => simp [shaped, allocateElements] at success
  | unsupported reason => simp [shaped, allocateElements] at success

#print axioms StepContract.newarr

/-- `newString` pushes a fresh string instance onto the unchanged stack. -/
theorem StepContract.newString {body : CIL.Method} {site : Nat} {frame : Frame}
    {stack : List Value} {memory result : Memory} {object : Reference} {pc : Nat}
    (success : CIL.Safety.newString memory = .ok (object, result)) :
    StepContract body site .newString frame stack memory
      (.next pc (.object (.address object) :: stack) frame result) := by
  unfold CIL.Safety.newString at success
  split at success
  · cases success
  · have effect := allocateObject_effect success
    apply StepContract.of_effect (.objectAllocation effect (.inl rfl))
    intro _ _ retained
    exact ValuesValid.cons effect.object_valid retained

#print axioms StepContract.newString

/-- A successful pointer subtraction forms a valid result without changing its capability. -/
theorem referenceSubtract_valid (memory : Memory) (reference result : ManagedReference)
    (offset : CIL.Value) (success : referenceSubtract memory reference offset = .ok result) :
    (Value.reference result).Valid memory ∧ (Value.readOnlyReference result).Valid memory := by
  simp only [referenceSubtract] at success
  split at success
  · exact displaceReference_valid success
  · cases success
#print axioms referenceSubtract_valid
/-- Constructing a span and storing it through the home beneath its arguments changes only the
    slot the home names. -/
theorem StepContract.spanInPlace {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame : Frame} {stack rest : List Value} {memory result : Memory}
    {construction : Memory × List Value} {index pc : Nat} {slot final : LocalSlot}
    {value home : Value} {constructor : CIL.SpanConstructor}
    (found : frame.locals[index]? = some slot)
    (constructed : memoryInstruction constructor.operation stack memory = .ok construction)
    (values : construction.2 = value :: home :: rest)
    (stored : storeLocal construction.1 slot value = .ok (final, result)) :
    StepContract body site operation frame stack memory
      (.next pc rest { frame with locals := frame.locals.set index final } result) := by
  obtain ⟨constructedMemory, constructedValues⟩ := construction
  dsimp only at values stored
  subst constructedValues
  obtain ⟨same, _⟩ := spanConstructor_result constructor memory constructedMemory stack
    value (home :: rest) constructed
  subst constructedMemory
  refine ⟨.store found stored, ?_⟩
  intro formed valid
  exact ((memoryInstruction_contract _ _ _ _ _ constructed).values formed valid).tail.tail.preserve
    formed (storeLocal_extends_allocations _ _ _ _ _ stored)

#print axioms StepContract.spanInPlace

/-- A step that changes only the resumptions of its frame pushes nothing and keeps memory. -/
theorem StepContract.resumes {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame : Frame} {stack : List Value} {m : Memory} {action : FrameAction}
    (resumes : action.Resumes frame m) : StepContract body site operation frame stack m action := by
  obtain ⟨_, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := resumes
  · exact ⟨.resume, fun _ _ _ member => nomatch member⟩
  · exact ⟨.resume, fun _ _ => trivial⟩
#print axioms StepContract.resumes

/-- Managed identities change no memory; dispatched arguments are checked before use. -/
theorem calliStep_contract {dispatched : CIL.Instruction} (body : CIL.Method)
    (signature : CIL.ManagedSignature) (tail : Bool) (link : Option CIL.Link) (pc : Nat)
    (frame : Frame) (stack : List Value) (memory : Memory) (action : FrameAction)
    (executed : calliStep signature tail link frame stack memory = .ok action) :
    StepContract body pc dispatched frame stack memory action := by
  unfold calliStep at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve |
      cases executed
      refine ⟨.memory (.ordinary (.unchanged _)), ?_⟩
      intro formed retained
      repeat' first
        | exact retained
        | exact retained.tail
        | exact retained.tail.tail
        | exact retained.tail.drop _
        | exact callArguments_valid (by assumption)
        | (apply ValuesValid.cons; first | trivial | exact retained | exact retained.tail.tail)
        | constructor
    | cases executed
    | split at executed
#print axioms calliStep_contract

/-- An instance field load that succeeds preserves checked effects and stack validity. -/
theorem fieldLoad_contract (body : CIL.Method) (field : CIL.Extraction.FieldRef)
    (stack values : List Value) (memory result : Memory)
    (executed : fieldLoad body field stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold fieldLoad at executed
  split at executed
  all_goals first
    | exact classStructLoad_contract _ _ _ _ _ _ _ executed
    | exact classFieldLoad_contract _ _ _ _ _ _ _ executed
    | exact loadValueField_contract _ _ _ _ _ _ _ executed
    | exact loadAggregateField_contract _ _ _ _ _ _ executed
    | exact loadSpanFieldValue_contract _ _ _ _ _ _ _ executed
    | cases executed
#print axioms fieldLoad_contract

/-- An instance field store that succeeds preserves checked effects and stack validity. -/
theorem fieldStore_contract (body : CIL.Method) (field : CIL.Extraction.FieldRef)
    (stack values : List Value) (memory result : Memory)
    (executed : fieldStore body field stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold fieldStore at executed
  split at executed
  all_goals first
    | exact classStructStore_contract _ _ _ _ _ _ _ executed
    | exact classFieldStore_contract _ _ _ _ _ _ _ executed
    | exact storeValueField_contract _ _ _ _ _ _ executed
    | exact storeAggregateField_contract _ _ _ _ _ _ executed
    | exact storeSpanFieldValue_contract _ _ _ _ _ _ _ executed
    | cases executed
#print axioms fieldStore_contract

/-- An instance field address that succeeds preserves checked effects and stack validity. -/
theorem fieldReference_contract (body : CIL.Method) (field : CIL.Extraction.FieldRef)
    (stack values : List Value) (memory result : Memory)
    (executed : fieldReference body field stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold fieldReference at executed
  split at executed
  all_goals first
    | exact structFieldAddress_contract _ _ _ _ _ executed
    | exact classStructAddress_contract _ _ _ _ _ _ _ executed
    | exact spanFieldReference_contract _ _ _ _ _ _ _ executed
    | cases executed
#print axioms fieldReference_contract

/-- Pool calls retain the frame and preserve valid values while tracking rental obligations. -/
theorem StepContract.arrayPool {body : CIL.Method} {site pc : Nat}
    {operation : CIL.Instruction} {poolOperation : CIL.ArrayPoolOperation}
    {element : CIL.ArrayElement} {frame : Frame} {memory result : Memory}
    {stack values : List Value}
    (executed : arrayPoolInstruction poolOperation element stack memory = .ok (result, values)) :
    StepContract body site operation frame stack memory (.next pc values frame result) := by
  unfold arrayPoolInstruction at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first | split at executed | cases executed
  all_goals first
    | (have rented := rentArray_effect (by assumption)
       apply StepContract.of_effect (.pool rented.1)
       intro _ _ retained
       exact ValuesValid.cons rented.2 retained.tail.tail)
    | (apply StepContract.of_effect (.pool (returnArray_effect (by assumption)))
       intro _ _ retained
       exact retained.tail.tail.tail)
    | (apply StepContract.of_effect (.pool .unchanged)
       intro _ _ retained
       exact ValuesValid.cons (sharedPool_valid (by assumption)) retained)

#print axioms StepContract.arrayPool

/-- A kept list element is a number on the evaluation stack. -/
theorem listValue_numeric (element : CIL.ArrayElement) (number : Nat) :
    numericValue (listValue element number) = true := by
  unfold listValue
  split <;> rfl

#print axioms listValue_numeric

/-- List calls retain the frame and push only valid values. A constructor creates the instance
    `objectSiteType` names; every other member reads or replaces existing contents. -/
theorem StepContract.list {body : CIL.Method} {site pc : Nat}
    {operation : CIL.Instruction} {listOperation : CIL.ListOperation}
    {owner : CIL.Extraction.TypeExpr} {element : CIL.ArrayElement} {frame : Frame}
    {memory result : Memory} {stack values : List Value}
    (created : ∀ capacity, listOperation = .create capacity →
      objectSiteType body site operation = some ⟨owner, []⟩)
    (executed : listInstruction listOperation owner element stack memory = .ok (result, values)) :
    StepContract body site operation frame stack memory (.next pc values frame result) := by
  unfold listInstruction at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | (cases executed; done)
    | split at executed
  all_goals cases executed
  all_goals subst_vars
  all_goals first
    | (obtain ⟨allocated, effect, same, valid⟩ := createList_effect (by assumption)
       rw [same]
       refine StepContract.of_effect (.collectionAllocation effect (created _ rfl)) ?_
       intro _ _ retained
       first
         | exact ValuesValid.cons valid retained
         | exact ValuesValid.cons valid retained.tail)
    | (refine StepContract.of_effect (.collection (listItems_held (by assumption))) ?_
       intro _ _ retained
       first
         | exact retained.tail
         | exact retained.tail.tail
         | exact retained.tail.tail.tail)
    | (refine StepContract.of_effect (.memory (.ordinary (.unchanged _))) ?_
       intro _ _ retained
       first
         | exact ValuesValid.cons rfl retained.tail
         | exact ValuesValid.cons (listValue_numeric _ _) retained.tail.tail)

#print axioms StepContract.list

/-- `Array.Empty<T>()` leaves a fresh, valid empty array above the caller's stack. -/
theorem StepContract.emptyArray {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame : Frame} {stack : List Value} {memory result : Memory} {view : ArrayView}
    {element : CIL.ArrayElement} {pc : Nat}
    (success : emptyArray memory element = .ok (view, result)) :
    StepContract body site operation frame stack memory
      (.next pc (.array view :: stack) frame result) := by
  have effect := emptyArray_effect success
  apply StepContract.of_effect (.arrayAllocation effect)
  intro _ _ retained
  exact ValuesValid.cons effect.view_valid retained

#print axioms StepContract.emptyArray

/-- `ToArray` replaces its span with a fresh, valid array that holds the span's bytes. -/
theorem StepContract.spanToArray {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame : Frame} {stack values : List Value} {memory result : Memory}
    {element : CIL.ArrayElement} {pc : Nat}
    (executed : spanToArrayInstruction element stack memory = .ok (result, values)) :
    StepContract body site operation frame stack memory (.next pc values frame result) := by
  unfold spanToArrayInstruction at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first | cases executed | split at executed
  all_goals
    obtain ⟨allocated, effect, written⟩ := spanToArray_effect (by assumption)
    apply StepContract.of_effect (.arrayCopy effect written)
    intro formed _ retained
    have fresh : ValuesValid allocated [.array _] :=
      ValuesValid.cons effect.view_valid (by intro _ member; cases member)
    exact ValuesValid.cons
      (fresh.preserve (effect.wellFormed formed) written.allocations).head retained.tail

#print axioms StepContract.spanToArray

/-- `new string(char, int)` replaces its two arguments with the interned literal or a fresh string.
    Memory is unchanged in the first case. -/
theorem StepContract.stringFill {body : CIL.Method} {site pc : Nat}
    {operation : CIL.Instruction} {frame : Frame} {stack values : List Value}
    {memory result : Memory}
    (executed : stringFillInstruction stack memory = .ok (result, values)) :
    StepContract body site operation frame stack memory (.next pc values frame result) := by
  unfold stringFillInstruction at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first | split at executed | cases executed
  all_goals first
    | (have contract := stringLiteralInstruction_contract _ _ _ _ _ (by assumption)
       exact ⟨.memory (.ordinary contract.effect),
         fun formed valid => contract.values formed valid.tail.tail⟩)
    | (have effect := allocateString_effect (by assumption)
       apply StepContract.of_effect (.objectAllocation effect (.inr rfl))
       intro _ _ retained
       exact ValuesValid.cons effect.object_valid retained.tail.tail)

#print axioms StepContract.stringFill

/-- `String.Create` loads the interned empty literal for a zero length.
    Otherwise it creates a string and leaves it for the caller.
    The callback gets the checked state and a valid writable view of the string's code units. -/
theorem callbackCall_contract {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {method : CIL.Extraction.MethodRef} {catalog : List CIL.ManagedTarget} {tail : Bool}
    {pc : Nat} {frame : Frame} {stack : List Value} {memory : Memory} {action : FrameAction}
    (executed : callbackCall method catalog tail pc frame stack memory = .ok action) :
    StepContract body site operation frame stack memory action := by
  unfold callbackCall stringCreateStep at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first | (cases executed; done) | split at executed
  all_goals cases executed
  all_goals first
    | (have contract := stringLiteralInstruction_contract _ _ _ _ _ (by assumption)
       exact ⟨.memory (.ordinary contract.effect),
         fun formed valid => contract.values formed valid.tail.tail.tail⟩)
    | (have effect := allocateString_effect (by assumption)
       have short := ‹¬ _ > maxStringLength›
       have characters := allocateString_characters (by assumption) (by
         simp only [List.length_replicate, maxStringLength, gt_iff_lt, Nat.not_lt] at short ⊢
         omega)
       simp only [List.length_replicate] at characters
       apply StepContract.of_effect (.objectAllocation effect (.inr rfl))
       intro formed extended retained
       exact ⟨ValuesValid.cons trivial (ValuesValid.cons characters
         (ValuesValid.cons (callArgument_checked ‹_›).1 (fun _ member => nomatch member))),
         ValuesValid.cons effect.object_valid retained.tail.tail.tail⟩)

#print axioms callbackCall_contract

/-- A runtime model preserves the caller's frame and has the checked effect of its operation. -/
theorem modelStep_contract {body : CIL.Method} {model : Option CIL.RuntimeModel}
    {pc : Nat} {frame : Frame} {stack : List Value} {memory : Memory} {action : FrameAction}
    {operation : CIL.Instruction}
    (created : ∀ found type, model = some found → modelCreatedType found = some type →
      objectSiteType body pc operation = some type)
    (executed : modelStep model body pc frame stack memory = .ok action) :
    StepContract body pc operation frame stack memory action := by
  unfold modelStep observedCall runModel intrinsicCall featureCall referenceCompareCall
    referenceSubtractCall typedTransferCall skipInitCall spanInPlaceCall at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first | split at executed | cases executed
  all_goals first
    | exact StepContract.arrayPool (by assumption)
    | (apply StepContract.list _ (by assumption)
       intro capacity same
       apply created
       all_goals first | assumption | rfl | (subst_vars; rfl))
    | exact StepContract.emptyArray (by assumption)
    | exact StepContract.viewed (by assumption) (StepContract.spanFields (by assumption)
        (StepContract.spanToArray (by assumption)))
    | exact StepContract.stringFill (by assumption)
    | (apply StepContract.spanInPlace <;> first | assumption | rfl)
    | exact StepContract.instruction (memoryInstruction_contract _ _ _ _ _ (by assumption))
    | exact StepContract.instruction (observedTransfer_contract _ _ _ _ _ _ (by assumption))
    | exact StepContract.viewed (by assumption) (StepContract.spanFields (by assumption)
        (StepContract.instruction (memoryInstruction_contract _ _ _ _ _ (by assumption))))
    | refine StepContract.of_effect (.memory (.ordinary (.unchanged _))) ?_
    | refine StepContract.of_effect (.pool (.probe _ _ (by assumption))) ?_
  all_goals
    intro formed extended retained
    first
    | exact retained.tail
    | apply ValuesValid.cons
      · first
        | trivial
        | exact (checkedValue_valid _ _ _ (by assumption)).2
        | exact (referenceSubtract_valid _ _ _ _ (by assumption)).1
        | exact (referenceSubtract_valid _ _ _ _ (by assumption)).2
      · first | exact retained | exact retained.tail | exact retained.tail.tail | exact retained.drop _

#print axioms modelStep_contract

/-- Checked binary arithmetic replaces the two operands with a validated scalar and leaves
    the caller's memory and the rest of its stack unchanged. -/
private theorem StepContract.binaryScalar {body : CIL.Method} {pc : Nat}
    {operation : CIL.Instruction} {frame : Frame} {memory : Memory} {action : FrameAction}
    {left right : CIL.Value} {rest : List Value} {result : ExecutionResult CIL.Value}
    (executed : ((do
      let value ← result
      return FrameAction.next (pc + 1) ((← checkedValue memory (.scalar value)) :: rest)
        frame memory) : ExecutionResult FrameAction) = .ok action) :
    StepContract body pc operation frame (.scalar right :: .scalar left :: rest) memory action := by
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first | split at executed | cases executed
  apply StepContract.of_effect (.memory (.ordinary (.unchanged _)))
  intro _ _ retained
  exact ValuesValid.cons (checkedValue_valid _ _ _ (by assumption)).2 retained.tail.tail

#print axioms StepContract.binaryScalar

/-- Closes the arms of a step after its operand tests, each by the contract of what it calls. -/
local macro "step_contract_arms " h:ident : tactic => `(tactic| (
  try simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at $h:ident
  repeat' first
    | solve |
        (with_reducible refine modelStep_contract ?_ (by assumption))
        first
          | exact objectSiteType_newobj (by assumption)
          | exact objectSiteType_call (by assumption)
          | exact objectSiteType_callvirt (by assumption)
    | (with_reducible exact calliStep_contract _ _ _ _ _ _ _ _ _ (by assumption))
    | (with_reducible exact callbackCall_contract (by assumption))
    | (with_reducible exact StepContract.resumes (leaveStep_resumes (by assumption)))
    | (with_reducible exact StepContract.resumes (endFinallyStep_resumes (by assumption)))
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at $h:ident
    | split at $h:ident
    | cases $h:ident
    | unfold returnFrom at $h:ident
    | unfold localAllocation at $h:ident
    | unfold initializeSpanHome at $h:ident
    | unfold intrinsicCall at $h:ident
    | unfold referenceCompareCall at $h:ident
    | unfold referenceSubtractCall at $h:ident
    | solve | (with_reducible exact StepContract.storeArgument (by assumption))
    | (with_reducible exact .stackAllocation (by assumption))
    | (with_reducible exact .arrayAllocation (by assumption))
    | (with_reducible exact .newarr (by assumption))
    | (with_reducible exact .newString (by assumption))
    | with_reducible
        exact .objectAllocation (by assumption) (by assumption) (by assumption) (by assumption)
    | with_reducible solve |
        apply StepContract.viewed (by assumption)
        apply StepContract.staticInstruction
        apply staticInstruction_contract
        assumption
    | with_reducible solve |
        apply StepContract.staticInstruction
        first
          | (apply staticLoad_contract; assumption)
          | (apply staticAddress_contract; assumption)
    | with_reducible solve |
        apply StepContract.instruction
        first
          | exact stringLiteralInstruction_contract _ _ _ _ _ (by assumption)
          | exact instruction_contract _ _ _ _ _ (by assumption)
    | with_reducible solve |
        apply StepContract.viewed (by assumption)
        apply StepContract.instruction
        apply memoryInstruction_contract
        assumption
    | with_reducible solve |
        apply StepContract.instruction
        apply referenceAddInstruction_contract
        assumption
    | with_reducible solve |
        apply StepContract.instruction
        apply typedElementInstruction_contract
        assumption
    | with_reducible solve |
        apply StepContract.instruction
        apply elementAddressInstruction_contract
        assumption
    | with_reducible solve |
        apply StepContract.instruction
        first
          | (apply copyInitializedBytes_contract; assumption)
          | (apply initializeBytes_contract; assumption)
          | (apply transferObject_contract; assumption)
          | (apply fieldLoad_contract; assumption)
          | (apply fieldStore_contract; assumption)
          | (apply fieldReference_contract; assumption)
    | with_reducible solve |
        apply StepContract.viewed (by assumption)
        apply StepContract.spanFields (by assumption)
        apply StepContract.instruction
        apply transferObject_contract
        assumption
    | solve |
        apply StepContract.instruction
        first
          | exact otherMemoryInstruction_contract (.copyBlock _) _ _ _ _ (by assumption)
          | exact otherMemoryInstruction_contract (.initBlock _) _ _ _ _ (by assumption)
    | solve |
        refine StepContract.of_effect ?_ ?_
        · first
          | exact .memory (.ordinary (.unchanged _))
          | exact .store (by assumption) (by assumption)
          | exact .valueHome (by assumption) (by assumption)
          | exact .localHome (by assumption) (by assumption)
          | exact .holderHome (by assumption)
        · intro hm ext retained
          repeat' first
            | exact retained
            | solve |
                simp only [FrameAction.LiveValues, ValuesValid, Value.Valid, numericValue,
                  List.mem_cons, List.mem_nil, forall_eq_or_imp, false_implies, forall_const,
                  and_true, true_and]
            | exact retained.tail
            | exact retained.tail.tail
            | solve | exact retained.drop _
            | solve | apply checkedValues_preserved _ _ _ _ hm ext; assumption
            | solve | apply callArguments_preserved _ _ _ _ _ hm ext; assumption
            | solve |
                apply ValuesValid.append
                · apply checkedValues_preserved _ _ _ _ hm ext; assumption
                · first | exact retained.drop _ | exact retained.tail.tail
            | solve |
                apply ValuesValid.cons
                · first
                  | rfl
                  | trivial
                  | exact (checkedValue_valid _ _ _ (by assumption)).2
                  | exact objectTest_valid (by assumption)
                  | exact (referenceSubtract_valid _ _ _ _ (by assumption)).1
                  | exact (referenceSubtract_valid _ _ _ _ (by assumption)).2
                  | apply loadLocal_result_valid; assumption
                  | apply loadArgument_result_valid; assumption
                  | apply addressArgument_result_valid; assumption
                  | apply localAddress_result_valid; assumption
                  | apply allocated_store_reference_valid <;> assumption
                  | apply allocated_storeLocal_reference_valid <;> assumption
                  | apply allocated_holder_reference_valid; assumption
                · first
                  | exact retained
                  | exact retained.drop _
                  | exact retained.tail.tail
                  | exact retained.tail
                  | apply checkedValues_preserved _ _ _ _ hm ext; assumption
                  | apply callArguments_preserved _ _ _ _ _ hm ext; assumption
            | constructor
    | fail "no rule closes this arm"))

/-- An instruction of the shared tail keeps the frame and changes memory only through
    `instruction`. -/
private theorem sharedTail_contract {body : CIL.Method} {operation : CIL.Instruction} {pc : Nat}
    {frame : Frame} {stack : List Value} {m : Memory} {action : FrameAction}
    (h : Dispatch.sharedTail body.profile operation pc frame stack m = .ok action) :
    StepContract body pc operation frame stack m action := by
  unfold Dispatch.sharedTail at h
  step_contract_arms h
#print axioms sharedTail_contract

/-- A test of the operands leaves memory unchanged and resumes with the stack it pushes. -/
private theorem tested_contract {body : CIL.Method} {operation : CIL.Instruction} {pc : Nat}
    {frame : Frame} {stack : List Value} {m : Memory} {action : FrameAction}
    {result : ExecutionResult Bool} {target : Bool → Nat} {pushed : Bool → List Value}
    (h : (result >>= fun holds =>
      Pure.pure (FrameAction.next (target holds) (pushed holds) frame m)) = .ok action)
    (live : ∀ holds, ValuesValid m stack → ValuesValid m (pushed holds)) :
    StepContract body pc operation frame stack m action := by
  cases result with
  | error _ => cases h
  | ok holds =>
    cases h
    exact .of_effect (.memory (.ordinary (.unchanged _))) fun _ _ retained => live holds retained
#print axioms tested_contract

/-- A comparison of managed references pushes a number and leaves memory unchanged. -/
private theorem referenceCompareCall_contract {body : CIL.Method} {operation : CIL.Instruction}
    {relation : CIL.ReferenceRelation} {pc : Nat} {frame : Frame} {stack : List Value}
    {m : Memory} {action : FrameAction}
    (h : referenceCompareCall relation pc frame stack m = .ok action) :
    StepContract body pc operation frame stack m action := by
  unfold referenceCompareCall at h
  split at h <;> first
    | (cases h; done)
    | (cases relation <;>
        exact tested_contract h fun _ retained => .cons rfl retained.tail.tail)
#print axioms referenceCompareCall_contract

/-- A byte offset from a managed reference stays in its allocation. -/
private theorem referenceSubtractCall_contract {body : CIL.Method} {operation : CIL.Instruction}
    {pc : Nat} {frame : Frame} {stack : List Value} {m : Memory} {action : FrameAction}
    (h : referenceSubtractCall pc frame stack m = .ok action) :
    StepContract body pc operation frame stack m action := by
  unfold referenceSubtractCall at h
  split at h
  all_goals step_contract_arms h
#print axioms referenceSubtractCall_contract

/-- A step that tests its operands has a `StepContract` in every case of the tests. -/
private theorem operand_step_contract {body : CIL.Method} {operation : CIL.Instruction} {pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {m : Memory} {action : FrameAction}
    (matched : Dispatch.testsOperands operation = true)
    (h : step body operation pc args frame stack m = .ok action) :
    StepContract body pc operation frame stack m action := by
  cases operation <;> first | (cases matched; done) | skip
  all_goals
    operand_tests at h
    split at h
    · cases h
  all_goals repeat' first
    | (with_reducible exact sharedTail_contract h)
    | (with_reducible exact referenceCompareCall_contract h)
    | (with_reducible exact referenceSubtractCall_contract h)
    | exact tested_contract h fun _ retained => retained.tail.tail
    | exact tested_contract h fun _ retained => .cons rfl retained.tail.tail
    | exact tested_contract h fun _ retained => retained.tail
    | split at h
    | (step_contract_arms h; done)
#print axioms operand_step_contract

/-- Every successful checked step has a `StepContract`. The proof walks every dispatcher arm,
    so it is the place that breaks when an instruction is added without an effect. -/
theorem step_contract (body : CIL.Method) (operation : CIL.Instruction) (pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (m : Memory)
    (action : FrameAction) (h : step body operation pc args frame stack m = .ok action) :
    StepContract body pc operation frame stack m action := by
  by_cases shared : Dispatch.runsInTail operation = true
  · rw [Dispatch.step_tail _ _ _ _ _ _ shared] at h
    unfold Dispatch.specified at h
    split at h
    · cases h
    · exact sharedTail_contract h
  cases pair : Dispatch.faultingPair? operation with
  | some operate =>
    rw [Dispatch.step_faultingPair _ _ _ _ _ _ pair] at h
    unfold Dispatch.specified Dispatch.arithmeticPair Dispatch.pushArithmetic at h
    split at h
    · cases h
    split at h
    · exact StepContract.binaryScalar h
    · exact sharedTail_contract h
  | none =>
  cases conversion : Dispatch.faultingConversion? operation with
  | some convert =>
    rw [Dispatch.step_faultingConversion _ _ _ _ _ _ conversion] at h
    unfold Dispatch.specified Dispatch.convertedNumber Dispatch.pushArithmetic at h
    split at h
    · cases h
    split at h
    · step_contract_arms h
    · exact sharedTail_contract h
  | none =>
  by_cases tests : Dispatch.testsOperands operation = true
  · exact operand_step_contract tests h
  cases operation <;> first
    | exact absurd rfl shared
    | exact absurd rfl tests
    | (cases pair; done)
    | (cases conversion; done)
    | skip
  case' ldtoken operand => cases operand
  all_goals
    unfold step at h
    dsimp only at h
    split at h
    · cases h
  all_goals
    try unfold newobjStep constructAggregate constructHolder constructObject at h
    try unfold observedCall at h
    step_contract_arms h

#print axioms step_contract

/-- No value `action` hands to another frame is a home: the arguments of a call, tail call or
    construction and the returned values. A `.next` keeps its stack in the same frame. -/
def FrameAction.HomeFree : FrameAction → Prop
  | .next .. | .raise .. => True
  | .call _ arguments _ _ | .tailCall _ arguments _ | .construct _ arguments _ _ _ _ _
  | .returned arguments _ => ∀ value ∈ arguments, value.isHome = false

/-- Call arguments read from a frame contain no home. -/
theorem callArguments_not_spanHome {frame : Frame} {m : Memory} {values checked : List Value}
    (h : values.mapM (callArgument frame m) = .ok checked) :
    ∀ value ∈ checked, value.isHome = false :=
  mapM_ok_forall (fun _ _ read => (callArgument_checked read).2) h

#print axioms callArguments_not_spanHome

/-- Closes the home-freedom of an action built from checked lists and fixed values. -/
local macro "home_free_close" : tactic => `(tactic| (
  dsimp only [FrameAction.HomeFree]
  all_goals first
    | trivial
    | exact callArguments_not_spanHome (by assumption)
    | exact checkedValues_not_spanHome (by assumption)
    | exact List.forall_mem_cons.2 ⟨rfl, callArguments_not_spanHome (by assumption)⟩
    | exact List.forall_mem_cons.2 ⟨rfl, fun _ member => nomatch member⟩))


/-- A step that changes only the resumptions of its frame hands no value to another frame. -/
theorem FrameAction.Resumes.homeFree {frame : Frame} {memory : Memory} {action : FrameAction}
    (resumes : action.Resumes frame memory) : action.HomeFree := by
  obtain ⟨_, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := resumes <;> trivial
#print axioms FrameAction.Resumes.homeFree

/-- A managed pointer call hands its callee checked arguments, none of them a home. -/
theorem calliStep_homeFree {signature : CIL.ManagedSignature} {tail : Bool} {link : Option CIL.Link}
    {frame : Frame} {stack : List Value} {memory : Memory} {action : FrameAction}
    (executed : calliStep signature tail link frame stack memory = .ok action) :
    action.HomeFree := by
  unfold calliStep at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | (cases executed; home_free_close; done)
    | (cases executed; done)
    | split at executed

#print axioms calliStep_homeFree

/-- `String.Create` hands its callback checked values, none of them a home. -/
theorem callbackCall_homeFree {method : CIL.Extraction.MethodRef}
    {catalog : List CIL.ManagedTarget} {tail : Bool} {pc : Nat} {frame : Frame}
    {stack : List Value} {memory : Memory} {action : FrameAction}
    (executed : callbackCall method catalog tail pc frame stack memory = .ok action) :
    action.HomeFree := by
  unfold callbackCall stringCreateStep at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first | (cases executed; done) | split at executed
  all_goals cases executed
  all_goals dsimp only [FrameAction.HomeFree]
  all_goals first
    | trivial
    | (intro value member
       simp only [List.mem_cons, List.not_mem_nil, or_false] at member
       rcases member with rfl | rfl | rfl
       · rfl
       · rfl
       · exact (callArgument_checked ‹_›).2)

#print axioms callbackCall_homeFree

/-- A runtime model continues in the caller's frame, so it hands no value to another frame. -/
private theorem modelStep_homeFree {body : CIL.Method} {model : Option CIL.RuntimeModel}
    {pc : Nat} {frame : Frame} {stack : List Value} {memory : Memory} {action : FrameAction}
    (executed : modelStep model body pc frame stack memory = .ok action) : action.HomeFree := by
  unfold modelStep observedCall runModel intrinsicCall featureCall referenceCompareCall
    referenceSubtractCall typedTransferCall skipInitCall spanInPlaceCall at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | (cases executed; done)
    | (cases executed; home_free_close; done)
    | split at executed

#print axioms modelStep_homeFree

/-- No successful step hands a home to another frame, so a home never leaves the frame whose
    slot it names. -/
theorem step_homeFree {body : CIL.Method} {operation : CIL.Instruction} {pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {m : Memory} {action : FrameAction}
    (h : step body operation pc args frame stack m = .ok action) : action.HomeFree := by
  -- Only a call or a return hands values over, so the other instructions need no case.
  have handing : operation.readsLink = true ∨ operation = .ret ∨ action.HomeFree := by
    have origin := step_origin h
    cases action with
    | next | raise => exact .inr (.inr trivial)
    | call | tailCall | construct => exact .inl origin.1
    | returned => exact .inr (.inl origin)
  rcases handing with links | rfl | free
  · cases operation <;> first | (cases links; done) | skip
    all_goals
      unfold step at h
      dsimp only at h
      try unfold newobjStep constructAggregate constructHolder constructObject at h
      try unfold observedCall at h
      try simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    all_goals repeat' first
      | (cases h; home_free_close; done)
      | (cases h; done)
      | (with_reducible exact modelStep_homeFree (by assumption))
      | (with_reducible exact calliStep_homeFree (by assumption))
      | (with_reducible exact callbackCall_homeFree (by assumption))
      | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      | split at h
      | fail "no rule closes this arm"
  · unfold step returnFrom at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    repeat' first
      | (cases h; home_free_close; done)
      | (cases h; done)
      | split at h
  · exact free

#print axioms step_homeFree

/-- A list holding an element that `apply` refuses is refused by `mapM`. -/
theorem mapM_error_of_mem {α β ε : Type} {apply : α → Except ε β} {value : α} {fault : ε}
    (refused : apply value = .error fault) :
    ∀ {values : List α}, value ∈ values → ∃ fault, values.mapM apply = .error fault
  | head :: rest, member => by
    rw [List.mapM_cons]
    cases headResult : apply head with
    | error other => exact ⟨other, by simp only [Bind.bind, Except.bind]⟩
    | ok result =>
      cases member with
      | head => rw [refused] at headResult; cases headResult
      | tail _ inRest =>
        obtain ⟨other, failed⟩ := mapM_error_of_mem refused inRest
        exact ⟨other, by simp only [failed, Bind.bind, Except.bind]⟩

#print axioms mapM_error_of_mem

/-- A home among the entry arguments stops `invokeWith` before any frame starts, so no frame
    begins holding a home that names a slot of a frame that does not exist. -/
theorem invokeWith_spanHome (lookup : Nat → Option CIL.Method) (fuel method : Nat)
    {args : List Value} {m : Memory} {slot : Nat} (forged : Value.spanHome slot ∈ args) :
    ∃ fault, invokeWith lookup fuel method args m = .error ⟨method, 0, fault⟩ := by
  obtain ⟨fault, refused⟩ := mapM_error_of_mem (apply := checkedValue m) rfl forged
  unfold invokeWith
  rw [invokeFaulting_eq]
  cases lookup method with
  | none => exact ⟨.invalidState, rfl⟩
  | some body =>
    exact ⟨fault, by simp only [refused, Except.mapError, Bind.bind, Except.bind]⟩

#print axioms invokeWith_spanHome

theorem step_effect (body : CIL.Method) (operation : CIL.Instruction) (pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (m : Memory)
    (action : FrameAction) (h : step body operation pc args frame stack m = .ok action) :
    StepEffect body pc operation frame m (action.frameAfter frame) action.memory :=
  (step_contract _ _ _ _ _ _ _ _ h).effect

/-- A step from an issued activation keeps memory well formed. -/
theorem step_preserves_wellFormed (body : CIL.Method) (operation : CIL.Instruction) (pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (m : Memory)
    (action : FrameAction) (hm : m.WellFormed)
    (h : step body operation pc args frame stack m = .ok action)
    (issued : frame.activation ≤ m.nextIdentity) : action.memory.WellFormed := by
  exact (step_effect _ _ _ _ _ _ _ _ h).wellFormed hm issued

#print axioms step_preserves_wellFormed

/-- A step from an issued activation continues in a frame whose activation is still issued. -/
theorem step_activation_issued {body : CIL.Method} {operation : CIL.Instruction} {pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {m : Memory}
    {action : FrameAction} (h : step body operation pc args frame stack m = .ok action)
    (issued : frame.activation ≤ m.nextIdentity) :
    (action.frameAfter frame).activation ≤ action.memory.nextIdentity := by
  have effect := step_effect _ _ _ _ _ _ _ _ h
  rw [effect.activation]
  exact Nat.le_trans issued effect.allocations.next
#print axioms step_activation_issued

/-- A fetched step from an issued activation continues in a frame whose activation is still
    issued. -/
theorem programStep_activation_issued {program : CIL.Program} {method pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {m : Memory}
    {action : FrameAction} (hs : ProgramStep program method pc args frame stack m action)
    (issued : frame.activation ≤ m.nextIdentity) :
    (action.frameAfter frame).activation ≤ action.memory.nextIdentity := by
  obtain ⟨_, _, _, _, hs⟩ := hs
  exact step_activation_issued hs issued
#print axioms programStep_activation_issued

/-- A fetched step from an issued activation keeps memory well formed. -/
theorem programStep_preserves_wellFormed (program : CIL.Program) (method pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (m : Memory) (action : FrameAction)
    (hm : m.WellFormed) (hs : ProgramStep program method pc args frame stack m action)
    (issued : frame.activation ≤ m.nextIdentity) : action.memory.WellFormed := by
  obtain ⟨body, op, _, _, hs⟩ := hs
  exact step_preserves_wellFormed _ _ _ _ _ _ _ _ hm hs issued

/-- A step that continues in its frame unchanged, as a call, tail call or return does, keeps
    memory well formed from any frame. -/
theorem programStep_preserves_wellFormed_of_frame (program : CIL.Program) (method pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (m : Memory) (action : FrameAction)
    (hm : m.WellFormed) (hs : ProgramStep program method pc args frame stack m action)
    (same : action.frameAfter frame = frame) : action.memory.WellFormed := by
  obtain ⟨body, op, _, _, hs⟩ := hs
  exact (step_effect _ _ _ _ _ _ _ _ hs).wellFormed_of_owned (by rw [same]) hm
#print axioms programStep_preserves_wellFormed_of_frame


/-- Every run, through caught faults and calls, keeps a memory property that each fetched step,
    frame exit, frame entry and handler entry keeps, in the memory it ends in and in both memories
    a fault leaves. -/
theorem OutcomeTrace.preserves {program : CIL.Program} {property : Memory → Prop}
    (stepKeeps : ∀ {method pc : Nat} {body : CIL.Method} {op : CIL.Instruction}
      {args : List Value} {frame : Frame} {stack : List Value} {memory : Memory}
      {action : FrameAction},
      program[method]? = some body → body.code[pc]? = some op →
        step body op pc args frame stack memory = .ok action → property memory →
          property action.memory)
    (leaveKeeps : ∀ frame memory, property memory → property (leaveFrame frame memory))
    (enterKeeps : ∀ {body args memory frame entered},
      enterFrame body args memory = .ok (frame, entered) → property memory → property entered)
    (handleKeeps : ∀ {memory handled}, HandlerEffect memory handled → property memory →
      property handled)
    {fuel method pc : Nat} {args : List Value} {frame : Frame} {stack : List Value}
    {memory : Memory} {outcome : Except FaultState (Memory × List Value)}
    (trace : OutcomeTrace program fuel method pc args frame stack memory outcome)
    (holds : property memory) : OutcomeHolds property outcome := by
  induction trace with
  | exhausted | missing => exact ⟨holds, leaveKeeps _ _ holds⟩
  | faulted _ _ _ recovered =>
    rcases recover_error_state recovered with rfl | ⟨same, unwound⟩
    · exact ⟨holds, leaveKeeps _ _ holds⟩
    · exact ⟨same ▸ holds, unwound ▸ leaveKeeps _ _ holds⟩
  | caught _ _ _ recovered _ ih => exact ih (handleKeeps (recover_ok_effect recovered) holds)
  | next found fetched stepped _ ih => exact ih (stepKeeps found fetched stepped holds)
  | raised found fetched stepped recovered =>
    have updated := stepKeeps found fetched stepped holds
    rcases recover_error_state recovered with rfl | ⟨same, unwound⟩
    · exact ⟨updated, leaveKeeps _ _ updated⟩
    · exact ⟨same ▸ updated, unwound ▸ leaveKeeps _ _ updated⟩
  | raiseCaught found fetched stepped recovered _ ih =>
    exact ih (handleKeeps (recover_ok_effect recovered) (stepKeeps found fetched stepped holds))
  | callMissing found fetched stepped | callUnentered found fetched stepped
  | tailMissing found fetched stepped | tailMismatched found fetched stepped
  | constructMissing found fetched stepped | constructUnentered found fetched stepped =>
    have updated := stepKeeps found fetched stepped holds
    exact ⟨updated, leaveKeeps _ _ updated⟩
  | tailUnchecked found fetched stepped | tailUnentered found fetched stepped
  | returnUnchecked found fetched stepped =>
    exact ⟨leaveKeeps _ _ (stepKeeps found fetched stepped holds),
      leaveKeeps _ _ (stepKeeps found fetched stepped holds)⟩
  | returned found fetched stepped =>
    exact leaveKeeps _ _ (stepKeeps found fetched stepped holds)
  | called found fetched stepped _ enter _ _ childIH ih
  | constructed found fetched stepped _ enter _ _ _ childIH ih =>
    exact ih (childIH (enterKeeps enter (stepKeeps found fetched stepped holds)))
  | callFaulted found fetched stepped _ enter _ recovered childIH
  | constructFaulted found fetched stepped _ enter _ recovered childIH =>
    have child := childIH (enterKeeps enter (stepKeeps found fetched stepped holds))
    rcases recover_error_state recovered with rfl | ⟨same, unwound⟩
    · exact ⟨child.1, leaveKeeps _ _ child.2⟩
    · exact ⟨same ▸ child.2, unwound ▸ leaveKeeps _ _ child.2⟩
  | callCaught found fetched stepped _ enter _ recovered _ childIH ih
  | constructCaught found fetched stepped _ enter _ recovered _ childIH ih =>
    exact ih (handleKeeps (recover_ok_effect recovered)
      (childIH (enterKeeps enter (stepKeeps found fetched stepped holds))).2)
  | constructValued found fetched stepped _ enter _ _ childIH
  | constructUnloaded found fetched stepped _ enter _ _ childIH =>
    have child := childIH (enterKeeps enter (stepKeeps found fetched stepped holds))
    exact ⟨child, leaveKeeps _ _ child⟩
  | tailed found fetched stepped _ _ _ enter _ ih =>
    exact ih (enterKeeps enter
      (leaveKeeps _ _ (stepKeeps found fetched stepped holds)))
#print axioms OutcomeTrace.preserves

/-- A run never lowers the identity counter, in the memory it ends in and in both memories a
    fault leaves. -/
theorem OutcomeTrace.nextIdentity_le {program : CIL.Program} {fuel method pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {memory : Memory}
    {outcome : Except FaultState (Memory × List Value)}
    (trace : OutcomeTrace program fuel method pc args frame stack memory outcome) :
    OutcomeHolds (fun after => memory.nextIdentity ≤ after.nextIdentity) outcome :=
  trace.preserves (property := fun after => memory.nextIdentity ≤ after.nextIdentity)
    (fun _ _ stepped grown =>
      Nat.le_trans grown (step_effect _ _ _ _ _ _ _ _ stepped).allocations.next)
    (fun frame after grown => (leaveFrame_nextIdentity frame after).symm ▸ grown)
    (fun entered grown => Nat.le_trans grown (enterFrame_setup _ _ _ _ _ entered).fresh.1.next)
    (fun entered grown => Nat.le_trans grown entered.allocations.next)
    (Nat.le_refl _)
#print axioms OutcomeTrace.nextIdentity_le

/-- Every run from well-formed memory and an issued activation, through caught faults and calls,
    ends in well-formed memory, and a fault leaves well-formed memory and unwound memory. -/
theorem OutcomeTrace.wellFormed {program : CIL.Program} {fuel method pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {memory : Memory}
    {outcome : Except FaultState (Memory × List Value)}
    (trace : OutcomeTrace program fuel method pc args frame stack memory outcome)
    (formed : memory.WellFormed) (issued : frame.activation ≤ memory.nextIdentity) :
    OutcomeHolds Memory.WellFormed outcome := by
  induction trace with
  | exhausted | missing => exact ⟨formed, leaveFrame_preserves_wellFormed _ _ formed⟩
  | faulted _ _ _ recovered =>
    rcases recover_error_state recovered with rfl | ⟨same, unwound⟩
    · exact ⟨formed, leaveFrame_preserves_wellFormed _ _ formed⟩
    · exact ⟨same ▸ formed, unwound ▸ leaveFrame_preserves_wellFormed _ _ formed⟩
  | caught _ _ _ recovered _ ih =>
    have entered := recover_ok_effect recovered
    exact ih (entered.wellFormed formed)
      (by rw [(recover_ok_frame recovered).1]; exact Nat.le_trans issued entered.allocations.next)
  | next _ _ stepped _ ih =>
    exact ih (step_preserves_wellFormed _ _ _ _ _ _ _ _ formed stepped issued)
      (step_activation_issued stepped issued)
  | raised _ _ stepped recovered =>
    have updated := step_preserves_wellFormed _ _ _ _ _ _ _ _ formed stepped issued
    rcases recover_error_state recovered with rfl | ⟨same, unwound⟩
    · exact ⟨updated, leaveFrame_preserves_wellFormed _ _ updated⟩
    · exact ⟨same ▸ updated, unwound ▸ leaveFrame_preserves_wellFormed _ _ updated⟩
  | raiseCaught _ _ stepped recovered _ ih =>
    have entered := recover_ok_effect recovered
    exact ih (entered.wellFormed (step_preserves_wellFormed _ _ _ _ _ _ _ _ formed stepped issued))
      (by
        rw [(recover_ok_frame recovered).1]
        exact Nat.le_trans (step_activation_issued stepped issued) entered.allocations.next)
  | callMissing _ _ stepped | callUnentered _ _ stepped
  | tailMissing _ _ stepped | tailMismatched _ _ stepped
  | constructMissing _ _ stepped | constructUnentered _ _ stepped =>
    have updated := step_preserves_wellFormed _ _ _ _ _ _ _ _ formed stepped issued
    exact ⟨updated, leaveFrame_preserves_wellFormed _ _ updated⟩
  | tailUnchecked _ _ stepped | tailUnentered _ _ stepped
  | returnUnchecked _ _ stepped =>
    have updated := step_preserves_wellFormed _ _ _ _ _ _ _ _ formed stepped issued
    exact ⟨leaveFrame_preserves_wellFormed _ _ updated,
      leaveFrame_preserves_wellFormed _ _ updated⟩
  | returned _ _ stepped =>
    exact leaveFrame_preserves_wellFormed _ _
      (step_preserves_wellFormed _ _ _ _ _ _ _ _ formed stepped issued)
  | called _ _ stepped _ enter childTrace _ childIH ih
  | constructed _ _ stepped _ enter childTrace _ _ childIH ih =>
    have updated := step_preserves_wellFormed _ _ _ _ _ _ _ _ formed stepped issued
    have child := childIH (enterFrame_preserves_wellFormed _ _ _ _ _ updated enter)
      (enterFrame_issued enter)
    exact ih child (Nat.le_trans (step_activation_issued stepped issued)
      (Nat.le_trans (enterFrame_setup _ _ _ _ _ enter).fresh.1.next childTrace.nextIdentity_le))
  | callFaulted _ _ stepped _ enter _ recovered childIH
  | constructFaulted _ _ stepped _ enter _ recovered childIH =>
    have updated := step_preserves_wellFormed _ _ _ _ _ _ _ _ formed stepped issued
    have child := childIH (enterFrame_preserves_wellFormed _ _ _ _ _ updated enter)
      (enterFrame_issued enter)
    rcases recover_error_state recovered with rfl | ⟨same, unwound⟩
    · exact ⟨child.1, leaveFrame_preserves_wellFormed _ _ child.2⟩
    · exact ⟨same ▸ child.2, unwound ▸ leaveFrame_preserves_wellFormed _ _ child.2⟩
  | callCaught _ _ stepped _ enter childTrace recovered _ childIH ih
  | constructCaught _ _ stepped _ enter childTrace recovered _ childIH ih =>
    have updated := step_preserves_wellFormed _ _ _ _ _ _ _ _ formed stepped issued
    have child := childIH (enterFrame_preserves_wellFormed _ _ _ _ _ updated enter)
      (enterFrame_issued enter)
    have entered := recover_ok_effect recovered
    refine ih (entered.wellFormed child.2) ?_
    rw [(recover_ok_frame recovered).1]
    exact Nat.le_trans (step_activation_issued stepped issued)
      (Nat.le_trans (enterFrame_setup _ _ _ _ _ enter).fresh.1.next
        (Nat.le_trans childTrace.nextIdentity_le.2 entered.allocations.next))
  | constructValued _ _ stepped _ enter _ _ childIH
  | constructUnloaded _ _ stepped _ enter _ _ childIH =>
    have updated := step_preserves_wellFormed _ _ _ _ _ _ _ _ formed stepped issued
    have child := childIH (enterFrame_preserves_wellFormed _ _ _ _ _ updated enter)
      (enterFrame_issued enter)
    exact ⟨child, leaveFrame_preserves_wellFormed _ _ child⟩
  | tailed _ _ stepped _ _ _ enter _ ih =>
    exact ih (enterFrame_preserves_wellFormed _ _ _ _ _ (leaveFrame_preserves_wellFormed _ _
      (step_preserves_wellFormed _ _ _ _ _ _ _ _ formed stepped issued)) enter)
      (enterFrame_issued enter)
#print axioms OutcomeTrace.wellFormed

/-- A successful run, including all nested calls, caught faults and frame teardowns, ends in
    well-formed memory. -/
theorem run_preserves_wellFormed (program : CIL.Program) (fuel method pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (m final : Memory)
    (values : List Value) (hm : m.WellFormed)
    (h : run program fuel method pc args frame stack m = .ok (final, values))
    (issued : frame.activation ≤ m.nextIdentity) : final.WellFormed := by
  exact (run_ok_trace h).wellFormed hm issued

#print axioms run_preserves_wellFormed

/-- A successful invocation ends in well-formed memory. -/
theorem invoke_preserves_wellFormed (program : CIL.Program) (fuel method : Nat)
    (args values : List Value) (m final : Memory) (hm : m.WellFormed)
    (h : invoke program fuel method args m = .ok (final, values)) : final.WellFormed := by
  obtain ⟨_, _, _, _, _, _, setup, executed⟩ := invoke_success_setup h
  exact run_preserves_wellFormed _ _ _ _ _ _ _ _ _ _
    (enterFrame_preserves_wellFormed _ _ _ _ _ hm setup) executed (enterFrame_issued setup)

#print axioms invoke_preserves_wellFormed

end CIL.Safety
