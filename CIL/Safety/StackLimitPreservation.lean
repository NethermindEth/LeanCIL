import CIL.Safety.ExecutionInvariants
import CIL.Safety.MethodContract

/-!
# Execution keeps the stack limit

`Memory.stackLimit` is the caller's per-activation quota for `localloc`. No instruction, frame
entry or frame exit changes it, so a successful run or invocation ends with the limit it started
with. A caller that composes a callee through its contract, then allocates on the stack, takes
the limit of the call's final memory from `CallResult.stackLimit`.
-/

namespace CIL.Safety

/-- Storing a value through a managed reference leaves the stack limit unchanged. -/
theorem storeValue_stackLimit {memory result : Memory} {reference : ManagedReference}
    {value : CIL.Value} (h : storeValue memory reference value = .ok result) :
    result.stackLimit = memory.stackLimit := by
  unfold storeValue at h
  repeat' first
    | solve | exact write_stackLimit (checkedAt_ok (by assumption))
    | solve | exact writeSnapshot_stackLimit (checkedAt_ok (by assumption))
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

/-- Storing a reference field leaves the stack limit unchanged. -/
theorem storeSlot_stackLimit {memory result : Memory} {field : Reference}
    {value : ManagedReference} (h : storeSlot memory field value = .ok result) :
    result.stackLimit = memory.stackLimit := by
  unfold storeSlot at h
  repeat' first
    | rfl
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

/-- Storing an array field leaves the stack limit unchanged. -/
theorem storeArraySlot_stackLimit {memory result : Memory} {field : Reference}
    {view : ArrayView} {element : CIL.ArrayElement}
    (h : storeArraySlot memory field view element = .ok result) :
    result.stackLimit = memory.stackLimit := by
  unfold storeArraySlot at h
  repeat' first
    | rfl
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

/-- Resolving a static field, including its first allocation, leaves the stack limit unchanged. -/
theorem staticReference_stackLimit {descriptor : CIL.StaticDescriptor} {m result : Memory}
    {reference : Reference} (h : staticReference descriptor m = .ok (result, reference)) :
    result.stackLimit = m.stackLimit := by
  unfold staticReference at h
  repeat' first
    | rfl
    | solve | exact allocate_stackLimit (checkedAt_ok (by assumption))
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  rename_i pair allocation
  rcases pair with ⟨identity, memory⟩
  have kept := allocate_stackLimit (checkedAt_ok allocation)
  exact kept

/-- Leaving a frame, which expires its allocations, leaves the stack limit unchanged. -/
theorem leaveFrame_stackLimit (frame : Frame) (m : Memory) :
    (leaveFrame frame m).stackLimit = m.stackLimit := by
  unfold leaveFrame
  generalize frame.owned = ids
  induction ids generalizing m with
  | nil => rfl
  | cons id ids ih => exact ih (expire m id)

/-- An ordinary instruction's memory effect leaves the stack limit unchanged. -/
theorem InstructionEffect.stackLimit {m result : Memory} (effect : InstructionEffect m result) :
    result.stackLimit = m.stackLimit := by
  cases effect with
  | unchanged => rfl
  | write h => exact write_stackLimit h
  | snapshot h => exact writeSnapshot_stackLimit h
  | slot h => exact storeSlot_stackLimit h
  | arraySlot h => exact storeArraySlot_stackLimit h
  | spanField h =>
    obtain ⟨-, rfl⟩ := storeSpanField_ok h
    rfl

/-- A static-memory instruction's effect leaves the stack limit unchanged. -/
theorem StaticInstructionEffect.stackLimit {body : CIL.Method} {m result : Memory}
    (effect : StaticInstructionEffect body m result) : result.stackLimit = m.stackLimit := by
  cases effect with
  | ordinary effect => exact effect.stackLimit
  | reference _ h => exact staticReference_stackLimit h

/-- An array allocation leaves the stack limit unchanged. -/
theorem ArrayAllocationEffect.stackLimit {memory result : Memory} {view : ArrayView}
    (effect : ArrayAllocationEffect memory view result) : result.stackLimit = memory.stackLimit := by
  cases effect with
  | fresh _ _ allocation =>
    have kept := allocate_stackLimit allocation
    exact kept

/-- An object allocation leaves the stack limit unchanged. -/
theorem ObjectAllocationEffect.stackLimit {memory result : Memory} {type : RuntimeType}
    {object : Reference} (effect : ObjectAllocationEffect memory type object result) :
    result.stackLimit = memory.stackLimit := by
  induction effect with
  | fresh _ allocation initialized =>
    have kept := allocate_stackLimit allocation
    rcases initialized with rfl | ⟨bytes, written⟩
    · exact kept
    · exact (write_stackLimit written).trans kept
  | field _ _ allocation ih =>
    have kept := allocate_stackLimit allocation
    exact kept.trans ih
  | limited _ _ ih => exact ih

/-- Array pool operations and stack probes leave the stack limit unchanged. -/
theorem PoolEffect.stackLimit {before after : Memory} (effect : PoolEffect before after) :
    after.stackLimit = before.stackLimit := by
  cases effect with
  | unchanged | release | probe => rfl
  | rent allocation _ _ _ _ => exact allocation.stackLimit

/-- A `localloc` charges the frame's `stackBytes`, so it leaves the stack limit unchanged. -/
theorem StackAllocationEffect.stackLimit {memory : Memory} {frame final : Frame}
    {reference : ManagedReference} {result : Memory}
    (effect : StackAllocationEffect memory frame reference final result) :
    result.stackLimit = memory.stackLimit := by
  cases effect with
  | empty => rfl
  | fresh allocated initialized =>
    rcases initialized with rfl | written
    · exact allocateHome_stackLimit allocated
    · exact (write_stackLimit written).trans (allocateHome_stackLimit allocated)

/-- Every checked step effect leaves the stack limit unchanged. -/
theorem StepEffect.stackLimit {body : CIL.Method} {site : Nat} {operation : CIL.Instruction}
    {frame final : Frame} {m result : Memory}
    (effect : StepEffect body site operation frame m final result) :
    result.stackLimit = m.stackLimit := by
  cases effect with
  | arrayAllocation effect => exact effect.stackLimit
  | arrayCopy effect copied => exact copied.stackLimit.trans effect.stackLimit
  | pool effect => exact effect.stackLimit
  | objectAllocation effect => exact effect.stackLimit
  | stackAllocation effect => exact effect.stackLimit
  | memory effect => exact effect.stackLimit
  | store _ stored => exact storeLocal_stackLimit stored
  | valueHome allocated stored =>
    exact (storeValue_stackLimit stored).trans (allocateHome_stackLimit allocated)
  | localHome allocated stored =>
    exact (storeLocal_stackLimit stored).trans (allocateHome_stackLimit allocated)
  | holderHome allocated =>
    have preserved := allocateHome_stackLimit allocated
    exact preserved
  | resume => rfl
  | collection _ => rfl
  | collectionAllocation effect _ => exact effect.stackLimit

/-- A successful step leaves the stack limit unchanged. -/
theorem step_preserves_stackLimit (body : CIL.Method) (operation : CIL.Instruction) (pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (m : Memory)
    (action : FrameAction) (h : step body operation pc args frame stack m = .ok action) :
    action.memory.stackLimit = m.stackLimit :=
  (step_effect _ _ _ _ _ _ _ _ h).stackLimit

/-- Entering a frame leaves the stack limit unchanged. -/
theorem enterFrame_stackLimit {body : CIL.Method} {args : List Value} {m result : Memory}
    {frame : Frame} (h : enterFrame body args m = .ok (frame, result)) :
    result.stackLimit = m.stackLimit :=
  (enterFrame_setup _ _ _ _ _ h).stackLimit

/-- A successful run, through nested calls, caught faults and frame exits, ends with the stack
    limit it started with. -/
theorem run_preserves_stackLimit (program : CIL.Program) (fuel method pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (m final : Memory)
    (values : List Value)
    (h : run program fuel method pc args frame stack m = .ok (final, values)) :
    final.stackLimit = m.stackLimit := by
  have kept := (run_ok_trace h).preserves (property := fun memory => memory.stackLimit = m.stackLimit)
    (fun _ _ stepped same => (step_preserves_stackLimit _ _ _ _ _ _ _ _ stepped).trans same)
    (fun frame memory same => (leaveFrame_stackLimit frame memory).trans same)
    (fun enter same => (enterFrame_stackLimit enter).trans same)
    (fun handled same => by
      cases handled with
      | unchanged => exact same
      | object created => exact created.stackLimit.trans same) rfl
  exact kept

/-- A successful invocation ends with the stack limit it started with. -/
theorem invoke_preserves_stackLimit (program : CIL.Program) (fuel method : Nat)
    (args values : List Value) (m final : Memory)
    (h : invoke program fuel method args m = .ok (final, values)) :
    final.stackLimit = m.stackLimit := by
  obtain ⟨_, _, _, _, _, _, setup, executed⟩ := invoke_success_setup h
  exact (run_preserves_stackLimit _ _ _ _ _ _ _ _ _ _ executed).trans (enterFrame_stackLimit setup)

/-- A call composed through a contract leaves the caller's stack limit as it was. -/
theorem CallResult.stackLimit {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {callee : Nat} {input : Input} {initial final : Memory}
    {output : Output} (call : CallResult c program callee input initial final output) :
    final.stackLimit = initial.stackLimit :=
  let ⟨_, invoked⟩ := call.invoked
  invoke_preserves_stackLimit _ _ _ _ _ _ _ invoked

#print axioms storeValue_stackLimit
#print axioms storeSlot_stackLimit
#print axioms storeArraySlot_stackLimit
#print axioms staticReference_stackLimit
#print axioms leaveFrame_stackLimit
#print axioms InstructionEffect.stackLimit
#print axioms StaticInstructionEffect.stackLimit
#print axioms ArrayAllocationEffect.stackLimit
#print axioms ObjectAllocationEffect.stackLimit
#print axioms PoolEffect.stackLimit
#print axioms StackAllocationEffect.stackLimit
#print axioms StepEffect.stackLimit
#print axioms step_preserves_stackLimit
#print axioms enterFrame_stackLimit
#print axioms run_preserves_stackLimit
#print axioms invoke_preserves_stackLimit
#print axioms CallResult.stackLimit

end CIL.Safety
