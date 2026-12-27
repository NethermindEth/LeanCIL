import CIL.Safety.Execution
import CIL.Safety.ExternalEffects

/-!
# Contract-backed external execution

An explicitly admitted external call delegates its effect to a supplied model. Ordinary CIL
instructions retain the checked step and exception-handler semantics. A blocked call preserves
its continuation and is not a normal return or a runtime exception.
-/

namespace CIL.Safety.External
open CIL.Extraction

/-- One activation, including the original CIL program counter and finally resumptions. -/
structure Activation where
  method : Nat
  pc : Nat
  args : List Value
  frame : Frame
  stack : List Argument

/-- The continuation of one thread; callers follow their active callee in the list. -/
inductive Thread where
  | running (activations : List Activation)
  | returned (values : List Value)
  | raised (state : FaultState)

/-- Shared checked memory, external-model state and one selected thread's continuation. -/
structure State (World : Type) where
  memory : Memory
  world : World
  thread : Thread

/-- A pending effect is distinguished from an executable continuation and a settled result. -/
inductive Progress (World : Type) where
  | advanced (state : State World)
  | blocked (state : State World)
  | settled (state : State World)

/-- The retained state at a prefix, a pending call or a settled execution. -/
def Progress.state : Progress World → State World
  | .advanced state | .blocked state | .settled state => state

/-- Propagate a fault through the original handlers and each caller activation. -/
def unwind (lookup : Nat → Option CIL.Method) (world : World) :
    List Activation → FaultState → State World
  | [], fault => ⟨fault.unwoundMemory, world, .raised fault⟩
  | activation :: callers, fault =>
    match lookup activation.method with
    | none => unwind lookup world callers (fault.unwind activation.frame)
    | some body =>
      match recover activation.method body activation.pc activation.frame fault.unwoundMemory
          (fault.unwind activation.frame) with
      | .ok (pc, stack, frame, memory) =>
        ⟨memory, world, .running
          ({ activation with pc, stack := stack.map Argument.value, frame } :: callers)⟩
      | .error fault => unwind lookup world callers fault

/-- Fault at the active instruction, preserving the exception object for typed handlers. -/
def fail (lookup : Nat → Option CIL.Method) (activation : Activation)
    (callers : List Activation) (memory : Memory) (world : World) (fault : ExecutionFault)
    (object : Option Reference := none) : State World :=
  unwind lookup world (activation :: callers)
    ⟨⟨activation.method, activation.pc, fault⟩, memory, memory, object⟩

/-- Enter the selected compiled method with checked arguments and its original frame metadata. -/
def enter (program : CIL.Program) (method : Nat) (args : List Value) (memory : Memory)
    (world : World) : State World :=
  let invalid := ⟨memory, world,
    Thread.raised ⟨⟨method, 0, .invalidState⟩, memory, memory, none⟩⟩
  match program[method]? with
  | none => invalid
  | some body =>
    match args.mapM (checkedValue memory) with
    | .error fault => ⟨memory, world, .raised ⟨⟨method, 0, fault⟩, memory, memory, none⟩⟩
    | .ok args =>
      match enterFrame body args memory with
      | .error fault => ⟨memory, world, .raised ⟨⟨method, 0, fault⟩, memory, memory, none⟩⟩
      | .ok (frame, memory) => ⟨memory, world, .running [⟨method, 0, args, frame, []⟩]⟩

/-- Ordinary values retain frame checks; symbolic fields retain their metadata identity. -/
def checkedArgument (frame : Frame) (memory : Memory) :
    Argument → ExecutionResult Argument
  | .value contents => (callArgument frame memory contents).map Argument.value
  | .field receiver field => do
    let type ← runtimeTypeOf memory receiver
    if receiver.offset != 0 || !type.lineage.contains field.owner then .error .invalidState
    else pure (.field receiver field)

/-- Form a symbolic scalar field after checking its live receiver and declaring class. -/
def symbolicField (body : CIL.Method) (field : FieldRef) (stack : List Argument)
    (memory : Memory) : ExecutionResult (List Argument) := do
  let .classSlot _ (.word ..) := body.fieldShape field | .error .invalidState
  let .value (.object (.address receiver)) :: rest := stack | .error .invalidState
  let type ← runtimeTypeOf memory receiver
  if receiver.offset != 0 || !type.lineage.contains field.owner then .error .invalidState
  else pure (.field receiver field :: rest)

/-- An external outcome resumes the original caller or meets its original exception handlers. -/
def resumeEffect (program : CIL.Program) (state : State World) (activation : Activation)
    (callers : List Activation) (method : MethodRef) : Effect World → Progress World
  | .blocked memory world => .blocked { state with memory, world }
  | .raised memory world failure object =>
    .advanced (fail (program[·]?) activation callers memory world failure object)
  | .returned memory world values =>
    if values.length != (if method.returnType == .void then 0 else 1) then
      .advanced (fail (program[·]?) activation callers memory world .invalidState)
    else
      match values.mapM (checkedValue memory) with
      | .error failure =>
        .advanced (fail (program[·]?) activation callers memory world failure)
      | .ok values =>
        .advanced ⟨memory, world, .running ({
          activation with
          pc := activation.pc + 1
          stack := values.map Argument.value ++ activation.stack.drop method.argumentCount
        } :: callers)⟩

/-- Execute one original instruction, with external effects supplied only at explicitly admitted
    unlinked static calls. The handler cannot replace a linked managed call or a runtime model. -/
def step (program : CIL.Program) (handler : Handler World) (state : State World) :
    Progress World :=
  match state.thread with
  | .returned _ | .raised _ => .settled state
  | .running [] => .settled ⟨state.memory, state.world,
      .raised ⟨⟨0, 0, .invalidState⟩, state.memory, state.memory, none⟩⟩
  | .running (activation :: callers) =>
    let lookup := fun index => program[index]?
    let fault := fun failure object => Progress.advanced
      (fail lookup activation callers state.memory state.world failure object)
    match lookup activation.method with
    | none => fault .invalidState none
    | some body =>
      match body.code[activation.pc]? with
      | none => fault .invalidState none
      | some instruction =>
        if let .call method callPrefixes := instruction then
          if !callPrefixes.tail && body.linkAt activation.pc == none &&
              body.externalCalls.contains method &&
              (runtimeModel body.environment .call method).isNone then
            if activation.stack.length < method.argumentCount then fault .invalidState none else
            match (activation.stack.take method.argumentCount).reverse.mapM
                (checkedArgument activation.frame state.memory) with
            | .error failure => fault failure none
            | .ok arguments =>
              resumeEffect program state activation callers method
                (handler method arguments state.memory state.world)
          else ordinary program state activation callers body instruction
        else if let .ldflda field := instruction then
          fieldReference program state activation callers body field
        else ordinary program state activation callers body instruction
where
  /-- A symbolic field reference exposes no CLR byte address and no pointer arithmetic. -/
  fieldReference (program : CIL.Program) (state : State World) (activation : Activation)
      (callers : List Activation) (body : CIL.Method) (field : FieldRef) : Progress World :=
    let fault := fun failure => Progress.advanced
      (fail (program[·]?) activation callers state.memory state.world failure)
    if body.externalCalls.isEmpty || !(body.fieldShape field matches .classSlot _ (.word ..)) then
      ordinary program state activation callers body (.ldflda field)
    else
      match symbolicField body field activation.stack state.memory with
      | .error failure => fault failure
      | .ok stack => .advanced ⟨state.memory, state.world, .running
          ({ activation with pc := activation.pc + 1, stack } :: callers)⟩

  /-- Ordinary instructions use the same checked step and unwind functions as CIL invocation. -/
  ordinary (program : CIL.Program) (state : State World) (activation : Activation)
      (callers : List Activation) (body : CIL.Method) (instruction : CIL.Instruction) :
      Progress World :=
    let lookup := fun index => program[index]?
    let fault := fun failure object => Progress.advanced
      (fail lookup activation callers state.memory state.world failure object)
    let (stack, symbolic) := Argument.splitValues activation.stack
    if !symbolic.isEmpty && (instruction matches .leave _) then
      fault (.unsupported "Symbolic class field cannot cross leave") none
    else
      match CIL.Safety.step body instruction activation.pc activation.args activation.frame
          stack state.memory with
      | .error failure => fault failure (thrownReference state.memory instruction stack)
      | .ok (.next pc stack frame memory) =>
        .advanced ⟨memory, state.world, .running
          ({ activation with
            pc, stack := stack.map Argument.value ++ symbolic, frame } :: callers)⟩
      | .ok (.raise location object frame memory) =>
        .advanced (unwind lookup state.world ({ activation with frame } :: callers)
          ⟨location, memory, memory, object⟩)
      | .ok (.call callee arguments rest memory) =>
        match lookup callee with
        | none => fault .invalidState none
        | some child =>
          match enterFrame child arguments memory with
          | .error failure => fault failure none
          | .ok (frame, memory) =>
            .advanced ⟨memory, state.world, .running
              (⟨callee, 0, arguments, frame, []⟩ ::
                { activation with stack := rest.map Argument.value ++ symbolic } :: callers)⟩
      | .ok (.returned values memory) =>
        if !symbolic.isEmpty then
          fault (.unsupported "Symbolic class field cannot escape as a return value") none else
        let memory := leaveFrame activation.frame memory
        match values.mapM (checkedValue memory) with
        | .error failure => .advanced (fail lookup activation callers memory state.world failure)
        | .ok values =>
          match callers with
          | [] => .advanced ⟨memory, state.world, .returned values⟩
          | caller :: rest =>
            .advanced ⟨memory, state.world,
              .running (
                { caller with
                  pc := caller.pc + 1
                  stack := values.map Argument.value ++ caller.stack } :: rest)⟩
      | .ok (.tailCall ..) | .ok (.construct ..) =>
        fault (.unsupported
          "External execution does not yet admit tail calls or construction") none

/-- Run a finite prefix. Pending calls stay pending rather than becoming fuel failures. -/
def run (program : CIL.Program) (handler : Handler World) :
    Nat → State World → Progress World
  | 0, state => .advanced state
  | fuel + 1, state =>
    match step program handler state with
    | .advanced next => run program handler fuel next
    | .blocked state => .blocked state
    | .settled state => .settled state

/-- A normal result under an explicitly supplied external interpretation. An unfinished,
    blocked or exceptional execution cannot establish this postcondition. -/
def Ensures (program : CIL.Program) (method : Nat) (World : Type) (handler : Handler World)
    (arguments : List Value) (memory : Memory) (world : World)
    (post : Memory → World → List Value → Prop) : Prop :=
  ∃ fuel final next values,
    run program handler fuel (enter program method arguments memory world) =
      .settled ⟨final, next, .returned values⟩ ∧ post final next values

/-- A state predicate is safe when every checked step and every allowed external effect
    preserves it. The external model and runtime correspondence remain explicit premises. -/
def Preserves (program : CIL.Program) (handler : Handler World) (invariant : State World → Prop) :
    Prop :=
  ∀ state, invariant state →
    match step program handler state with
    | .advanced next | .blocked next | .settled next => invariant next

/-- Unwinding changes checked memory and continuations, never the external model's world. -/
theorem unwind_world (lookup : Nat → Option CIL.Method) (world : World)
    (activations : List Activation) (fault : FaultState) :
    (unwind lookup world activations fault).world = world := by
  induction activations generalizing fault with
  | nil => rfl
  | cons activation callers ih =>
    unfold unwind
    split
    · exact ih _
    · split
      · rfl
      · exact ih _

#print axioms unwind_world

/-- Fault recovery preserves the world supplied by the external interpretation. -/
theorem fail_world (lookup : Nat → Option CIL.Method) (activation : Activation)
    (callers : List Activation) (memory : Memory) (world : World) (fault : ExecutionFault)
    (object : Option Reference) :
    (fail lookup activation callers memory world fault object).world = world :=
  unwind_world lookup world (activation :: callers) _

#print axioms fail_world

/-- An ordinary checked instruction never changes external-model state. -/
theorem ordinary_world (program : CIL.Program) (state : State World)
    (activation : Activation) (callers : List Activation) (body : CIL.Method)
    (instruction : CIL.Instruction) :
    match step.ordinary program state activation callers body instruction with
    | .advanced next | .blocked next | .settled next => next.world = state.world := by
  unfold step.ordinary
  dsimp only
  cases converted : Argument.splitValues activation.stack with
  | mk stack symbolic =>
    simp only at *
    by_cases leaving : (!symbolic.isEmpty && (instruction matches .leave _)) = true
    · simp only [leaving, ite_true]
      exact fail_world _ _ _ _ _ _ _
    · simp only [leaving, Bool.false_eq_true, ite_false]
      cases checked : CIL.Safety.step body instruction activation.pc activation.args
          activation.frame stack state.memory with
      | error failure => exact fail_world _ _ _ _ _ _ _
      | ok action =>
        cases action with
        | next => rfl
        | raise => exact unwind_world _ _ _ _
        | call callee arguments rest memory =>
          cases found : program[callee]? with
          | none => simp [found, fail_world]
          | some child =>
            cases entered : enterFrame child arguments memory <;> simp [found, entered, fail_world]
        | returned values memory =>
          by_cases pending : (!symbolic.isEmpty) = true
          · simp only [pending, ite_true]
            exact fail_world _ _ _ _ _ _ _
          · simp only [pending, Bool.false_eq_true, ite_false]
            cases returned : values.mapM (checkedValue (leaveFrame activation.frame memory)) with
            | error failure => simp only [fail_world]
            | ok values => cases callers <;> rfl
        | tailCall => exact fail_world _ _ _ _ _ _ _
        | construct => exact fail_world _ _ _ _ _ _ _

#print axioms ordinary_world

/-- Forming a symbolic field reference changes only the continuation, never external state. -/
theorem fieldReference_world (program : CIL.Program) (state : State World)
    (activation : Activation) (callers : List Activation) (body : CIL.Method) (field : FieldRef) :
    match step.fieldReference program state activation callers body field with
    | .advanced next | .blocked next | .settled next => next.world = state.world := by
  unfold step.fieldReference
  dsimp only
  by_cases ordinary : (body.externalCalls.isEmpty ||
      !(body.fieldShape field matches .classSlot _ (.word ..))) = true
  · simp only [ordinary, ite_true]
    exact ordinary_world _ _ _ _ _ _
  · simp only [ordinary, Bool.false_eq_true, ite_false]
    cases formed : symbolicField body field activation.stack state.memory with
    | error failure => exact fail_world _ _ _ _ _ _ _
    | ok stack => rfl

#print axioms fieldReference_world

/-- Checked continuation and exception recovery retain every invariant of the effect's world. -/
theorem resumeEffect_preserves (program : CIL.Program) (state : State World)
    (activation : Activation) (callers : List Activation) (method : MethodRef)
    (invariant : World → Prop) (effect : Effect World)
    (preserved : match effect with
      | .returned _ next _ | .raised _ next _ _ | .blocked _ next => invariant next) :
    match resumeEffect program state activation callers method effect with
    | .advanced next | .blocked next | .settled next => invariant next.world := by
  cases effect with
  | blocked => exact preserved
  | raised => simpa only [resumeEffect, fail_world] using preserved
  | returned memory world values =>
    unfold resumeEffect
    dsimp only
    by_cases arity : values.length = (if method.returnType == .void then 0 else 1)
    · simp only [arity, bne_self_eq_false, Bool.false_eq_true, ite_false]
      cases checked : values.mapM (checkedValue memory) <;>
        simpa only [checked, fail_world] using preserved
    · have wrong : (values.length != (if method.returnType == .void then 0 else 1)) = true :=
        bne_iff_ne.mpr arity
      rw [ite_eq_left wrong]
      simpa only [fail_world] using preserved

#print axioms resumeEffect_preserves

/-- The generic runner composes any proved external-world invariant with unchanged CIL steps. -/
theorem step_preserves_world (program : CIL.Program) (handler : Handler World)
    (invariant : World → Prop) (preserves : handler.Preserves invariant) :
    Preserves program handler (fun state => invariant state.world) := by
  intro state initial
  have ordinarySafe (activation : Activation) (callers : List Activation)
      (body : CIL.Method) (instruction : CIL.Instruction) :
      match step.ordinary program state activation callers body instruction with
      | .advanced next | .blocked next | .settled next => invariant next.world := by
    have same := ordinary_world program state activation callers body instruction
    cases equation : step.ordinary program state activation callers body instruction <;>
      simp only [equation] at same ⊢ <;> simpa only [same] using initial
  change match step program handler state with
    | .advanced next | .blocked next | .settled next => invariant next.world
  cases thread : state.thread with
  | returned values => simpa only [step, thread] using initial
  | raised fault => simpa only [step, thread] using initial
  | running activations =>
    cases activations with
    | nil => simpa only [step, thread] using initial
    | cons activation callers =>
      cases found : program[activation.method]? with
      | none => simpa only [step, thread, found, fail_world] using initial
      | some body =>
        cases fetched : body.code[activation.pc]? with
        | none => simpa only [step, thread, found, fetched, fail_world] using initial
        | some instruction =>
          cases instruction <;> try
            (simpa only [step, thread, found, fetched] using
              ordinarySafe activation callers body _)
          case ldflda field =>
            have same := fieldReference_world program state activation callers body field
            simp only [step, thread, found, fetched]
            cases equation : step.fieldReference program state activation callers body field <;>
              simp only [equation] at same ⊢ <;> simpa only [same] using initial
          case call method callPrefixes =>
            simp only [step, thread, found, fetched]
            by_cases external : (!callPrefixes.tail && body.linkAt activation.pc == none &&
                body.externalCalls.contains method &&
                (runtimeModel body.environment .call method).isNone) = true
            · simp only [external, ite_true]
              by_cases short : activation.stack.length < method.argumentCount
              · simpa only [short, ite_true, fail_world] using initial
              · simp only [short, ite_false]
                cases checked : (activation.stack.take method.argumentCount).reverse.mapM
                    (checkedArgument activation.frame state.memory) with
                | error failure => simpa only [checked, fail_world] using initial
                | ok arguments =>
                  simpa only [checked] using
                    resumeEffect_preserves program state activation callers
                      method invariant _ (preserves method arguments _ _ initial)
            · simpa only [external, Bool.false_eq_true, ite_false] using
                ordinarySafe activation callers body (.call method callPrefixes)

#print axioms step_preserves_world

/-- Step preservation implies safety of every finite prefix, without a termination premise. -/
theorem run_preserves (program : CIL.Program) (handler : Handler World)
    (invariant : State World → Prop) (preserves : Preserves program handler invariant)
    (fuel : Nat) (state : State World) (initial : invariant state) :
    match run program handler fuel state with
    | .advanced next | .blocked next | .settled next => invariant next := by
  induction fuel generalizing state with
  | zero => exact initial
  | succ fuel ih =>
    have next := preserves state initial
    unfold run
    cases equation : step program handler state <;> simp only [equation] at next ⊢
    · exact ih _ next
    · exact next
    · exact next

#print axioms run_preserves
end CIL.Safety.External
