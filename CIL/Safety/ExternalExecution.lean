import CIL.Safety.Execution
import CIL.Safety.ExternalEffects
import CIL.Extraction.CallAdmission

/-!
# External requests in checked execution

The shared executor owns managed calls, returns, constructors and exception recovery.
This backend supplies checked symbolic operands and suspends at explicitly declared external
calls. Consumer handlers interpret those requests; blocking retains the same continuation.
-/

namespace CIL.Safety.External
open CIL.Extraction

/-- A completed external call. Blocking supplies no response and cannot advance the caller. -/
inductive Response where
  | returned (memory : Memory) (values : List Value)
  | raised (memory : Memory) (fault : ExecutionFault) (object : Option Reference)

/-- One original call site and the checked arguments its external interpretation receives. -/
structure Request where
  caller : Nat
  pc : Nat
  method : MethodRef
  arguments : List Argument
  memory : Memory

/-- External requests retain the continuation supplied by the shared executor's monad. -/
inductive Computation (Result : Type) where
  | done (value : Result)
  | request (call : Request) (resume : Response → Computation Result)

/-- Return and exception continuations both remain suspended until a response is supplied. -/
def Computation.bind (computation : Computation Input)
    (next : Input → Computation Output) : Computation Output :=
  match computation with
  | .done value => next value
  | .request call resume =>
    .request call (fun response => (resume response).bind next)

instance : Monad Computation where
  pure := .done
  bind := Computation.bind

/-- Checked ordinary arguments and live symbolic fields can be retained across blocking. -/
def checkedArgument (frame : Frame) (memory : Memory) :
    Argument → ExecutionResult Argument
  | .value contents => (callArgument frame memory contents).map Argument.value
  | .field receiver field => do
    let type ← runtimeTypeOf memory receiver
    if receiver.offset != 0 || !type.lineage.contains field.owner then .error .invalidState
    else pure (.field receiver field)

/-- A retained request contains resolved values, so retry checks need no retired frame state. -/
def checkedRetainedArgument (memory : Memory) : Argument → ExecutionResult Argument
  | .value contents => (checkedValue memory contents).map Argument.value
  | .field receiver field => do
    let type ← runtimeTypeOf memory receiver
    if receiver.offset != 0 || !type.lineage.contains field.owner then .error .invalidState
    else pure (.field receiver field)

/-- Form a symbolic scalar field without exposing the class layout's model offset. -/
def symbolicField (body : CIL.Method) (field : FieldRef) (stack : List Argument)
    (memory : Memory) : ExecutionResult (List Argument) := do
  let .classSlot _ (.word ..) := body.fieldShape field | .error .invalidState
  let .value (.object (.address receiver)) :: rest := stack | .error .invalidState
  let type ← runtimeTypeOf memory receiver
  if receiver.offset != 0 || !type.lineage.contains field.owner then .error .invalidState
  else pure (.field receiver field :: rest)

/-- Adapt checked instruction operands only; managed-call orchestration remains in the core. -/
def ordinary (body : CIL.Method) (instruction : CIL.Instruction) (pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Argument) (memory : Memory) :
    ExecutionResult (FrameAction (List Argument)) := do
  let (values, symbolic) := Argument.splitValues stack
  if !symbolic.isEmpty && (instruction matches .leave _) then
    .error (.unsupported "Symbolic class field cannot cross leave")
  else
    let action ← CIL.Safety.step body instruction pc args frame values memory
    if !symbolic.isEmpty && (action matches .tailCall ..) then
      .error (.unsupported "Symbolic class field cannot cross a tail call")
    else if !symbolic.isEmpty && (action matches .returned ..) then
      .error (.unsupported "Symbolic class field cannot escape as a return value")
    else pure (action.mapStack (fun values => values.map Argument.value ++ symbolic))

/-- Completed responses become actions at the original call site, retaining fault memory. -/
def respond (caller pc : Nat) (method : MethodRef) (frame : Frame) (stack : List Argument) :
    Response → ExecutionResult (FrameAction (List Argument))
  | .raised memory fault object =>
    .ok (.raise ⟨caller, pc, fault⟩ object frame memory)
  | .returned memory values =>
    if values.length != (if method.returnType == .void then 0 else 1) then
      .ok (.raise ⟨caller, pc, .invalidState⟩ none frame memory)
    else
      match values.mapM (checkedValue memory) with
      | .error fault => .ok (.raise ⟨caller, pc, fault⟩ none frame memory)
      | .ok values =>
        .ok (.next (pc + 1)
          (values.map Argument.value ++ stack.drop method.argumentCount) frame memory)

/-- Reuse checked call arguments and object validity before interpreting an interface receiver. -/
def effectArguments (method : MethodRef) (frame : Frame) (stack : List Argument)
    (memory : Memory) : ExecutionResult (List Argument) := do
  if stack.length < method.argumentCount then .error .invalidState else pure ()
  let arguments ←
    (stack.take method.argumentCount).reverse.mapM (checkedArgument frame memory)
  if method.hasThis then
    let .value (.object receiver) :: _ := arguments | .error .invalidState
    if ← objectNonNull memory receiver then pure arguments else .error (.thrown .nullReference)
  else pure arguments

/-- A binding interprets only its declared dispatch and target, after builtin-model precedence. -/
def callInstruction (caller : Nat) (body : CIL.Method) (operation : CIL.Instruction)
    (opcode : CallOpcode) (method : MethodRef) (allowed : Bool) (pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Argument) (memory : Memory) :
    Computation (ExecutionResult (FrameAction (List Argument))) :=
  if allowed &&
      body.externalCalls.any (fun binding => binding.matches opcode method (body.linkAt pc)) &&
      (runtimeModel body.environment opcode method).isNone then
    match effectArguments method frame stack memory with
    | .error fault => .done (.error fault)
    | .ok arguments =>
      .request ⟨caller, pc, method, arguments, memory⟩
        (fun response => .done (respond caller pc method frame stack response))
  else .done (ordinary body operation pc args frame stack memory)

/-- Dispatch effects through common bindings; other instructions use the checked step. -/
def instruction (caller : Nat) (body : CIL.Method) (operation : CIL.Instruction) (pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Argument) (memory : Memory) :
    Computation (ExecutionResult (FrameAction (List Argument))) :=
  if let .call method prefixes := operation then
    callInstruction caller body operation .call method (!prefixes.tail)
      pc args frame stack memory
  else if let .callvirt method := operation then
    callInstruction caller body operation .callvirt method true pc args frame stack memory
  else if let .ldflda field := operation then
    if body.externalCalls.isEmpty || !(body.fieldShape field matches .classSlot _ (.word ..)) then
      .done (ordinary body operation pc args frame stack memory)
    else
      .done (do
        let next ← symbolicField body field stack memory
        pure (.next (pc + 1) next frame memory))
  else .done (ordinary body operation pc args frame stack memory)

/-- The external operand adapter uses the same managed execution core as ordinary invocation. -/
def backend : ExecutionBackend (List Argument) Computation :=
  { empty := []
    ofValues := List.map Argument.value
    pushValues := fun values rest => values.map Argument.value ++ rest
    instruction
    thrownReference := fun memory operation stack =>
      CIL.Safety.thrownReference memory operation (Argument.splitValues stack).1 }

/-- A blocked call retains its exact source site, current memory and unexecuted continuation. -/
structure Pending (World : Type) where
  call : Request
  world : World
  continuation : Response → Computation (Except FaultState (Memory × List Value))

/-- Normal return, exceptional exit and blocking are distinct observations. -/
inductive Outcome (World : Type) where
  | returned (memory : Memory) (world : World) (values : List Value)
  | raised (world : World) (fault : FaultState)
  | blocked (pending : Pending World)

/-- The consumer's world at any stopped or completed observation. -/
def Outcome.world : Outcome World → World
  | .returned _ world _ | .raised world _ => world
  | .blocked pending => pending.world

/-- Returned memory, fully unwound fault memory, or the memory retained by a pending call. -/
def Outcome.memory : Outcome World → Memory
  | .returned memory _ _ => memory
  | .raised _ fault => fault.unwoundMemory
  | .blocked pending => pending.call.memory

/-- Interpret requests, preserving the shared executor's suspended return and recovery code. -/
def interpret (handler : Handler World) (world : World) :
    Computation (Except FaultState (Memory × List Value)) → Outcome World
  | .done (.ok (memory, values)) => .returned memory world values
  | .done (.error fault) => .raised world fault
  | .request call continuation =>
    match call.arguments.mapM (checkedRetainedArgument call.memory) with
    | .error fault =>
      interpret handler world (continuation (.raised call.memory fault none))
    | .ok arguments =>
      match handler call.method arguments call.memory world with
      | .returned memory next values =>
        interpret handler next (continuation (.returned memory values))
      | .raised memory next fault object =>
        interpret handler next (continuation (.raised memory fault object))
      | .blocked memory next =>
        .blocked ⟨{ call with arguments, memory }, next, continuation⟩

/-- Retry the same pending call, rechecking retained arguments against its current memory. -/
def resume (handler : Handler World) (pending : Pending World) : Outcome World :=
  interpret handler pending.world (.request pending.call pending.continuation)

/-- Checked entry, managed calls, frame retirement and recovery all use the shared core. -/
def computation (program : CIL.Program) (fuel method : Nat) (arguments : List Value)
    (memory : Memory) : Computation (Except FaultState (Memory × List Value)) :=
  (invokeExecution backend (program[·]?) fuel method arguments memory).run

/-- Execute the selected compiled method with explicit consumer interpretations. -/
def invoke (program : CIL.Program) (handler : Handler World) (fuel method : Nat)
    (arguments : List Value) (memory : Memory) (world : World) : Outcome World :=
  interpret handler world (computation program fuel method arguments memory)

/-- A finite checked execution returns normally and satisfies the selected postcondition.
    Blocking, fuel exhaustion and exceptional outcomes cannot establish this contract. -/
def Ensures (program : CIL.Program) (method : Nat) (World : Type) (handler : Handler World)
    (arguments : List Value) (memory : Memory) (world : World)
    (post : Memory → World → List Value → Prop) : Prop :=
  ∃ fuel final next values,
    invoke program handler fuel method arguments memory world =
      .returned final next values ∧ post final next values

/-- Every interpreted request preserves the world invariant, including faults and blocking. -/
theorem interpret_preserves (handler : Handler World) (invariant : World → Prop)
    (preserves : handler.Preserves invariant)
    (execution : Computation (Except FaultState (Memory × List Value)))
    (world : World) (valid : invariant world) :
    invariant (interpret handler world execution).world := by
  induction execution generalizing world with
  | done result => cases result <;> simp [interpret, Outcome.world, valid]
  | request call continuation ih =>
    unfold interpret
    split
    · exact ih _ world valid
    · rename_i arguments checked
      have kept := preserves call.method arguments call.memory world valid
      cases effect : handler call.method arguments call.memory world with
      | returned memory next values =>
        simp only [effect] at kept ⊢
        exact ih _ next kept
      | raised memory next fault object =>
        simp only [effect] at kept ⊢
        exact ih _ next kept
      | blocked memory next =>
        simpa [effect, Outcome.world] using kept

#print axioms interpret_preserves

/-- Checked execution cannot change the consumer world except through its declared handlers. -/
theorem invoke_preserves (program : CIL.Program) (handler : Handler World)
    (invariant : World → Prop) (preserves : handler.Preserves invariant)
    (fuel method : Nat) (arguments : List Value) (memory : Memory) (world : World)
    (valid : invariant world) :
    invariant (invoke program handler fuel method arguments memory world).world :=
  interpret_preserves handler invariant preserves _ world valid

#print axioms invoke_preserves

/-- Retrying a blocked call preserves the same world invariant as its first interpretation. -/
theorem resume_preserves (handler : Handler World) (invariant : World → Prop)
    (preserves : handler.Preserves invariant) (pending : Pending World)
    (valid : invariant pending.world) :
    invariant (resume handler pending).world :=
  interpret_preserves handler invariant preserves _ pending.world valid

#print axioms resume_preserves

end CIL.Safety.External
