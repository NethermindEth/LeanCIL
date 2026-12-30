import CIL.Safety.Execution
import CIL.Extraction.Generics

/-!
# Resumable calls to imported methods

An interpretation supplies responses at existing direct import slots. The checked step has
already resolved the link and formed its arguments. Neither a request nor a response supplies
a proof of the imported contract.
-/

namespace CIL.Safety.Resumable
open CIL.Extraction

/-- A call suspended at its original instruction, with the slot and checked arguments. -/
structure Request where
  caller : Nat
  pc : Nat
  index : Nat
  slot : ImportSlot
  method : MethodRef
  arguments : List Value
  memory : Memory

/-- A completed call either returns or raises at its caller's instruction. -/
inductive Response where
  | returned (memory : Memory) (values : List Value)
  | raised (memory : Memory) (fault : ExecutionFault)

/-- A finite execution with a continuation for each unanswered call. -/
inductive Computation (α : Type) where
  | done (result : α)
  | request (call : Request) (continueWith : Response → Computation α)

/-- A suspended call postpones the rest of the enclosing execution, including recovery. -/
def Computation.bind (run : Computation α) (next : α → Computation β) : Computation β :=
  match run with
  | .done result => next result
  | .request call resume => .request call (fun answer => (resume answer).bind next)

instance : Monad Computation where
  pure := .done
  bind := Computation.bind

/-- Primitive arguments and results use the declared integer stack width. -/
private def primitiveFits : PrimitiveType → Value → Bool
  | kind, .scalar (.i32 _) =>
    (kind matches .boolean | .char | .sbyte | .byte | .int16 | .uint16 | .int32 | .uint32)
  | kind, .scalar (.i64 _) => (kind matches .int64 | .uint64 | .intPtr | .uintPtr)
  | _, _ => false

/-- A response supplies exactly one primitive result or no value for void. -/
private def resultFits : TypeExpr → List Value → Bool
  | .void, [] => true
  | .primitive kind, [value] => primitiveFits kind value
  | _, _ => false

/-- Responses continue the original frame; faults follow its normal exception path. -/
private def respond (call : Request) (frame : Frame) (rest : List Value) :
    Response → ExecutionResult FrameAction
  | .raised memory fault => .ok (.raise ⟨call.caller, call.pc, fault⟩ none frame memory)
  | .returned memory values =>
    if resultFits call.method.returnType values then
      match returnFrom (declaredNarrow [] call.method.returnType) call.slot.returnsValue
          values memory with
      | .ok (.returned checked updated) =>
        .ok (.next (call.pc + 1) (checked ++ rest) frame updated)
      | _ => .error .invalidState
    else .error .invalidState

/-- The checked step has formed the object reference. Enter additionally needs a writable
    and readable one-byte flag. A null object remains visible to the static handler. -/
private def monitorArgumentsFit (operation : MonitorOperation) (arguments : List Value)
    (memory : Memory) : Bool :=
  match operation, arguments with
  | .enter, [.object _, .reference (.address flag)] =>
    (access memory flag 1 1 false).isOk && (access memory flag 1 1 true).isOk
  | .exit, [.object _] => true
  | _, _ => false

/-- A static import or an explicitly selected interface call can suspend after its checked step.
    Translation evidence binds the slot identity to the source bytes. -/
private def request? (count : Nat) (imports : List ImportSlot) (caller pc : Nat)
    (operation : Instruction) (target : Nat) (arguments : List Value) (memory : Memory) :
    Option Request := do
  guard (count ≤ target)
  let index := target - count
  let slot ← imports[index]?
  let (method, values) ← match operation, arguments with
    | .call method prefixes, _ => do
      guard (!prefixes.tail && prefixes.constrained.isNone &&
        !method.hasThis && !slot.interfaceEffect)
      pure (method, arguments)
    | .callvirt method, .object (.address _) :: values => do
      guard (slot.interfaceEffect && method.hasThis && method.genericArity == 0)
      pure (method, values)
    | _, _ => none
  let name ← method.name.text?
  let site : CallSite := {
    method, name, declared := method.signature (if method.hasThis then 0x20 else 0),
    target := .external slot.identity,
    typeArguments := method.methodArguments, parameterCount := method.parameters.length,
    returnsValue := method.returnType != .void }
  if method.hasThis then
    guard (validateInterfaceCallWith count (imports[·]?) 0x6F site slot.identity
      target arguments.length)
  else
    guard (validateImportCallWith count (imports[·]?) 0x28 site slot.identity
      target arguments.length)
  if let some monitor := slot.monitorOperation? then
    guard (monitorArgumentsFit monitor values memory)
  else
    guard (method.parameters.zip values |>.all fun (type, value) =>
      match type with
      | .primitive kind => primitiveFits kind value
      | _ => !method.hasThis)
  return ⟨caller, pc, index, slot, method, arguments, memory⟩

/-- Only a successful call action to an import can suspend. Other steps are unchanged. -/
def backend (count : Nat) (imports : List ImportSlot) : ExecutionBackend Computation :=
  fun caller pc operation frame result =>
    if imports.isEmpty then .done result else
    match result with
    | .ok (.call target arguments rest memory) =>
      match request? count imports caller pc operation target arguments memory with
      | some call => .request call (fun answer => .done (respond call frame rest answer))
      | none => .done result
    | _ => .done result

/-- The remaining checked execution, including any enclosing managed callers. -/
abbrev Execution := Computation (Except FaultState (Memory × List Value))

/-- Start a checked invocation using the program and its corresponding import table. -/
def invoke (program : Program) (imports : List ImportSlot) (fuel method : Nat)
    (arguments : List Value) (memory : Memory) : Execution :=
  (invokeExecution (backend program.length imports) (program[·]?) fuel method arguments memory).run

/-- Answer exactly one request and stop at the next request or final outcome.
    A finished execution or a declined request gives `none`; the input remains reusable. -/
def advance? (execution : Execution) (answer : Request → Option Response) : Option Execution :=
  match execution with
  | .done _ => none
  | .request call continueWith => (answer call).map continueWith

/-- A handler can update its world without completing the current call. -/
abbrev Handler (World : Type) := Request → World → World × Option Response

/-- Interpret up to completion or the first blocked call. A blocked computation can be
    passed back to `resume` with a new world, without re-entering its caller. -/
def resume (handler : Handler World) (world : World) : Execution → World × Execution
  | .done result => (world, .done result)
  | .request call continueWith =>
    match handler call world with
    | (next, none) => (next, .request call continueWith)
    | (next, some answer) => resume handler next (continueWith answer)

/-- With no import slots the shared loop produces exactly the ordinary result at equal fuel. -/
private theorem run_empty (lookup : Nat → Option Method) (count fuel method pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (memory : Memory) :
    (runExecution (backend count []) lookup fuel method pc args frame stack memory).run =
      .done (runFaulting lookup fuel method pc args frame stack memory) := by
  induction fuel generalizing method pc args frame stack memory with
  | zero => rfl
  | succ fuel ih =>
    rw [runExecution, runFaulting_succ]
    cases found : lookup method with
    | none => rfl
    | some body =>
      dsimp only [ExceptT.lift, ExceptT.run, ExceptT.mk,
        ExceptT.bind, ExceptT.bindCont, ExceptT.pure, Bind.bind, Pure.pure, Functor.map,
        liftM, MonadLiftT.monadLift, MonadLift.monadLift, MonadExceptOf.throw, Computation.bind]
      cases fetched : body.code[pc]? with
      | none => rfl
      | some operation =>
        have immediate (result : ExecutionResult FrameAction) :
            backend count [] method pc operation frame result = .done result := rfl
        try dsimp only
        rw [immediate]
        dsimp only [ExceptT.lift, ExceptT.run, ExceptT.mk,
          ExceptT.bind, ExceptT.bindCont, ExceptT.pure, Bind.bind, Pure.pure, Functor.map,
          liftM, MonadLiftT.monadLift, MonadLift.monadLift, MonadExceptOf.throw, Computation.bind]
        dsimp only [ExceptT.run] at ih
        cases checked : step body operation pc args frame stack memory with
        | error fault =>
          try simp only [Computation.bind, ExceptT.bindCont, Function.comp_apply, ih]
          repeat' (split <;> try simp_all only [Except.bind])
          all_goals rfl
        | ok action =>
          cases action <;>
            try simp only [Computation.bind, ExceptT.bindCont, Function.comp_apply, ih]
          all_goals
            repeat' (split <;> try simp_all only [Except.bind, Except.mapError])
            all_goals rfl

#print axioms run_empty

/-- Without imports there is no suspension, even on faults or fuel exhaustion. -/
theorem invoke_empty (program : Program) (fuel method : Nat) (args : List Value)
    (memory : Memory) :
    invoke program [] fuel method args memory =
      .done (invokeFaulting (program[·]?) fuel method args memory) := by
  unfold invoke
  rw [invokeFaulting_eq]
  dsimp only [invokeExecution, ExceptT.lift, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, Bind.bind, Pure.pure, Functor.map, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, MonadExceptOf.throw, Computation.bind]
  have same := run_empty (program[·]?) program.length fuel method 0
  dsimp only [ExceptT.run] at same
  simp only [same]
  repeat' (split <;> try simp_all only [Except.bind, Except.mapError])
  all_goals rfl

#print axioms invoke_empty

end CIL.Safety.Resumable
