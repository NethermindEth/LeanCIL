import CIL.Safety.Execution
import CIL.Extraction.AtomicFields

/-!
# Resumable calls to imported methods

An interpretation supplies responses at existing direct import slots. The checked step has
already resolved the link and formed its arguments. Neither a request nor a response supplies
a proof of the imported contract.
-/

namespace CIL.Safety.Resumable
open CIL.Extraction

/-- A selected field stays paired with the receiver that formed it and its permitted use. -/
structure FieldOperand where
  private mk ::
  field : FieldRef
  receiver : ManagedReference
  operation : AtomicOperation

/-- A call suspended at its original instruction, with the slot and checked arguments. -/
structure Request where
  caller : Nat
  pc : Nat
  index : Nat
  slot : ImportSlot
  method : MethodRef
  arguments : List Value
  memory : Memory
  /-- For a selected atomic operation the first argument is the live object receiver.
      Its field identity and declared type stay separate from ordinary managed pointers. -/
  operand : Option FieldOperand := none

/-- The original field of a selected operation, including its owner and declared type. -/
def Request.field (call : Request) : Option FieldRef :=
  call.operand.map (·.field)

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

/-- The selected signatures operate on one four-byte Int32. -/
private abbrev fieldWidth : Nat := 4

/-- Both operations require an initialized word on the original live receiver. An exchange
    also requires write permission even when the comparison would fail. -/
private def Request.checkedField (call : Request) : ExecutionResult (Reference × W32) := do
  let some operand := call.operand | .error .invalidState
  let .object receiver :: rest := call.arguments | .error .invalidState
  if receiver != operand.receiver || call.slot.atomicOperation? != some operand.operation then
    throw .invalidState
  let fits := match operand.operation, rest with
    | .read, [] | .compareExchange, [.scalar (.i32 _), .scalar (.i32 _)] => true
    | _, _ => false
  let field := operand.field
  if !fits || !atomicField field then throw .invalidState
  let address ← objectFieldAddress call.memory receiver field.owner (objectFieldOffset field.index)
  let .i32 value ← loadValue call.memory (.address address) fieldWidth | .error .invalidState
  if operand.operation == .compareExchange then
    checkedAt (.address address) fieldWidth
      (access call.memory address fieldWidth ordinaryAccessAlignment true)
  return (address, value)

/-- Read the declared Int32 of this request from its checked receiver. -/
def Request.readField (call : Request) : ExecutionResult W32 :=
  Prod.snd <$> call.checkedField

/-- Only a selected compare-exchange can replace the Int32 of its own receiver and field. -/
def Request.writeField (call : Request) (value : W32) : ExecutionResult Memory := do
  if call.slot.atomicOperation? != some .compareExchange then throw .invalidState
  let (address, _) ← call.checkedField
  checkedAt (.address address) fieldWidth
    (write call.memory address (numberBytes value.toNat fieldWidth) ordinaryAccessAlignment)

/-- Recheck the saved arguments, including field and lock permissions, in the current memory. -/
private def Request.revalidate (call : Request) (memory : Memory) : ExecutionResult Request := do
  let arguments ← call.arguments.mapM (checkedValue memory)
  let current := { call with arguments, memory }
  if call.operand.isSome || call.slot.atomicOperation?.isSome then
    let _ ← current.checkedField
  if let some monitor := call.slot.monitorOperation? then
    if !monitorArgumentsFit monitor arguments memory then throw .invalidState
  return current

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
  return { caller, pc, index, slot, method, arguments, memory }

/-- Only a successful call action to an import can suspend. Other steps are unchanged. -/
def backend (count : Nat) (imports : List ImportSlot) : ExecutionBackend Computation :=
  fun caller pc operation frame _ _ result =>
    if imports.isEmpty then .done result else
    match result with
    | .ok (.call target arguments rest memory) =>
      match request? count imports caller pc operation target arguments memory with
      | some call =>
        if call.slot.atomicOperation?.isSome then .done (.error .invalidState)
        else .request call (fun answer => .done (respond call frame rest answer))
      | none => .done result
    | _ => .done result

/-- The receiver remains an object on the ordinary stack until its selected call consumes it.
    Only the expression values above it may change. -/
private structure PendingField where
  operand : FieldOperand
  caller : Nat
  pc : Nat
  target : Nat
  depth : Nat := 0

/-- A field can suspend only at a direct import of this caller, reached through the same
    argument expressions allowed by decoding. The first link for the call pc wins. -/
private def pendingField? (program : Program) (imports : List ImportSlot) (caller address : Nat)
    (field : FieldRef) (receiver : ManagedReference) : Option PendingField := do
  let body ← program[caller]?
  let entry := fun pc => body.code.any (fun op => op.targets.contains pc) ||
    body.handlers.any (fun clause => clause.tryStart == pc || clause.handlerStart == pc)
  body.links.findSome? fun (pc, _) => do
    let .direct target ← body.linkAt pc | none
    guard (program.length ≤ target)
    let slot ← imports[target - program.length]?
    let operation ← slot.atomicOperation?
    let (_, source) ← atomicOperand? (body.code[·]?) entry pc slot
    guard (source == address)
    return { operand := ⟨field, receiver, operation⟩, caller, pc, target }

/-- A symbolic field cannot cross a branch, a managed call, a return or a fault. -/
private abbrev FieldRun := StateT (Option PendingField) Computation

/-- Consume the pending field only at its selected direct import. The ordinary step has
    checked all arguments, including the object in the first argument position. -/
private def fieldCall (count : Nat) (imports : List ImportSlot) (caller pc : Nat)
    (operation : Instruction) (frame : Frame) (held : PendingField)
    (target : Nat) (arguments rest : List Value) (memory : Memory) :
    Computation (ExecutionResult FrameAction × Option PendingField) :=
  let invalid := Computation.done (.error .invalidState, (none : Option PendingField))
  if held.caller != caller || held.pc != pc || held.target != target ||
      arguments.length != held.depth + 1 then invalid else
  match request? count imports caller pc operation target arguments memory with
  | some call =>
    if call.method.genericArity != 0 || call.slot.atomicOperation?.isNone then invalid else
    let call := { call with operand := some held.operand }
    match call.checkedField with
    | .error fault => .done (.error fault, none)
    | .ok _ => .request call (fun answer => .done (respond call frame rest answer, none))
  | none => invalid

/-- Keep one symbolic operand through exactly the argument expressions checked at extraction.
    Faults discard it before normal exception recovery. All other actions use the usual hook. -/
private def fieldBackend (program : Program) (imports : List ImportSlot) :
    ExecutionBackend FieldRun :=
  fun caller pc operation frame stack memory result pending =>
    let count := program.length
    match pending with
    | none =>
      match operation, stack, result with
      | .ldflda field, .object receiver :: _, .error (.unsupported _) =>
        match pendingField? program imports caller pc field receiver with
        | none => .done (result, none)
        | some held =>
          let offset := objectFieldOffset field.index
          match objectFieldAddress memory receiver field.owner offset with
          | .error fault => .done (.error fault, none)
          | .ok _ => .done (.ok (.next (pc + 1) stack frame memory), some held)
      | _, _, _ =>
        (·, none) <$> backend count imports caller pc operation frame stack memory result
    | some held =>
      match result with
      | .error fault => .done (.error fault, none)
      | .ok (.call target arguments rest updated) =>
        fieldCall count imports caller pc operation frame held target arguments rest updated
      | .ok (.next ..) =>
        match atomicArgumentPops operation with
        | some pops =>
          if pops > held.depth then .done (.error .invalidState, none)
          else .done (result, some { held with depth := held.depth - pops + 1 })
        | none => .done (.error .invalidState, none)
      | _ => .done (.error .invalidState, none)

/-- The remaining checked execution, including any enclosing managed callers. -/
abbrev Execution := Computation (Except FaultState (Memory × List Value))

/-- Start a checked invocation using the program and its corresponding import table. -/
def invoke (program : Program) (imports : List ImportSlot) (fuel method : Nat)
    (arguments : List Value) (memory : Memory) : Execution :=
  if imports.any (·.atomicOperation?.isSome) then
    let run := invokeExecution (fieldBackend program imports) (program[·]?)
      fuel method arguments memory
    Prod.fst <$> run.run none
  else
    (invokeExecution (backend program.length imports) (program[·]?)
      fuel method arguments memory).run

/-- Retry a suspended call against a supplied memory snapshot. Invalid arguments fault before
    a handler can run. An invalid return faults in that snapshot at the original call. -/
def retryAt (memory : Memory) : Execution → Execution
  | .done outcome => .done outcome
  | .request call continueWith =>
    match call.revalidate memory with
    | .ok current => .request current fun answer =>
      match answer with
      | .returned _ values =>
        if resultFits current.method.returnType values then continueWith answer
        else continueWith (.raised memory .invalidState)
      | .raised .. => continueWith answer
    | .error fault => continueWith (.raised memory fault)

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
            backend count [] method pc operation frame stack memory result = .done result := rfl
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
  simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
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
