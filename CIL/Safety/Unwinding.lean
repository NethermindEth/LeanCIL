import CIL.Safety.FinallySteps
import CIL.Safety.LoopContract
import CIL.Safety.RuntimeExceptions
import CIL.Safety.OutcomeTrace

/-!
# Exceptional exits that keep their memory

`run`, `invoke`, `Raises` and outcome contracts report a fault by its location alone, so a proof
over them cannot state what memory an exception leaves, such as a rental a `finally` handler
returned. `LoopUnwinds` states, from a loop state, that the run raises exactly a named CLR
exception (`ExecutionFault.clrException`) and that the memory left once the method's activation
has unwound, past every `finally` handler on the way, satisfies a predicate. `RaisesLeaving` is
the same for an invocation from frame entry, and an `UnwindContract` is an outcome contract
whose exceptions state it.

The rules here step such a run: an ordinary step, a fault or `endfinally` that raises out of the
method or into the `finally` handler of the innermost clause protecting it, and a call whose
callee returns through its `MethodContract` or raises through its `UnwindContract`. A `catch`
handler on the way is outside these rules. The tactics that apply them are in
`CIL.Safety.LoopFrameSteps`.
-/

namespace CIL.Safety

/-- From `state`, the run raises a fault the CLR surfaces as exactly `exception`, and `after`
    holds of the memory left once the method's activation and every activation it entered have
    unwound, past the `finally` handlers on the way. Fuel exhaustion and every fault that names
    no CLR exception fail it. -/
def LoopUnwinds (program : CIL.Program) (method : Nat) (args : List Value)
    (exception : ExceptionIdentity) (after : Memory → Prop) (state : LoopState) : Prop :=
  ∃ fuel stopped, runFaulting (program[·]?) fuel method state.pc args state.frame state.stack
      state.memory = .error stopped ∧
    stopped.location.fault.clrException = some exception ∧ after stopped.unwoundMemory

/-- Invoking `method` with checked `args` enters its frame, and its body raises exactly
    `exception`, leaving memory that satisfies `after` once every activation has unwound. -/
def RaisesLeaving (program : CIL.Program) (method : Nat) (args : List Value) (memory : Memory)
    (exception : ExceptionIdentity) (after : Memory → Prop) : Prop :=
  ∃ body frame entered, program[method]? = some body ∧
    args.mapM (checkedValue memory) = .ok args ∧
      enterFrame body args memory = .ok (frame, entered) ∧
    LoopUnwinds program method args exception after ⟨0, frame, [], entered⟩

/-- A fault that names a CLR exception is not fuel exhaustion, so more fuel cannot change it. -/
theorem stableState_of_clrException {stopped : FaultState} {exception : ExceptionIdentity}
    (named : stopped.location.fault.clrException = some exception) :
    StableState (.error stopped : Except FaultState (Memory × List Value)) := by
  intro exhausted
  simp [exhausted, ExecutionFault.clrException] at named
#print axioms stableState_of_clrException

/-- A weaker predicate of the unwound memory holds wherever a stronger one does. -/
theorem LoopUnwinds.mono {program : CIL.Program} {method : Nat} {args : List Value}
    {exception : ExceptionIdentity} {after weaker : Memory → Prop} {state : LoopState}
    (unwinds : LoopUnwinds program method args exception after state)
    (implies : ∀ memory, after memory → weaker memory) :
    LoopUnwinds program method args exception weaker state :=
  let ⟨fuel, stopped, ran, named, satisfied⟩ := unwinds
  ⟨fuel, stopped, ran, named, implies _ satisfied⟩
#print axioms LoopUnwinds.mono

/-- Forgetting the memory, the run raises the exception through the located-fault view. -/
theorem LoopUnwinds.raisesCLR {program : CIL.Program} {method pc : Nat} {args : List Value}
    {frame : Frame} {stack : List Value} {memory : Memory} {exception : ExceptionIdentity}
    {after : Memory → Prop}
    (unwinds : LoopUnwinds program method args exception after ⟨pc, frame, stack, memory⟩) :
    RunRaisesCLR program method pc args frame stack memory exception := by
  obtain ⟨fuel, stopped, ran, named, _⟩ := unwinds
  refine ⟨fuel, stopped.location, ?_, named⟩
  simp only [run, runWith]
  rw [show runFaulting (program[·]?) fuel method pc args frame stack memory = .error stopped
    from ran]
  rfl
#print axioms LoopUnwinds.raisesCLR

/-- A raising body started in the frame that invocation sets up makes the invocation raise. -/
theorem raises_leaving_of_loop {program : CIL.Program} {method : Nat} {body : CIL.Method}
    {args : List Value} {frame : Frame} {memory entered : Memory} {exception : ExceptionIdentity}
    {after : Memory → Prop}
    (found : program[method]? = some body) (checked : args.mapM (checkedValue memory) = .ok args)
    (setup : enterFrame body args memory = .ok (frame, entered))
    (unwinds : LoopUnwinds program method args exception after ⟨0, frame, [], entered⟩) :
    RaisesLeaving program method args memory exception after :=
  ⟨body, frame, entered, found, checked, setup, unwinds⟩
#print axioms raises_leaving_of_loop

/-- The invocation stops in a state whose fault names `exception` and whose unwound memory
    satisfies `after`. -/
theorem RaisesLeaving.invoke {program : CIL.Program} {method : Nat} {args : List Value}
    {memory : Memory} {exception : ExceptionIdentity} {after : Memory → Prop}
    (raised : RaisesLeaving program method args memory exception after) :
    ∃ fuel stopped, invokeWithFaultState program fuel method args memory = .error stopped ∧
      stopped.location.fault.clrException = some exception ∧ after stopped.unwoundMemory := by
  obtain ⟨body, frame, entered, found, checked, setup, fuel, stopped, ran, named, satisfied⟩ :=
    raised
  refine ⟨fuel, stopped, ?_, named, satisfied⟩
  simp only [invokeWithFaultState, invokeFaulting_eq, found, checked, setup, Except.mapError,
    Bind.bind, Except.bind]
  exact ran
#print axioms RaisesLeaving.invoke

/-- Forgetting the memory, the invocation raises the exception through the located-fault view. -/
theorem RaisesLeaving.raisesCLR {program : CIL.Program} {method : Nat} {args : List Value}
    {memory : Memory} {exception : ExceptionIdentity} {after : Memory → Prop}
    (raised : RaisesLeaving program method args memory exception after) :
    RaisesCLR program method args memory exception := by
  obtain ⟨fuel, stopped, invoked, named, _⟩ := raised.invoke
  refine ⟨fuel, stopped.location, ?_, named⟩
  rw [← invokeWithFaultState_location, invoked]
  rfl
#print axioms RaisesLeaving.raisesCLR

/-- A weaker predicate of the unwound memory holds wherever a stronger one does. -/
theorem RaisesLeaving.mono {program : CIL.Program} {method : Nat} {args : List Value}
    {memory : Memory} {exception : ExceptionIdentity} {after weaker : Memory → Prop}
    (raised : RaisesLeaving program method args memory exception after)
    (implies : ∀ final, after final → weaker final) :
    RaisesLeaving program method args memory exception weaker :=
  let ⟨body, frame, entered, found, checked, setup, unwinds⟩ := raised
  ⟨body, frame, entered, found, checked, setup, unwinds.mono implies⟩
#print axioms RaisesLeaving.mono

/-- From well-formed memory, the unwound memory is well formed and has allocated at least as far
    as the caller's. -/
theorem RaisesLeaving.wellFormed {program : CIL.Program} {method : Nat} {args : List Value}
    {memory : Memory} {exception : ExceptionIdentity} {after : Memory → Prop}
    (raised : RaisesLeaving program method args memory exception after)
    (formed : memory.WellFormed) :
    RaisesLeaving program method args memory exception fun final =>
      after final ∧ final.WellFormed ∧ memory.nextIdentity ≤ final.nextIdentity := by
  obtain ⟨body, frame, entered, found, checked, setup, fuel, stopped, ran, named, satisfied⟩ :=
    raised
  have trace := runFaulting_trace program fuel method 0 args frame [] entered
  rw [show runFaulting (program[·]?) fuel method 0 args frame [] entered = .error stopped
    from ran] at trace
  have enteredFormed := enterFrame_preserves_wellFormed _ _ _ _ _ formed setup
  have kept := trace.wellFormed enteredFormed (enterFrame_issued setup)
  have grown := trace.nextIdentity_le
  exact ⟨body, frame, entered, found, checked, setup, fuel, stopped, ran, named, satisfied,
    kept.2, Nat.le_trans (enterFrame_setup _ _ _ _ _ setup).fresh.1.next grown.2⟩
#print axioms RaisesLeaving.wellFormed

/-- An invariant and a decreasing measure give the outcome at every invariant state; each
    iteration may assume it for every smaller invariant state, and an exit proves it directly. -/
theorem loop_unwinds_induction {α : Type} (program : CIL.Program) (method : Nat)
    (args : List Value) (configuration : α → LoopState) (invariant : α → Prop) (measure : α → Nat)
    (exception : ExceptionIdentity) (after : Memory → Prop)
    (progress : ∀ state, invariant state →
      (∀ next, invariant next → measure next < measure state →
        LoopUnwinds program method args exception after (configuration next)) →
      LoopUnwinds program method args exception after (configuration state))
    (state : α) (valid : invariant state) :
    LoopUnwinds program method args exception after (configuration state) := by
  generalize rank : measure state = n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    exact progress state valid fun next preserved decreases =>
      ih (measure next) (by omega) next preserved rfl
#print axioms loop_unwinds_induction

/-- A state raises if its fetched instruction steps to a state that raises. -/
theorem loop_unwinds_next {program : CIL.Program} {method pc next : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack values : List Value}
    {frame nextFrame : Frame} {memory updated : Memory} {exception : ExceptionIdentity}
    {after : Memory → Prop}
    (found : program[method]? = some body) (instruction : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory = .ok (.next next values nextFrame updated))
    (rest : LoopUnwinds program method args exception after ⟨next, nextFrame, values, updated⟩) :
    LoopUnwinds program method args exception after ⟨pc, frame, stack, memory⟩ := by
  obtain ⟨fuel, stopped, ran, named, satisfied⟩ := rest
  refine ⟨fuel + 1, stopped, ?_, named, satisfied⟩
  simp only [runFaulting_zero, runFaulting_succ, found, instruction, stepped]
  exact ran
#print axioms loop_unwinds_next

/-- An exception named by a CLR fault enters the finally handler `finallyAt` names: execution
    resumes there with an empty stack, and the handler's `endfinally` raises it again. -/
theorem recover_finallyAt {method : Nat} {body : CIL.Method} {pc index start : Nat}
    {frame : Frame} {memory : Memory} {state : FaultState} {exception : ExceptionIdentity}
    (entered : body.finallyAt pc = some (index, start))
    (named : state.location.fault.clrException = some exception) :
    recover method body pc frame memory state =
      .ok (start, [], { exitHandlers body pc start frame with resumptions :=
        (index, .raise state.location state.exceptionObject) ::
          (exitHandlers body pc start frame).resumptions }, memory) := by
  unfold CIL.Method.finallyAt at entered
  cases search : findClause (fun clause => clause.protects pc) 0 body.handlers with
  | none => simp [search] at entered
  | some found =>
    obtain ⟨position, clause⟩ := found
    simp only [search] at entered
    have isFinally : clause.kind = .finally := by
      cases kind : clause.kind
      · simp [CIL.ExceptionClause.isFinally, kind] at entered
      · rfl
    simp only [CIL.ExceptionClause.isFinally, isFinally, ite_true, Option.some.injEq,
      Prod.mk.injEq] at entered
    obtain ⟨rfl, rfl⟩ := entered
    have protecting := findClause_mem search
    have protectedHere : body.unprotectedAt pc = false := by
      simp only [CIL.Method.unprotectedAt, List.all_eq_false]
      exact ⟨clause, protecting.1, by simp [protecting.2]⟩
    have chosen : ∀ (start : Nat) (clauses : List CIL.ExceptionClause) (raised),
        findClause (fun clause => clause.protects pc) start clauses = some (position, clause) →
        handlerFor memory raised pc start clauses =
          .ok (some (.finally position clause.handlerStart)) := by
      intro start clauses raised
      induction clauses generalizing start with
      | nil => simp [findClause]
      | cons head rest induction =>
        intro searched
        unfold findClause at searched
        unfold handlerFor
        by_cases covers : head.protects pc
        · simp only [covers, ite_true, Option.some.injEq, Prod.mk.injEq] at searched
          obtain ⟨rfl, rfl⟩ := searched
          simp [covers, isFinally]
        · simp only [covers, Bool.false_eq_true, ite_false] at searched
          simp only [covers, Bool.not_false, ite_true]
          exact induction (start + 1) searched
    obtain ⟨⟨stoppedMethod, stoppedPc, fault⟩, stopped, unwound, raised⟩ := state
    have handled := chosen 0 body.handlers raised search
    unfold recover
    rw [protectedHere]
    simp only [Bool.false_eq_true, ite_false]
    cases fault
    all_goals first
      | (simp only [handled]; done)
      | (rename_i failure; cases failure <;> first
          | (simp only [handled]; done)
          | simp [ExecutionFault.clrException] at named)
      | simp [ExecutionFault.clrException] at named
#print axioms recover_finallyAt

/-- A step that faults with a CLR exception at a pc no clause protects raises it out of the
    method, leaving the memory once its activation unwinds. -/
theorem loop_unwinds_fault {program : CIL.Program} {method pc : Nat} {body : CIL.Method}
    {op : CIL.Instruction} {args stack : List Value} {frame : Frame} {memory : Memory}
    {fault : ExecutionFault} {exception : ExceptionIdentity} {after : Memory → Prop}
    (found : program[method]? = some body) (instruction : body.code[pc]? = some op)
    (failed : step body op pc args frame stack memory = .error fault)
    (named : fault.clrException = some exception)
    (satisfied : after (leaveFrame frame memory))
    (unprotected : body.unprotectedAt pc = true := by unprotected_at) :
    LoopUnwinds program method args exception after ⟨pc, frame, stack, memory⟩ :=
  ⟨1, ⟨⟨method, pc, fault⟩, memory, leaveFrame frame memory,
      raisedException body pc op stack fault (thrownReference memory op stack)⟩,
    by simp only [runFaulting_zero, runFaulting_succ, found, instruction, failed,
      recover_of_unprotected unprotected,
      Bind.bind, Except.bind], named, satisfied⟩
#print axioms loop_unwinds_fault

/-- A step that faults with a CLR exception at a pc whose innermost protecting clause is a
    finally enters its handler with an empty stack, recording the fault for its `endfinally`. -/
theorem loop_unwinds_fault_finally {program : CIL.Program} {method pc index start : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack : List Value} {frame : Frame}
    {memory : Memory} {fault : ExecutionFault} {raised exception : ExceptionIdentity}
    {after : Memory → Prop}
    (found : program[method]? = some body) (instruction : body.code[pc]? = some op)
    (failed : step body op pc args frame stack memory = .error fault)
    (named : fault.clrException = some raised)
    (entered : body.finallyAt pc = some (index, start))
    (rest : LoopUnwinds program method args exception after
      ⟨start, { exitHandlers body pc start frame with resumptions :=
          (index, .raise ⟨method, pc, fault⟩ (thrownReference memory op stack)) ::
            (exitHandlers body pc start frame).resumptions }, [], memory⟩) :
    LoopUnwinds program method args exception after ⟨pc, frame, stack, memory⟩ := by
  obtain ⟨fuel, stopped, ran, thrown, satisfied⟩ := rest
  refine ⟨fuel + 1, stopped, ?_, thrown, satisfied⟩
  simp only [runFaulting_zero, runFaulting_succ, found, instruction, failed,
    recover_finallyAt (state := ⟨⟨method, pc, fault⟩, memory, leaveFrame frame memory,
      raisedException body pc op stack fault (thrownReference memory op stack)⟩) entered named,
    exceptionObject_raisedException body pc op stack ⟨method, pc, fault⟩, Bind.bind, Except.bind]
  exact ran
#print axioms loop_unwinds_fault_finally

/-- A step that raises a recorded exception, as an `endfinally` entered by one does, at a pc no
    clause protects raises it out of the method. -/
theorem loop_unwinds_raise {program : CIL.Program} {method pc : Nat} {body : CIL.Method}
    {op : CIL.Instruction} {args stack : List Value} {frame raisedFrame : Frame}
    {memory updated : Memory} {location : LocatedFault} {object : Option Reference}
    {exception : ExceptionIdentity} {after : Memory → Prop}
    (found : program[method]? = some body) (instruction : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory =
      .ok (.raise location object raisedFrame updated))
    (named : location.fault.clrException = some exception)
    (satisfied : after (leaveFrame raisedFrame updated))
    (unprotected : body.unprotectedAt pc = true := by unprotected_at) :
    LoopUnwinds program method args exception after ⟨pc, frame, stack, memory⟩ :=
  ⟨1, ⟨location, updated, leaveFrame raisedFrame updated,
      raisedException body pc op stack location.fault object⟩,
    by simp only [runFaulting_zero, runFaulting_succ, found, instruction, stepped,
      recover_of_unprotected unprotected,
      Bind.bind, Except.bind], named, satisfied⟩
#print axioms loop_unwinds_raise

/-- A step that raises a recorded exception at a pc whose innermost protecting clause is a
    finally enters that handler, recording the exception again. -/
theorem loop_unwinds_raise_finally {program : CIL.Program} {method pc index start : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack : List Value}
    {frame raisedFrame : Frame} {memory updated : Memory} {location : LocatedFault}
    {object : Option Reference} {raised exception : ExceptionIdentity} {after : Memory → Prop}
    (found : program[method]? = some body) (instruction : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory =
      .ok (.raise location object raisedFrame updated))
    (named : location.fault.clrException = some raised)
    (entered : body.finallyAt pc = some (index, start))
    (rest : LoopUnwinds program method args exception after
      ⟨start, { exitHandlers body pc start raisedFrame with resumptions :=
          (index, .raise location object) ::
            (exitHandlers body pc start raisedFrame).resumptions },
        [], updated⟩) :
    LoopUnwinds program method args exception after ⟨pc, frame, stack, memory⟩ := by
  obtain ⟨fuel, stopped, ran, thrown, satisfied⟩ := rest
  refine ⟨fuel + 1, stopped, ?_, thrown, satisfied⟩
  simp only [runFaulting_zero, runFaulting_succ, found, instruction, stepped,
    recover_finallyAt (state := ⟨location, updated, leaveFrame raisedFrame updated,
      raisedException body pc op stack location.fault object⟩) entered named,
    exceptionObject_raisedException, Bind.bind, Except.bind]
  exact ran
#print axioms loop_unwinds_raise_finally

/-- A fetched call whose callee invocation returns continues at the next pc with its results;
    the run's outcome is the continuation's. -/
theorem runFaulting_call_of_invoke {program : CIL.Program} {fuel method pc callee : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack arguments rest returned : List Value}
    {frame : Frame} {memory updated childResult : Memory}
    {outcome : Except FaultState (Memory × List Value)}
    (found : program[method]? = some body) (instruction : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory = .ok (.call callee arguments rest updated))
    (child : invoke program fuel callee arguments updated = .ok (childResult, returned))
    (continuation : runFaulting (program[·]?) fuel method (pc + 1) args frame (returned ++ rest)
      childResult = outcome) :
    runFaulting (program[·]?) (fuel + 1) method pc args frame stack memory = outcome := by
  cases childFound : program[callee]? with
  | none => simp [invoke_eq, childFound] at child
  | some childBody =>
    cases childChecked : arguments.mapM (checkedValue updated) with
    | error fault =>
      simp [invoke_eq, childFound, childChecked, Except.mapError, Bind.bind, Except.bind] at child
    | ok checked =>
      have same := (checkedValues_valid _ _ _ childChecked).1
      subst checked
      cases childEntered : enterFrame childBody arguments updated with
      | error fault =>
        simp [invoke_eq, childFound, childChecked, childEntered, Except.mapError, Bind.bind,
          Except.bind] at child
      | ok entry =>
        obtain ⟨childFrame, childMemory⟩ := entry
        simp only [invoke_eq, childFound, childChecked, childEntered, Except.mapError, Bind.bind,
          Except.bind] at child
        have childRun := runFaulting_of_run_ok child
        simp only [runFaulting_zero, runFaulting_succ]
        simp only [found, instruction, stepped, childFound, childEntered, childRun,
          Except.mapError, Bind.bind, Except.bind]
        exact continuation
#print axioms runFaulting_call_of_invoke

/-- A raising path crosses a fetched call through the callee's contract, never its body or fuel. -/
theorem loop_unwinds_call {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {method pc callee : Nat} {body : CIL.Method} {op : CIL.Instruction}
    {args stack arguments rest : List Value} {frame : Frame} {memory updated : Memory}
    {exception : ExceptionIdentity} {after : Memory → Prop}
    (holds : c.Holds program callee) (input : Input)
    (found : program[method]? = some body) (instruction : body.code[pc]? = some op)
    (stepped :
      step body op pc args frame stack memory = .ok (.call callee arguments rest updated))
    (encoded : arguments = c.args input) (permitted : c.pre input updated)
    (continuation : ∀ final output,
      CallResult c program callee input updated final output →
      LoopUnwinds program method args exception after
        ⟨pc + 1, frame, c.results output ++ rest, final⟩) :
    LoopUnwinds program method args exception after ⟨pc, frame, stack, memory⟩ := by
  subst encoded
  obtain ⟨final, output, call⟩ := holds.result input permitted
  obtain ⟨childFuel, invoked⟩ := call.invoked
  obtain ⟨parentFuel, stopped, ran, named, satisfied⟩ := continuation final output call
  have child := invoke_mono program childFuel parentFuel callee _ updated
    (.ok (final, c.results output)) trivial invoked
  have parent := runFaulting_mono (program[·]?) parentFuel childFuel method (pc + 1) args frame
    _ final (.error stopped) (stableState_of_clrException named) ran
  rw [Nat.add_comm parentFuel childFuel] at parent
  exact ⟨childFuel + parentFuel + 1, stopped,
    runFaulting_call_of_invoke found instruction stepped child parent, named, satisfied⟩
#print axioms loop_unwinds_call

/-- An outcome contract that also states the memory an exception leaves: where `raises` names an
    exception, the memory once the callee's activation has unwound changed only inside the
    footprint and satisfies `unwound`. -/
structure UnwindContract (Input : Type) (Output : Type := List Value)
    extends OutcomeContract Input Output where
  unwound : Input → Memory → Memory → Prop

/-- For every input meeting the precondition, the method raises exactly the named exception,
    leaving memory confined to the footprint that satisfies `unwound`, or, when none is named,
    returns normally as the underlying `MethodContract` requires. -/
def UnwindContract.Holds {Input Output : Type} (c : UnwindContract Input Output)
    (program : CIL.Program) (method : Nat) : Prop :=
  ∀ input initial, c.pre input initial →
    match c.raises input initial with
    | some exception => RaisesLeaving program method (c.args input) initial exception
        fun final => Confined (c.footprint input) initial final ∧ c.unwound input initial final
    | none =>
      ∃ fuel final values,
        invoke program fuel method (c.args input) initial = .ok (final, values) ∧
        Confined (c.footprint input) initial final ∧ c.Returns input initial final values

/-- Where the contract names an exception, the method raises it with the unwound memory the
    contract states. -/
theorem UnwindContract.Holds.raising {Input Output : Type} {c : UnwindContract Input Output}
    {program : CIL.Program} {method : Nat} {input : Input} {initial : Memory}
    {exception : ExceptionIdentity}
    (holds : c.Holds program method) (permitted : c.pre input initial)
    (raised : c.raises input initial = some exception) :
    RaisesLeaving program method (c.args input) initial exception fun final =>
      Confined (c.footprint input) initial final ∧ c.unwound input initial final := by
  have outcome := holds input initial permitted
  rw [raised] at outcome
  exact outcome
#print axioms UnwindContract.Holds.raising

/-- Forgetting the unwound memory, the contract holds as an outcome contract read through the
    CLR exception mapping. -/
theorem UnwindContract.Holds.outcomes {Input Output : Type} {c : UnwindContract Input Output}
    {program : CIL.Program} {method : Nat} (holds : c.Holds program method) :
    c.toOutcomeContract.HoldsCLR program method := by
  intro input initial permitted
  have outcome := holds input initial permitted
  revert outcome
  cases c.raises input initial with
  | some exception => exact fun raised => raised.raisesCLR
  | none => exact id
#print axioms UnwindContract.Holds.outcomes

/-- A raising callee at a pc no clause protects raises the same exception out of the caller,
    leaving the callee's unwound memory once the caller's activation unwinds too. -/
theorem loop_unwinds_call_raises {Input Output : Type} {c : UnwindContract Input Output}
    {program : CIL.Program} {method pc callee : Nat} {body : CIL.Method} {op : CIL.Instruction}
    {args stack arguments rest : List Value} {frame : Frame} {memory updated : Memory}
    {exception : ExceptionIdentity} {after : Memory → Prop}
    (holds : c.Holds program callee) (input : Input)
    (found : program[method]? = some body) (instruction : body.code[pc]? = some op)
    (stepped :
      step body op pc args frame stack memory = .ok (.call callee arguments rest updated))
    (encoded : arguments = c.args input) (permitted : c.pre input updated)
    (raised : c.raises input updated = some exception) (formed : updated.WellFormed)
    (satisfied : ∀ unwound, Confined (c.footprint input) updated unwound →
      c.unwound input updated unwound → unwound.WellFormed → after (leaveFrame frame unwound))
    (unprotected : body.unprotectedAt pc = true := by unprotected_at) :
    LoopUnwinds program method args exception after ⟨pc, frame, stack, memory⟩ := by
  subst encoded
  obtain ⟨childBody, childFrame, entered, childFound, _, childEntered, fuel, stopped, ran, named,
      ⟨confined, unwound⟩, unwoundFormed, _⟩ := (holds.raising permitted raised).wellFormed formed
  refine ⟨fuel + 1, stopped.unwind frame, ?_, named, satisfied _ confined unwound unwoundFormed⟩
  simp only [runFaulting_zero, runFaulting_succ,
    found, instruction, stepped, childFound, childEntered, ran,
    recover_of_unprotected unprotected, Except.mapError, Bind.bind, Except.bind]
#print axioms loop_unwinds_call_raises

/-- A raising callee at a pc whose innermost protecting clause is a finally enters its handler
    with an empty stack in the callee's unwound memory, recording the exception for the
    handler's `endfinally`; the continuation holds for any location and object of the raise. -/
theorem loop_unwinds_call_finally {Input Output : Type} {c : UnwindContract Input Output}
    {program : CIL.Program} {method pc callee index start : Nat} {body : CIL.Method}
    {op : CIL.Instruction} {args stack arguments rest : List Value} {frame : Frame}
    {memory updated : Memory} {raisedException exception : ExceptionIdentity}
    {after : Memory → Prop}
    (holds : c.Holds program callee) (input : Input)
    (found : program[method]? = some body) (instruction : body.code[pc]? = some op)
    (stepped :
      step body op pc args frame stack memory = .ok (.call callee arguments rest updated))
    (encoded : arguments = c.args input) (permitted : c.pre input updated)
    (raised : c.raises input updated = some raisedException) (formed : updated.WellFormed)
    (entered : body.finallyAt pc = some (index, start))
    (continuation : ∀ unwound (location : LocatedFault) (object : Option Reference),
      Confined (c.footprint input) updated unwound → c.unwound input updated unwound →
      unwound.WellFormed → location.fault.clrException = some raisedException →
      LoopUnwinds program method args exception after
        ⟨start, { exitHandlers body pc start frame with resumptions :=
            (index, .raise location object) :: (exitHandlers body pc start frame).resumptions },
          [], unwound⟩) :
    LoopUnwinds program method args exception after ⟨pc, frame, stack, memory⟩ := by
  subst encoded
  obtain ⟨childBody, childFrame, childMemory, childFound, _, childEntered, childFuel, stopped,
      ran, named, ⟨confined, unwound⟩, unwoundFormed, _⟩ :=
    (holds.raising permitted raised).wellFormed formed
  obtain ⟨parentFuel, final, resumed, thrown, satisfied⟩ :=
    continuation _ stopped.location stopped.exceptionObject confined unwound unwoundFormed named
  have child := runFaulting_mono (program[·]?) childFuel parentFuel callee 0 _ childFrame []
    childMemory (.error stopped) (stableState_of_clrException named) ran
  have parent := runFaulting_mono (program[·]?) parentFuel childFuel method start args _ []
    _ (.error final) (stableState_of_clrException thrown) resumed
  rw [Nat.add_comm parentFuel childFuel] at parent
  refine ⟨childFuel + parentFuel + 1, final, ?_, thrown, satisfied⟩
  simp only [runFaulting_zero, runFaulting_succ,
    found, instruction, stepped, childFound, childEntered, child,
    FaultState.unwind, Except.mapError, Bind.bind, Except.bind,
    recover_finallyAt (state := ⟨stopped.location, stopped.memory,
      leaveFrame frame stopped.unwoundMemory, stopped.raised⟩) entered named]
  exact parent
#print axioms loop_unwinds_call_finally

end CIL.Safety
