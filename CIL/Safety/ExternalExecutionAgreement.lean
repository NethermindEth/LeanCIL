import CIL.Safety.ExternalExecution

/-!
# Ordinary specialization of external execution

Without external declarations, the operand adapter introduces no requests. The shared core
then preserves ordinary execution at identical fuel, including managed calls, construction,
tail calls, handlers, and the complete fault memory.
-/

namespace CIL.Safety.External

/-- Ordinary operands adapt the checked action's stack without changing its other effects. -/
theorem ordinary_values (body : CIL.Method) (operation : CIL.Instruction) (pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (memory : Memory) :
    ordinary body operation pc args frame (stack.map Argument.value) memory =
      (CIL.Safety.step body operation pc args frame stack memory).map
        (FrameAction.mapStack (List.map Argument.value)) := by
  simp only [ordinary, Argument.splitValues_map]
  cases checked : CIL.Safety.step body operation pc args frame stack memory with
  | error fault => rfl
  | ok action =>
    cases action <;> simp [FrameAction.mapStack, Except.map, Functor.map, List.append_nil]

#print axioms ordinary_values

/-- A body without declarations never suspends, and its actions are the ordinary checked ones. -/
theorem instruction_without_external (caller : Nat) (body : CIL.Method)
    (operation : CIL.Instruction) (pc : Nat) (args : List Value) (frame : Frame)
    (stack : List Value) (memory : Memory) (undeclared : body.externalCalls = []) :
    instruction caller body operation pc args frame (stack.map Argument.value) memory =
      .done ((CIL.Safety.step body operation pc args frame stack memory).map
        (FrameAction.mapStack (List.map Argument.value))) := by
  cases operation <;>
    simp [instruction, callInstruction, undeclared, ordinary_values]

#print axioms instruction_without_external

/-- The external operand backend has exactly the ordinary outcome when no body declares effects. -/
theorem run_without_external (lookup : Nat → Option CIL.Method)
    (undeclared : ∀ method body, lookup method = some body → body.externalCalls = [])
    (fuel method pc : Nat) (args : List Value) (frame : Frame) (stack : List Value)
    (memory : Memory) :
    (runExecution backend lookup fuel method pc args frame (stack.map Argument.value) memory).run =
      .done (runFaulting lookup fuel method pc args frame stack memory) := by
  induction fuel generalizing method pc args frame stack memory with
  | zero => rfl
  | succ fuel ih =>
    have emptyRun (callee pc : Nat) (arguments : List Value) (childFrame : Frame)
        (entered : Memory) :
        (runExecution backend lookup fuel callee pc arguments childFrame [] entered).run =
          .done (runFaulting lookup fuel callee pc arguments childFrame [] entered) :=
      ih callee pc arguments childFrame [] entered
    rw [runExecution, runFaulting_succ]
    cases found : lookup method with
    | none => rfl
    | some body =>
      have noEffects := undeclared method body found
      dsimp only [backend, ExceptT.lift, ExceptT.run, ExceptT.mk,
        ExceptT.bind, ExceptT.bindCont, ExceptT.pure, Bind.bind, Pure.pure, Functor.map,
        liftM, MonadLiftT.monadLift, MonadLift.monadLift, MonadExceptOf.throw, Computation.bind]
      cases fetched : body.code[pc]? with
      | none => rfl
      | some operation =>
        try dsimp only
        rw [instruction_without_external method body operation pc
          args frame stack memory noEffects]
        dsimp only [ExceptT.lift, ExceptT.run, ExceptT.mk,
          ExceptT.bind, ExceptT.bindCont, ExceptT.pure, Bind.bind, Pure.pure, Functor.map,
          liftM, MonadLiftT.monadLift, MonadLift.monadLift, MonadExceptOf.throw, Computation.bind]
        dsimp only [backend, ExceptT.run] at ih emptyRun
        try simp only [ih, emptyRun]
        cases checked : CIL.Safety.step body operation pc args frame stack memory with
        | error fault =>
          simp only [Except.map]
          simp only [Computation.bind, ExceptT.bindCont, Function.comp_apply,
            Argument.splitValues_map]
          repeat' (split <;> try simp_all only [Except.bind])
          all_goals rfl
        | ok action =>
          simp only [Except.map]
          cases action <;> simp only [FrameAction.mapStack]
          all_goals
            simp only [Computation.bind, ExceptT.bindCont, Function.comp_apply,
              Argument.splitValues_map, ← List.map_append, ih]
            repeat' (split <;> try simp_all only [Except.bind, Except.mapError])
            all_goals rfl

#print axioms run_without_external

/-- Checked entry introduces no requests when the complete managed program declares no effects. -/
theorem computation_without_external (program : CIL.Program)
    (undeclared : ∀ (method : Nat) (body : CIL.Method),
      program[method]? = some body → body.externalCalls = [])
    (fuel method : Nat) (args : List Value) (memory : Memory) :
    computation program fuel method args memory =
      .done (invokeFaulting (program[·]?) fuel method args memory) := by
  have enteredRun (arguments : List Value) (frame : Frame) (entered : Memory) :
      (runExecution backend (program[·]?) fuel method 0 arguments frame [] entered).run =
        .done (runFaulting (program[·]?) fuel method 0 arguments frame [] entered) :=
    run_without_external (program[·]?) undeclared fuel method 0 arguments frame [] entered
  unfold computation
  rw [invokeFaulting_eq]
  dsimp only [invokeExecution, backend, ExceptT.lift, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, Bind.bind, Pure.pure, Functor.map,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, MonadExceptOf.throw, Computation.bind]
  dsimp only [backend, ExceptT.run] at enteredRun
  simp only [enteredRun]
  repeat' (split <;> try simp_all only [Except.bind, Except.mapError])
  all_goals rfl

#print axioms computation_without_external

/-- Without declarations, every normal or exceptional outcome and all fault memory agree at
    identical fuel. The handler is never called, so the consumer world is unchanged. -/
theorem invoke_without_external (program : CIL.Program)
    (undeclared : ∀ (method : Nat) (body : CIL.Method),
      program[method]? = some body → body.externalCalls = [])
    (handler : Handler World) (fuel method : Nat) (args : List Value)
    (memory : Memory) (world : World) :
    invoke program handler fuel method args memory world =
      match invokeFaulting (program[·]?) fuel method args memory with
      | .ok (final, values) => .returned final world values
      | .error fault => .raised world fault := by
  unfold invoke
  rw [computation_without_external program undeclared]
  cases result : invokeFaulting (program[·]?) fuel method args memory with
  | error fault => rfl
  | ok pair => rcases pair with ⟨_, _⟩; rfl

#print axioms invoke_without_external

end CIL.Safety.External
