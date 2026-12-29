import CIL.Safety.FuelLemmas
import CIL.Safety.ExecutionLifetime
import CIL.Safety.HandlerSteps

/-!
# Composing a call with its caller

Lets a caller proof use a callee's result proved separately as an `invoke` fact, instead of
stepping through the callee body inline. The fuel lemmas from `FuelLemmas` reconcile the two
independent fuel budgets.
-/

namespace CIL.Safety

/-- Compose an independently checked invocation with the actual caller step.
    The invocation includes child setup and teardown; no helper body is assumed, and the
    caller's later outcome, normal or faulting, carries over unchanged. -/
theorem run_call_of_invoke {program : CIL.Program} {fuel method pc callee : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack arguments rest returned : List Value}
    {frame : Frame} {memory updated childResult : Memory}
    {outcome : Except LocatedFault (Memory × List Value)}
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory = .ok (.call callee arguments rest updated))
    (child : invoke program fuel callee arguments updated = .ok (childResult, returned))
    (continuation :
      run program fuel method (pc + 1) args frame (returned ++ rest) childResult = outcome) :
    run program (fuel + 1) method pc args frame stack memory = outcome := by
  cases hb : program[callee]? with
  | none => simp [invoke_eq, hb] at child
  | some childBody =>
    cases ha : arguments.mapM (checkedValue updated) with
    | error fault => simp [invoke_eq, hb, ha, Except.mapError, Bind.bind, Except.bind] at child
    | ok checked =>
      have same := (checkedValues_valid _ _ _ ha).1
      subst checked
      cases he : enterFrame childBody arguments updated with
      | error fault => simp [invoke_eq, hb, ha, he, Except.mapError, Bind.bind,
                         Except.bind] at child
      | ok entered =>
        obtain ⟨childFrame, childMemory⟩ := entered
        simp only [invoke_eq, hb, ha, he, Except.mapError, Bind.bind, Except.bind] at child
        have childRun := runFaulting_of_run_ok child
        unfold run runWith at continuation ⊢
        simp only [runFaulting_zero, runFaulting_succ]
        simp only [methodFound, instructionFound, stepped, hb, he, childRun,
          Except.mapError, Bind.bind, Except.bind]
        exact continuation

/-- Independently sufficient budgets combine without requiring equal proof fuel. -/
theorem run_call_exists {program : CIL.Program} {method pc callee : Nat}
    {body : CIL.Method} {op : CIL.Instruction}
    {args stack arguments rest returned values : List Value}
    {frame : Frame} {memory updated childResult result : Memory}
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory = .ok (.call callee arguments rest updated))
    (child : ∃ fuel, invoke program fuel callee arguments updated = .ok (childResult, returned))
    (continuation : ∃ fuel,
      run program fuel method (pc + 1) args frame (returned ++ rest) childResult =
        .ok (result, values)) :
    ∃ fuel, run program fuel method pc args frame stack memory = .ok (result, values) := by
  obtain ⟨childFuel, child⟩ := child
  obtain ⟨parentFuel, continuation⟩ := continuation
  have hc := invoke_mono program childFuel parentFuel callee arguments updated
    (.ok (childResult, returned)) trivial child
  have hp := run_mono program parentFuel childFuel method (pc + 1) args frame
    (returned ++ rest) childResult (.ok (result, values)) trivial continuation
  rw [Nat.add_comm parentFuel childFuel] at hp
  exact ⟨childFuel + parentFuel + 1, run_call_of_invoke methodFound instructionFound stepped hc hp⟩

#print axioms run_call_of_invoke
#print axioms run_call_exists

/-- Compose a separately proved child invocation with a caller postcondition. -/
theorem run_call_post {program : CIL.Program} {method pc callee : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack arguments rest values : List Value}
    {frame : Frame} {memory updated final : Memory} {post : Memory → List Value → Prop}
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory =
      .ok (.call callee arguments rest updated))
    (child : ∃ fuel, invoke program fuel callee arguments updated = .ok (final, values))
    (continuation : ∃ fuel result returned,
      run program fuel method (pc + 1) args frame (values ++ rest) final =
        .ok (result, returned) ∧ post result returned) :
    ∃ fuel result returned,
      run program fuel method pc args frame stack memory = .ok (result, returned) ∧
        post result returned := by
  obtain ⟨parentFuel, result, returned, resumed, satisfied⟩ := continuation
  obtain ⟨fuel, composed⟩ := run_call_exists methodFound instructionFound stepped child
    ⟨parentFuel, resumed⟩
  exact ⟨fuel, result, returned, composed, satisfied⟩
#print axioms run_call_post

end CIL.Safety
