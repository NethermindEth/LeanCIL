import CIL.Safety.Certificate
import CIL.Safety.StepFlow

/-!
# Return arity and fully specified results

A successful return yields exactly as many values as the method declares (one or none), and
neither returned values nor ordinary call arguments contain unspecified SIMD lanes. Only `ret`
returns, by `step_origin`, so both return properties read `returnFrom` alone. Run traces preserve
arity across tail calls; terminal-return witnesses carry the absence of unspecified lanes through
invocation.
-/

namespace CIL.Safety

private theorem bind_success {source : Except ε α} {continuation : α → Except ε β}
    {value : β} :
    (source.bind continuation = .ok value) ↔
      ∃ input, source = .ok input ∧ continuation input = .ok value := by
  cases source <;> simp [Except.bind]

/-- A successful return has its declared arity and exposes no unspecified SIMD lanes. -/
theorem step_return_properties (body : CIL.Method) (operation : CIL.Instruction) (pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (memory final : Memory)
    (values : List Value)
    (executed : step body operation pc args frame stack memory = .ok (.returned values final)) :
    values.length = (if body.returnsValue then 1 else 0) ∧
      values.any Value.hasUnspecified = false := by
  obtain rfl : operation = .ret := step_origin executed
  change (if unspecifiedOperands 1 stack then
    .error (.unsupported "Instruction observes unspecified vector bits")
    else returnFrom body.returnNarrow body.returnsValue stack memory) = _ at executed
  split at executed
  · cases executed
  rename_i known
  unfold returnFrom at executed
  split at executed
  · split at executed
    · rename_i returns
      cases executed
      simp [returns, Value.hasUnspecified, CIL.Value.hasUnspecified]
    · cases executed
  · cases executed
  · rename_i stack _ _ _
    by_cases arity : stack.length = if body.returnsValue then 1 else 0
    · rw [ite_eq_left arity] at executed
      obtain ⟨_, checked, executed⟩ := bind_success.mp executed
      cases executed
      rw [(checkedValues_valid _ _ _ checked).1]
      refine ⟨arity, ?_⟩
      have short : stack.length ≤ 1 := by rw [arity]; split <;> decide
      simpa [unspecifiedOperands, List.take_of_length_le short] using known
    · rw [ite_eq_right arity] at executed
      cases executed

#print axioms step_return_properties

/-- A checked return has the arity declared by its actual method body. -/
theorem step_return_length (body : CIL.Method) (operation : CIL.Instruction) (pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (memory final : Memory)
    (values : List Value)
    (executed : step body operation pc args frame stack memory = .ok (.returned values final)) :
    values.length = if body.returnsValue then 1 else 0 :=
  (step_return_properties body operation pc args frame stack memory final values executed).1

/-- A successful run of `method`, through caught faults and tail calls, returns the arity its
    body declares. -/
theorem run_return_length (program : CIL.Program) (fuel method pc : Nat) (body : CIL.Method)
    (args : List Value) (frame : Frame) (stack : List Value) (memory final : Memory)
    (values : List Value)
    (lookup : program[method]? = some body)
    (executed : run program fuel method pc args frame stack memory = .ok (final, values)) :
    values.length = if body.returnsValue then 1 else 0 := by
  have trace := run_ok_trace executed
  clear executed
  generalize ended : (Except.ok (final, values) : Except FaultState _) = outcome at trace
  induction trace generalizing body with
  | returned found _ stepped checked =>
    cases ended
    rw [lookup] at found
    cases found
    rw [(checkedValues_valid _ _ _ checked).1]
    exact step_return_length _ _ _ _ _ _ _ _ _ stepped
  | caught _ _ _ _ _ ih | next _ _ _ _ ih | raiseCaught _ _ _ _ _ ih
  | called _ _ _ _ _ _ _ _ ih | constructed _ _ _ _ _ _ _ _ _ ih
  | callCaught _ _ _ _ _ _ _ _ _ ih | constructCaught _ _ _ _ _ _ _ _ _ ih =>
    exact ih _ lookup ended
  | tailed found _ _ childLookup returns _ _ _ ih =>
    have same := Option.some.inj (lookup.symm.trans found)
    subst same
    have result := ih _ childLookup ended
    simpa only [bne_eq_false_iff_eq.mp returns] using result
  | exhausted | missing | faulted | raised | callMissing | callUnentered | tailMissing
  | tailMismatched | constructMissing | constructUnentered | tailUnchecked | tailUnentered
  | returnUnchecked | callFaulted | constructFaulted | constructValued | constructUnloaded =>
    cases ended

#print axioms step_return_length
#print axioms run_return_length

/-- Successful returns never expose unspecified SIMD lanes. -/
theorem step_return_known (body : CIL.Method) (operation : CIL.Instruction) (pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (memory final : Memory)
    (values : List Value)
    (executed : step body operation pc args frame stack memory = .ok (.returned values final)) :
    values.any Value.hasUnspecified = false :=
  (step_return_properties body operation pc args frame stack memory final values executed).2

#print axioms step_return_known

/-- A successful invocation never returns unspecified SIMD lanes. -/
theorem invoke_return_known {program : CIL.Program} {fuel method : Nat}
    {args values : List Value} {memory final : Memory}
    (executed : invoke program fuel method args memory = .ok (final, values)) :
    values.any Value.hasUnspecified = false := by
  obtain ⟨_, arguments, frame, entered, _, _, _, ran⟩ := invoke_success_setup executed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, stepped, _, checked⟩ :=
    (run_ok_trace ran).returnedBy rfl
  rw [(checkedValues_valid _ _ _ checked).1]
  exact step_return_known _ _ _ _ _ _ _ _ _ stepped

#print axioms invoke_return_known

/-- A successful ordinary call exposes only fully specified arguments. -/
theorem step_call_known {body : CIL.Method} {method : Extraction.MethodRef}
    {prefixes : CallPrefixes} {callee pc : Nat}
    {args stack arguments rest : List Value} {frame : Frame} {memory final : Memory}
    (executed : step body (.call method prefixes) pc args frame stack memory =
      .ok (.call callee arguments rest final)) :
    arguments.any Value.hasUnspecified = false := by
  unfold step at executed
  dsimp only at executed
  split at executed
  · cases executed
  split at executed
  · split at executed
    · cases executed
    · obtain ⟨_, _, _, called, _⟩ := modelStep_frame executed
      cases called
  rename_i link _
  unfold observedCall at executed
  split at executed
  · cases executed
  rename_i known
  cases link <;> try (first | (cases executed; done) | (simp at executed; done))
  case indirect catalog =>
    dsimp only at executed
    obtain ⟨_, found, _, state, remaining, _, _, argument, rfl, read, rfl⟩ :=
      callbackCall_arguments executed
    rw [CIL.Extraction.stringCreateCallback_argumentCount found] at known
    simp only [unspecifiedOperands, List.take, List.any_cons, Bool.or_eq_true, not_or,
      Bool.not_eq_true] at known
    simp only [List.any_cons, List.any_nil, callArgument_hasUnspecified read, known.2.1]
    rfl
  dsimp only at executed
  split at executed
  · split at executed
    · cases executed
    · cases checked : stack.reverse.mapM (callArgument frame memory) <;>
        simp [checked, Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  split at executed
  · cases executed
  · cases checked :
        (stack.take method.argumentCount).reverse.mapM (callArgument frame memory) with
    | error fault => simp [checked, Bind.bind, Except.bind] at executed
    | ok checkedArgs =>
      simp only [checked, Bind.bind, Except.bind, Pure.pure, Except.pure,
        Except.ok.injEq, FrameAction.call.injEq] at executed
      obtain ⟨_, rfl, rfl, rfl⟩ := executed
      rw [callArguments_hasUnspecified checked]
      simpa [unspecifiedOperands] using known

#print axioms step_call_known
end CIL.Safety
