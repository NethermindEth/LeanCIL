import CIL.Safety.MethodContract

/-!
# Outcome contracts

A `MethodContract` describes normal return only. An `OutcomeContract` also says, for each
input, which exception the method raises (`Raises`: a `throw` of exactly that exception, never
fuel exhaustion or another fault). This file defines the contract, its refinement order, the
call-composition lemmas that propagate a callee's outcome into its caller, and the
`cil_raise_steps` and `cil_outcome_*` tactics that drive those proofs.
-/

namespace CIL.Safety

/-- Exactly a thrown `exception`: fuel exhaustion, unsupported instructions and other
    faults never satisfy it. With no handlers, memory after a throw is unobservable. -/
def Raises (program : CIL.Program) (method : Nat) (args : List Value) (memory : Memory)
    (exception : ExceptionIdentity) : Prop :=
  ∃ fuel fault, invoke program fuel method args memory = .error fault ∧
    fault.fault = exception.fault

/-- `Raises` for a run already in progress at `pc`, used while stepping a method body. -/
def RunRaises (program : CIL.Program) (method pc : Nat) (args : List Value) (frame : Frame)
    (stack : List Value) (memory : Memory) (exception : ExceptionIdentity) : Prop :=
  ∃ fuel fault, run program fuel method pc args frame stack memory = .error fault ∧
    fault.fault = exception.fault

/-- A method contract that also names the exception each input raises; `none` is normal
    return. -/
structure OutcomeContract (Input : Type) (Output : Type := List Value)
    extends MethodContract Input Output where
  raises : Input → Memory → Option ExceptionIdentity

/-- For every input meeting the precondition, the method raises exactly the named exception,
    or, when none is named, returns normally as the underlying `MethodContract` requires. -/
def OutcomeContract.Holds {Input Output : Type} (c : OutcomeContract Input Output)
    (program : CIL.Program) (method : Nat) : Prop :=
  ∀ input initial, c.pre input initial →
    match c.raises input initial with
    | some exception => Raises program method (c.args input) initial exception
    | none =>
      ∃ fuel final values,
        invoke program fuel method (c.args input) initial = .ok (final, values) ∧
        Confined (c.footprint input) initial final ∧ c.Returns input initial final values

theorem OutcomeContract.Holds.raising {Input Output : Type} {c : OutcomeContract Input Output}
    {program : CIL.Program} {method : Nat} {input : Input} {initial : Memory}
    {exception : ExceptionIdentity}
    (holds : c.Holds program method) (permitted : c.pre input initial)
    (raised : c.raises input initial = some exception) :
    Raises program method (c.args input) initial exception := by
  have outcome := holds input initial permitted
  rw [raised] at outcome
  exact outcome

theorem OutcomeContract.Holds.returning {Input Output : Type} {c : OutcomeContract Input Output}
    {program : CIL.Program} {method : Nat} {input : Input} {initial : Memory}
    (holds : c.Holds program method) (permitted : c.pre input initial)
    (normal : c.raises input initial = none) :
    ∃ fuel final values,
      invoke program fuel method (c.args input) initial = .ok (final, values) ∧
      Confined (c.footprint input) initial final ∧ c.Returns input initial final values := by
  have outcome := holds input initial permitted
  rw [normal] at outcome
  exact outcome

/-- What an outcome contract establishes for an input it names no exception for: a final
    memory and output with their `CallResult`. -/
theorem OutcomeContract.Holds.result {Input Output : Type} {c : OutcomeContract Input Output}
    {program : CIL.Program} {method : Nat} {input : Input} {initial : Memory}
    (holds : c.Holds program method) (permitted : c.pre input initial)
    (normal : c.raises input initial = none) :
    ∃ final output, CallResult c.toMethodContract program method input initial final output :=
  CallResult.of_returned (WP.adequate.mpr (holds.returning permitted normal))

/-- A normal-return contract is the outcome contract that never raises. -/
theorem MethodContract.Holds.outcomes {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {method : Nat} (holds : c.Holds program method) :
    ({ c with raises := fun _ _ => none } : OutcomeContract Input Output).Holds program method :=
  fun input initial permitted => WP.adequate.mp (holds input initial permitted)

/-- An outcome contract that never raises under its precondition is a normal-return
    contract. -/
theorem OutcomeContract.Holds.normal {Input Output : Type} {c : OutcomeContract Input Output}
    {program : CIL.Program} {method : Nat} (holds : c.Holds program method)
    (never : ∀ input initial, c.pre input initial → c.raises input initial = none) :
    c.toMethodContract.Holds program method :=
  fun input initial permitted =>
    WP.adequate.mpr (holds.returning permitted (never input initial permitted))

/-- One permitted input selects the normal outcome and returns within the contract. -/
def OutcomeContract.HasReturn {Input Output : Type} (c : OutcomeContract Input Output)
    (program : CIL.Program) (method : Nat) : Prop :=
  ∃ input initial, Memory.WellFormed initial ∧ witnessArguments program method (c.args input) ∧
    c.pre input initial ∧ c.raises input initial = none ∧ ∃ fuel final values,
      invoke program fuel method (c.args input) initial = .ok (final, values) ∧
      Confined (c.footprint input) initial final ∧ c.Returns input initial final values

/-- One permitted input selects and reaches the declared exception. -/
def OutcomeContract.HasException {Input Output : Type} (c : OutcomeContract Input Output)
    (program : CIL.Program) (method : Nat) : Prop :=
  ∃ input initial, Memory.WellFormed initial ∧ witnessArguments program method (c.args input) ∧
    c.pre input initial ∧ ∃ exception, c.raises input initial = some exception ∧
      Raises program method (c.args input) initial exception

/-- A normal witness requires an input on the contract's normal path. -/
theorem OutcomeContract.Holds.hasReturn {Input Output : Type} {c : OutcomeContract Input Output}
    {program : CIL.Program} {method : Nat} (holds : c.Holds program method)
    (input : Input) {initial : Memory} (formed : initial.WellFormed)
    (args : witnessArguments program method (c.args input) = true) (pre : c.pre input initial)
    (normal : c.raises input initial = none) : c.HasReturn program method :=
  ⟨input, initial, formed, args, pre, normal, holds.returning pre normal⟩
#print axioms OutcomeContract.Holds.hasReturn

/-- An exceptional witness requires an input selecting that exception. -/
theorem OutcomeContract.Holds.hasException {Input Output : Type} {c : OutcomeContract Input Output}
    {program : CIL.Program} {method : Nat} (holds : c.Holds program method)
    (input : Input) {initial : Memory} (formed : initial.WellFormed)
    (args : witnessArguments program method (c.args input) = true) (pre : c.pre input initial)
    {exception : ExceptionIdentity} (raised : c.raises input initial = some exception) :
    c.HasException program method :=
  ⟨input, initial, formed, args, pre, exception, raised, holds.raising pre raised⟩
#print axioms OutcomeContract.Holds.hasException

/-- How a settled outcome at `input` from `initial` fails `c`: where `c` names an exception,
    anything but a throw of it; otherwise what `MethodContract.Violates` says. -/
def OutcomeContract.Violates {Input Output : Type} (c : OutcomeContract Input Output)
    (input : Input) (initial : Memory) (outcome : Except LocatedFault (Memory × List Value)) :
    Prop :=
  match c.raises input initial, outcome with
  | some exception, .error fault => fault.fault ≠ exception.fault
  | some _, .ok _ => True
  | none, outcome => c.toMethodContract.Violates input initial outcome

/-- A counterexample to `c`: an input and memory meeting `pre` from which the method settles
    outside the contract or never terminates. It is evidence that the method violates the
    contract in the model; a run that reaches an operation the model does not cover
    (`unsupported`), or that exhausts one fuel budget, is no evidence and gives no `Refuted`. -/
def OutcomeContract.Refuted {Input Output : Type} (c : OutcomeContract Input Output)
    (program : CIL.Program) (method : Nat) : Prop :=
  ∃ input initial, c.pre input initial ∧
    Counterexample program method (c.args input) initial (c.Violates input initial)

/-- A refuted outcome contract does not hold. -/
theorem OutcomeContract.Refuted.not_holds {Input Output : Type}
    {c : OutcomeContract Input Output} {program : CIL.Program} {method : Nat}
    (refuted : c.Refuted program method) : ¬ c.Holds program method := by
  intro holds
  obtain ⟨input, initial, permitted, counter⟩ := refuted
  cases named : c.raises input initial with
  | none =>
    obtain ⟨fuel, final, values, ran, framed, returned⟩ := holds.returning permitted named
    have wrong := counter.violates (outcome := .ok (final, values)) trivial ran
    simp only [OutcomeContract.Violates, MethodContract.Violates, named] at wrong
    exact wrong ⟨framed, returned⟩
  | some exception =>
    obtain ⟨fuel, fault, ran, thrown⟩ := holds.raising permitted named
    have wrong := counter.violates (by cases exception <;> simp [Settled, thrown]) ran
    simp only [OutcomeContract.Violates, named] at wrong
    exact wrong thrown

/-- A located definite fault that `c` does not name, on an input meeting the precondition,
    refutes the contract. -/
theorem OutcomeContract.Refuted.of_fault {Input Output : Type}
    {c : OutcomeContract Input Output} {program : CIL.Program} {method observed : Nat}
    {input : Input} {initial : Memory} {fault : LocatedFault}
    (permitted : c.pre input initial) (definite : fault.fault.definite ≠ false)
    (failed : invoke program observed method (c.args input) initial = .error fault)
    (wrong : c.Violates input initial (.error fault)) : c.Refuted program method :=
  ⟨input, initial, permitted, .inl ⟨observed, _, failed, definite, wrong⟩⟩

/-- A return that `c` does not allow, on an input meeting the precondition, refutes it. -/
theorem OutcomeContract.Refuted.of_return {Input Output : Type}
    {c : OutcomeContract Input Output} {program : CIL.Program} {method fuel : Nat}
    {input : Input} {initial final : Memory} {values : List Value}
    (permitted : c.pre input initial)
    (ran : invoke program fuel method (c.args input) initial = .ok (final, values))
    (wrong : c.Violates input initial (.ok (final, values))) : c.Refuted program method :=
  ⟨input, initial, permitted, .inl ⟨fuel, _, ran, trivial, wrong⟩⟩

/-- A run that exhausts every fuel budget on an input meeting the precondition refutes the
    contract, which promises a return or a throw. -/
theorem OutcomeContract.Refuted.of_diverges {Input Output : Type}
    {c : OutcomeContract Input Output} {program : CIL.Program} {method : Nat}
    {input : Input} {initial : Memory} (permitted : c.pre input initial)
    (diverges : Diverges program method (c.args input) initial) :
    c.Refuted program method :=
  ⟨input, initial, permitted, .inr diverges⟩

#print axioms OutcomeContract.Refuted.not_holds
#print axioms OutcomeContract.Refuted.of_fault
#print axioms OutcomeContract.Refuted.of_return
#print axioms OutcomeContract.Refuted.of_diverges

/-- A callee fault reaches the caller with the same fault kind; its location may be
    relocated to the call. -/
theorem run_call_error {program : CIL.Program} {fuel method pc callee : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack arguments rest : List Value}
    {frame : Frame} {memory updated : Memory} {fault : LocatedFault}
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory = .ok (.call callee arguments rest updated))
    (checked : arguments.mapM (checkedValue updated) = .ok arguments)
    (child : invoke program fuel callee arguments updated = .error fault)
    (unprotected : body.unprotectedAt pc = true := by unprotected_at) :
    ∃ located, run program (fuel + 1) method pc args frame stack memory = .error located ∧
      located.fault = fault.fault := by
  cases hb : program[callee]? with
  | none =>
    simp only [invoke_eq, hb] at child
    cases child
    exact ⟨⟨method, pc, .invalidState⟩, by
      simp only [run_succ _ _ _ _ _ _ _ _ (unprotected_of_found methodFound unprotected),
        methodFound, instructionFound, stepped, hb, Except.mapError, Bind.bind,
        Except.bind], rfl⟩
  | some childBody =>
    cases he : enterFrame childBody arguments updated with
    | error entry =>
      simp only [invoke_eq, hb, checked, he, Except.mapError, Bind.bind, Except.bind] at child
      cases child
      exact ⟨⟨method, pc, entry⟩, by
        simp only [run_succ _ _ _ _ _ _ _ _ (unprotected_of_found methodFound unprotected),
          methodFound, instructionFound, stepped, hb, he, Except.mapError,
          Bind.bind, Except.bind], rfl⟩
    | ok entered =>
      obtain ⟨childFrame, childMemory⟩ := entered
      simp only [invoke_eq, hb, checked, he, Except.mapError, Bind.bind, Except.bind] at child
      exact ⟨fault, by
        simp only [run_succ _ _ _ _ _ _ _ _ (unprotected_of_found methodFound unprotected),
        methodFound, instructionFound, stepped, hb, he, child,
        Except.mapError, Bind.bind, Except.bind], rfl⟩

/-- A method raises when its body, started in the frame `invoke` would set up, raises. -/
theorem raises_of_run {program : CIL.Program} {method : Nat} {body : CIL.Method}
    {args : List Value} {frame : Frame} {memory entered : Memory} {exception : ExceptionIdentity}
    (found : program[method]? = some body)
    (checked : args.mapM (checkedValue memory) = .ok args)
    (setup : enterFrame body args memory = .ok (frame, entered))
    (raised : RunRaises program method 0 args frame [] entered exception) :
    Raises program method args memory exception := by
  obtain ⟨fuel, fault, ran, thrown⟩ := raised
  refine ⟨fuel, fault, ?_, thrown⟩
  simp only [invoke_eq, found, checked, setup, Except.mapError, Bind.bind, Except.bind]
  exact ran

/-- A run raises if it raises after one ordinary step. -/
theorem run_next_raises {program : CIL.Program} {method pc target : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack values : List Value}
    {frame nextFrame : Frame} {memory updated : Memory} {exception : ExceptionIdentity}
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory =
      .ok (.next target values nextFrame updated))
    (continuation : RunRaises program method target args nextFrame values updated exception) :
    RunRaises program method pc args frame stack memory exception := by
  obtain ⟨fuel, fault, ran, thrown⟩ := continuation
  exact ⟨fuel + 1, fault, (run_next methodFound instructionFound stepped).trans ran, thrown⟩

/-- A run raises at a step that throws. -/
theorem run_throw_raises {program : CIL.Program} {method pc : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack : List Value} {frame : Frame}
    {memory : Memory}
    {exception : ExceptionIdentity}
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory = .error exception.fault)
    (unprotected : body.unprotectedAt pc = true := by unprotected_at) :
    RunRaises program method pc args frame stack memory exception :=
  ⟨1, ⟨method, pc, exception.fault⟩, by
    simp only [run_succ _ _ _ _ _ _ _ _ (unprotected_of_found methodFound unprotected),
      methodFound, instructionFound, stepped, Except.mapError, Bind.bind,
      Except.bind], rfl⟩

/-- Propagate the exception a callee's contract names for this input. -/
theorem run_call_raises_of_contract {Input Output : Type} {c : OutcomeContract Input Output}
    {program : CIL.Program} {method pc callee : Nat} {body : CIL.Method} {op : CIL.Instruction}
    {args stack arguments rest : List Value} {frame : Frame} {memory updated : Memory}
    {exception : ExceptionIdentity}
    (holds : c.Holds program callee) (input : Input)
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory =
      .ok (.call callee arguments rest updated))
    (encoded : arguments = c.args input)
    (checked : arguments.mapM (checkedValue updated) = .ok arguments)
    (permitted : c.pre input updated) (raised : c.raises input updated = some exception)
    (unprotected : body.unprotectedAt pc = true := by unprotected_at) :
    RunRaises program method pc args frame stack memory exception := by
  subst encoded
  obtain ⟨fuel, fault, invoked, thrown⟩ := holds.raising permitted raised
  obtain ⟨located, ran, same⟩ :=
    run_call_error methodFound instructionFound stepped checked invoked
  exact ⟨fuel + 1, located, ran, same.trans thrown⟩

/-- Continue after a callee whose contract names no exception for this input. -/
theorem run_call_of_outcome {Input Output : Type} {c : OutcomeContract Input Output}
    {program : CIL.Program} {method pc callee : Nat} {body : CIL.Method} {op : CIL.Instruction}
    {args stack arguments rest : List Value} {frame : Frame} {memory updated : Memory}
    {post : Memory → List Value → Prop}
    (holds : c.Holds program callee) (input : Input)
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory =
      .ok (.call callee arguments rest updated))
    (encoded : arguments = c.args input) (permitted : c.pre input updated)
    (normal : c.raises input updated = none)
    (continuation : ∀ final output,
      CallResult c.toMethodContract program callee input updated final output →
      ∃ fuel result returned,
        run program fuel method (pc + 1) args frame (c.results output ++ rest) final =
          .ok (result, returned) ∧
        post result returned) :
    ∃ fuel result returned,
      run program fuel method pc args frame stack memory = .ok (result, returned) ∧
        post result returned := by
  subst encoded
  obtain ⟨final, output, call⟩ := holds.result permitted normal
  obtain ⟨parentFuel, result, returned, resumed, finished⟩ := continuation final output call
  obtain ⟨fuel, composed⟩ :=
    run_call_exists methodFound instructionFound stepped call.invoked ⟨parentFuel, resumed⟩
  exact ⟨fuel, result, returned, composed, finished⟩

/-- Continue after a callee whose contract names no exception into a caller path that
    raises. -/
theorem run_call_raises_after_outcome {Input Output : Type} {c : OutcomeContract Input Output}
    {program : CIL.Program} {method pc callee : Nat} {body : CIL.Method} {op : CIL.Instruction}
    {args stack arguments rest : List Value} {frame : Frame} {memory updated : Memory}
    {exception : ExceptionIdentity}
    (holds : c.Holds program callee) (input : Input)
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory =
      .ok (.call callee arguments rest updated))
    (encoded : arguments = c.args input) (permitted : c.pre input updated)
    (normal : c.raises input updated = none)
    (continuation : ∀ final output,
      CallResult c.toMethodContract program callee input updated final output →
      RunRaises program method (pc + 1) args frame (c.results output ++ rest) final exception) :
    RunRaises program method pc args frame stack memory exception := by
  subst encoded
  obtain ⟨final, output, call⟩ := holds.result permitted normal
  obtain ⟨childFuel, invoked⟩ := call.invoked
  obtain ⟨parentFuel, fault, resumed, thrown⟩ := continuation final output call
  have child := invoke_mono program childFuel parentFuel callee _ updated
    (.ok (final, c.results output)) trivial invoked
  have parent :=
    run_mono program parentFuel childFuel method (pc + 1) args frame _ final (.error fault)
      (by simp [Stable, thrown]) resumed
  rw [Nat.add_comm parentFuel childFuel] at parent
  exact ⟨childFuel + parentFuel + 1, fault,
    run_call_of_invoke methodFound instructionFound stepped child parent, thrown⟩

/-- `run_call_of_outcome` from a well-formed memory, with the frame invariants supplied. -/
theorem run_call_of_outcome_formed {Input Output : Type} {c : OutcomeContract Input Output}
    {program : CIL.Program} {method pc callee : Nat} {body : CIL.Method} {op : CIL.Instruction}
    {args stack arguments rest : List Value} {frame : Frame} {memory updated : Memory}
    {post : Memory → List Value → Prop}
    (holds : c.Holds program callee) (input : Input)
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory =
      .ok (.call callee arguments rest updated))
    (encoded : arguments = c.args input) (permitted : c.pre input updated)
    (formed : memory.WellFormed)
    (normal : c.raises input updated = none)
    (continuation : ∀ final output,
      CallResult c.toMethodContract program callee input updated final output →
      FrameInvariants program memory final →
      ∃ fuel result returned,
        run program fuel method (pc + 1) args frame (c.results output ++ rest) final =
          .ok (result, returned) ∧
        post result returned) :
    ∃ fuel result returned,
      run program fuel method pc args frame stack memory = .ok (result, returned) ∧
        post result returned := by
  subst encoded
  exact run_call_of_outcome holds input methodFound instructionFound stepped rfl permitted normal
    fun final output call => continuation final output call
      (call.frame_invariants methodFound instructionFound stepped formed)

/-- `run_call_raises_after_outcome` from a well-formed memory, with the frame invariants
    supplied. -/
theorem run_call_raises_after_outcome_formed {Input Output : Type}
    {c : OutcomeContract Input Output} {program : CIL.Program}
    {method pc callee : Nat} {body : CIL.Method} {op : CIL.Instruction}
    {args stack arguments rest : List Value} {frame : Frame} {memory updated : Memory}
    {exception : ExceptionIdentity}
    (holds : c.Holds program callee) (input : Input)
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory =
      .ok (.call callee arguments rest updated))
    (encoded : arguments = c.args input) (permitted : c.pre input updated)
    (formed : memory.WellFormed)
    (normal : c.raises input updated = none)
    (continuation : ∀ final output,
      CallResult c.toMethodContract program callee input updated final output →
      FrameInvariants program memory final →
      RunRaises program method (pc + 1) args frame (c.results output ++ rest) final exception) :
    RunRaises program method pc args frame stack memory exception := by
  subst encoded
  exact run_call_raises_after_outcome holds input methodFound instructionFound stepped rfl
    permitted normal
    fun final output call => continuation final output call
      (call.frame_invariants methodFound instructionFound stepped formed)

/-- `exported` follows from `internal`: same encodings and outcome under a weaker pre; on
    return, covering footprint and implied post. -/
structure OutcomeContract.Refines {Input Output : Type}
    (internal exported : OutcomeContract Input Output) : Prop where
  args : ∀ input, exported.args input = internal.args input
  results : ∀ out, exported.results out = internal.results out
  pre : ∀ input initial, exported.pre input initial → internal.pre input initial
  raises : ∀ input initial, exported.pre input initial →
    exported.raises input initial = internal.raises input initial
  footprint : ∀ input initial, exported.pre input initial →
    exported.raises input initial = none →
    ∀ entry ∈ internal.footprint input, ∃ outer ∈ exported.footprint input, Within entry outer
  post : ∀ input initial final out, exported.pre input initial →
    exported.raises input initial = none →
    Confined (internal.footprint input) initial final →
    internal.post input initial final out → exported.post input initial final out

/-- A normal-contract refinement whose outcomes agree under the exported pre refines the
    outcome contracts. -/
theorem OutcomeContract.Refines.of_method {Input Output : Type}
    {internal exported : OutcomeContract Input Output}
    (refines : internal.toMethodContract.Refines exported.toMethodContract)
    (raises : ∀ input initial, exported.pre input initial →
      exported.raises input initial = internal.raises input initial) :
    internal.Refines exported :=
  ⟨refines.args, refines.results, refines.pre, raises,
    fun _ _ permitted _ => refines.footprint _ _ permitted,
    fun _ _ _ _ permitted _ => refines.post _ _ _ _ permitted⟩

theorem OutcomeContract.Refines.refl {Input Output : Type} (c : OutcomeContract Input Output) :
    c.Refines c :=
  .of_method (.refl c.toMethodContract) fun _ _ _ => rfl

theorem OutcomeContract.Refines.trans {Input Output : Type}
    {first middle last : OutcomeContract Input Output}
    (left : first.Refines middle) (right : middle.Refines last) : first.Refines last where
  args input := (right.args input).trans (left.args input)
  results out := (right.results out).trans (left.results out)
  pre _ _ permitted := left.pre _ _ (right.pre _ _ permitted)
  raises _ _ permitted :=
    (right.raises _ _ permitted).trans (left.raises _ _ (right.pre _ _ permitted))
  footprint _ _ permitted normal entry member := by
    have between := right.pre _ _ permitted
    obtain ⟨inner, inside, within⟩ :=
      left.footprint _ _ between ((right.raises _ _ permitted).symm.trans normal) entry member
    obtain ⟨outer, contains, enclosed⟩ := right.footprint _ _ permitted normal inner inside
    exact ⟨outer, contains, within.trans enclosed⟩
  post _ _ _ _ permitted normal framed satisfied :=
    have between := right.pre _ _ permitted
    have inner := (right.raises _ _ permitted).symm.trans normal
    right.post _ _ _ _ permitted normal (framed.widen_within (left.footprint _ _ between inner))
      (left.post _ _ _ _ between inner framed satisfied)

/-- Derive an outcome contract from a proved one it refines; the method is neither unfolded
    nor executed. -/
theorem OutcomeContract.Holds.weaken {Input Output : Type}
    {internal exported : OutcomeContract Input Output}
    {program : CIL.Program} {method : Nat} (holds : internal.Holds program method)
    (refines : internal.Refines exported) : exported.Holds program method := by
  intro input initial permitted
  have outcome := holds input initial (refines.pre _ _ permitted)
  have agree := refines.raises _ _ permitted
  rw [refines.args]
  cases selected : exported.raises input initial with
  | some exception =>
    rw [selected] at agree
    rw [← agree] at outcome
    exact outcome
  | none =>
    rw [selected] at agree
    rw [← agree] at outcome
    obtain ⟨fuel, final, values, invoked, framed, out, encoded, satisfied⟩ := outcome
    refine ⟨fuel, final, values, invoked,
      framed.widen_within (refines.footprint _ _ permitted selected), out, ?_,
      refines.post _ _ _ _ permitted selected framed satisfied⟩
    rw [refines.results]; exact encoded

#print axioms OutcomeContract.Refines.trans
#print axioms OutcomeContract.Holds.weaken
#print axioms OutcomeContract.Holds.result
#print axioms run_call_of_outcome_formed
#print axioms run_call_raises_after_outcome_formed
#print axioms run_call_error
#print axioms run_call_raises_after_outcome
#print axioms run_call_raises_of_contract
#print axioms run_call_of_outcome

/-- Step a `Raises` or `RunRaises` goal through checked instructions to a `throw`,
    leaving each `.call` for `cil_outcome_raise`. -/
syntax "cil_raise_steps_normalized" "[" term,* "]" : tactic

/-- One raising step on the fetched opcode: a `throw` raises here, any other op steps to the
    next pc. -/
syntax "cil_raise_run_step" "[" term,* "]" : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cil_raise_run_step [$facts:term,*]) => withNormalNodes facts.getElems do
    withMainContext do
    let (methodSyntax, instructionSyntax, operation) ←
      cilFetchedOp ``CIL.Safety.run_next_raises some 4 facts.getElems
    evalTactic (← if operation == ``CIL.Instruction.throw then
        `(tactic|
          cil_strict exact CIL.Safety.run_throw_raises $methodSyntax $instructionSyntax
            (by first | rfl | cil_checked_step_normalized [$facts,*]))
      else
        `(tactic| (
          cil_strict cil_refine_by CIL.Safety.run_next_raises $methodSyntax $instructionSyntax
            (by cil_checked_step_normalized [$facts,*]) ?_
          cil_stack_cleanup)))

macro_rules
  | `(tactic| cil_raise_steps_normalized [$facts:term,*]) =>
  `(tactic| (
    try dsimp only [Nat.reduceAdd]
    cil_stack_cleanup
    try (cil_strict refine CIL.Safety.raises_of_run
           (by cil_lookup [$[$facts:term],*])
           (by cil_checked_side [$[$facts:term],*])
           (by cil_enter_setup [$[$facts:term],*]) ?_
         try cil_normalize_frame)
    cil_normal_run
      cil_steps_from "cil_raise_steps took no step: the method or instruction lookup, or the \
        first step, did not close; pass the lookup hypothesis, feature facts or step facts"
        cil_raise_run_step [$[$facts:term],*]))

/-- Step a `Raises` or `RunRaises` goal to a `throw`, after normalising the step facts. Use on
    a raising path; each `.call` on the way is left for `cil_outcome_raise` or
    `cil_outcome_call`. -/
syntax "cil_raise_steps" "[" term,* "]" : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cil_raise_steps [$facts:term,*]) => do
    let prepared ← prepareStepFacts facts.getElems
    withMainContext <|
      evalTactic (← `(tactic| cil_raise_steps_normalized [$[$prepared:term],*]))

/-- At a `bind_call` site, continue past a callee whose contract names no exception for this
    input, in a returning or a raising caller goal, leaving the `precondition`, the `raises`
    equation and the continuation. -/
syntax "cil_outcome_call" term:max term:max " at " ident "[" term,* "]" : tactic

macro_rules
  | `(tactic| cil_outcome_call $holds $input at $site:ident [$facts:term,*]) =>
  `(tactic| (
    first
    | refine CIL.Safety.run_call_raises_after_outcome $holds $input
        (by cil_lookup [$[$facts:term],*]) $(Lean.mkIdent (site.getId ++ `call))
        (by cil_checked_step [$[$facts:term],*]) (by rfl) ?precondition ?raises ?_
    | refine CIL.Safety.run_call_of_outcome $holds $input
        (by cil_lookup [$[$facts:term],*]) $(Lean.mkIdent (site.getId ++ `call))
        (by cil_checked_step [$[$facts:term],*]) (by rfl) ?precondition ?raises ?_
    cil_name_obligations $holds))

/-- `cil_outcome_call` through the `_formed` theorems: leaves the `precondition`, the caller
    memory's `wellFormed`, the `raises` equation, then the continuation with both invariants. -/
syntax "cil_formed_outcome_call" term:max term:max " at " ident "[" term,* "]" : tactic

macro_rules
  | `(tactic| cil_formed_outcome_call $holds $input at $site:ident [$facts:term,*]) =>
  `(tactic| (
    first
    | refine CIL.Safety.run_call_raises_after_outcome_formed $holds $input
        (by cil_lookup [$[$facts:term],*]) $(Lean.mkIdent (site.getId ++ `call))
        (by cil_checked_step [$[$facts:term],*]) (by rfl) ?precondition ?wellFormed ?raises ?_
    | refine CIL.Safety.run_call_of_outcome_formed $holds $input
        (by cil_lookup [$[$facts:term],*]) $(Lean.mkIdent (site.getId ++ `call))
        (by cil_checked_step [$[$facts:term],*]) (by rfl) ?precondition ?wellFormed ?raises ?_
    cil_name_obligations $holds))

/-- At a `bind_call` site, propagate the exception the callee's contract names for this
    input, leaving the `precondition` and the `raises` equation. -/
syntax "cil_outcome_raise" term:max term:max " at " ident "[" term,* "]" : tactic

macro_rules
  | `(tactic| cil_outcome_raise $holds $input at $site:ident [$facts:term,*]) =>
  `(tactic| (
    refine CIL.Safety.run_call_raises_of_contract $holds $input
      (by cil_lookup [$[$facts:term],*]) $(Lean.mkIdent (site.getId ++ `call))
      (by cil_checked_step [$[$facts:term],*]) (by rfl)
      (by cil_checked_side [$[$facts:term],*]) ?precondition ?raises
    cil_name_obligations $holds))

end CIL.Safety
