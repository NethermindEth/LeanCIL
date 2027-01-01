import CIL.Safety.ExecutionInvariants

/-!
# Memories observed along a run

`RunVisits` relates a starting state to the memory observed at instructions, calls, handler
entries and frame retirement on return. The lifetime and static world proofs in
`ExecutionLifetime` and `ExecutionStaticWorld` apply at these points even if the run later
faults or exhausts fuel. A caller observes a child's fault at handler entry, after recovery.
-/

namespace CIL.Safety

/-- A nested call or constructor invokes exactly these captured arguments. -/
def FrameAction.child (action : FrameAction) (callee : Nat) (arguments : List Value) : Prop :=
  (∃ rest, action = .call callee arguments rest action.memory) ∨
  ∃ rest frame temporary kind,
    action = .construct callee arguments rest frame temporary kind action.memory

/-- Memory observations at CIL boundaries, including prefixes of executions
    which later fault. A caller resumes after a child returns or a handler accepts its fault. -/
inductive RunVisits (program : CIL.Program) : Nat → Nat → Nat → List Value → Frame →
    List Value → Memory → Memory → Prop where
  | initial {fuel method pc args frame stack m} :
      RunVisits program fuel method pc args frame stack m m
  | stepped {fuel method pc args frame stack m action}
      (step : ProgramStep program method pc args frame stack m action) :
      RunVisits program (fuel + 1) method pc args frame stack m action.memory
  | next {fuel method pc args frame stack m target values nextFrame updated observed}
      (step : ProgramStep program method pc args frame stack m
        (.next target values nextFrame updated))
      (later : RunVisits program fuel method target args nextFrame values updated observed) :
      RunVisits program (fuel + 1) method pc args frame stack m observed
  | entered {fuel method pc args frame stack m action callee arguments child childFrame childMemory}
      (step : ProgramStep program method pc args frame stack m action)
      (call : action.child callee arguments) (lookup : program[callee]? = some child)
      (enter : enterFrame child arguments action.memory = .ok (childFrame, childMemory)) :
      RunVisits program (fuel + 1) method pc args frame stack m childMemory
  | child {fuel method pc args frame stack m action callee arguments child childFrame childMemory
        observed}
      (step : ProgramStep program method pc args frame stack m action)
      (call : action.child callee arguments) (lookup : program[callee]? = some child)
      (enter : enterFrame child arguments action.memory = .ok (childFrame, childMemory))
      (later : RunVisits program fuel callee 0 arguments childFrame [] childMemory observed) :
      RunVisits program (fuel + 1) method pc args frame stack m observed
  /-- A tail callee starts only after frame retirement and successful argument rechecking. -/
  | tailChild {fuel method pc args frame stack m callee arguments updated body child checked
        childFrame childMemory observed}
      (step : ProgramStep program method pc args frame stack m
        (.tailCall callee arguments updated))
      (bodyLookup : program[method]? = some body)
      (lookup : program[callee]? = some child)
      (returns : (child.returnsValue != body.returnsValue) = false)
      (check : arguments.mapM (checkedValue (leaveFrame frame updated)) = .ok checked)
      (enter : enterFrame child checked (leaveFrame frame updated) =
        .ok (childFrame, childMemory))
      (later : RunVisits program fuel callee 0 checked childFrame [] childMemory observed) :
      RunVisits program (fuel + 1) method pc args frame stack m observed
  /-- Frame retirement occurs before a tail callee can observe its arguments. -/
  | tailExpired {fuel method pc args frame stack m callee arguments updated body child}
      (step : ProgramStep program method pc args frame stack m
        (.tailCall callee arguments updated))
      (bodyLookup : program[method]? = some body)
      (lookup : program[callee]? = some child)
      (returns : (child.returnsValue != body.returnsValue) = false) :
      RunVisits program (fuel + 1) method pc args frame stack m (leaveFrame frame updated)
  | callContinue {fuel method pc args frame stack m callee arguments rest updated child
        childFrame childMemory returned result observed}
      (step : ProgramStep program method pc args frame stack m
        (.call callee arguments rest updated))
      (lookup : program[callee]? = some child)
      (enter : enterFrame child arguments updated = .ok (childFrame, childMemory))
      (finish : run program fuel callee 0 arguments childFrame [] childMemory =
        .ok (returned, result))
      (later : RunVisits program fuel method (pc + 1) args frame (result ++ rest) returned
        observed) :
      RunVisits program (fuel + 1) method pc args frame stack m observed
  | constructContinue {fuel method pc args frame stack m callee arguments rest nextFrame
        temporary kind updated child childFrame childMemory returned value observed}
      (step : ProgramStep program method pc args frame stack m
        (.construct callee arguments rest nextFrame temporary kind updated))
      (lookup : program[callee]? = some child)
      (enter : enterFrame child arguments updated = .ok (childFrame, childMemory))
      (finish : run program fuel callee 0 arguments childFrame [] childMemory = .ok (returned, []))
      (load : loadLocal returned (constructorSlot kind temporary) = .ok value)
      (later : RunVisits program fuel method (pc + 1) args nextFrame (value :: rest) returned
        observed) :
      RunVisits program (fuel + 1) method pc args frame stack m observed
  /-- An instruction fails and its handler receives the recovered state. -/
  | caught {fuel method pc args frame stack memory body op fault target values resumed
        handled observed}
      (found : program[method]? = some body) (fetched : body.code[pc]? = some op)
      (failed : step body op pc args frame stack memory = .error fault)
      (recovered : recover method body pc frame memory
        ⟨⟨method, pc, fault⟩, memory, leaveFrame frame memory,
          raisedException body pc op stack fault (thrownReference memory op stack)⟩ =
            .ok (target, values, resumed, handled))
      (later : RunVisits program fuel method target args resumed values handled observed) :
      RunVisits program (fuel + 1) method pc args frame stack memory observed
  /-- A raised exception, including a pending raise at endfinally, enters another handler. -/
  | raiseCaught {fuel method pc args frame stack memory body op location object raisedFrame
        updated target values resumed handled observed}
      (found : program[method]? = some body) (fetched : body.code[pc]? = some op)
      (stepped : step body op pc args frame stack memory =
        .ok (.raise location object raisedFrame updated))
      (recovered : recover method body pc raisedFrame updated
        ⟨location, updated, leaveFrame raisedFrame updated,
          raisedException body pc op stack location.fault object⟩ =
            .ok (target, values, resumed, handled))
      (later : RunVisits program fuel method target args resumed values handled observed) :
      RunVisits program (fuel + 1) method pc args frame stack memory observed
  /-- A call unwinds its child before the caller handles the fault. -/
  | callCaught {fuel method pc args frame stack memory body op callee arguments rest updated
        child childFrame childMemory childState target values resumed handled observed}
      (found : program[method]? = some body) (fetched : body.code[pc]? = some op)
      (stepped : step body op pc args frame stack memory =
        .ok (.call callee arguments rest updated))
      (lookup : program[callee]? = some child)
      (enter : enterFrame child arguments updated = .ok (childFrame, childMemory))
      (childTrace : OutcomeTrace program fuel callee 0 arguments childFrame [] childMemory
        (.error childState))
      (recovered : recover method body pc frame childState.unwoundMemory
        (childState.unwind frame) = .ok (target, values, resumed, handled))
      (later : RunVisits program fuel method target args resumed values handled observed) :
      RunVisits program (fuel + 1) method pc args frame stack memory observed
  /-- A constructor unwinds its child into the frame that owns the temporary. -/
  | constructCaught {fuel method pc args frame stack memory body op callee arguments rest
        nextFrame temporary kind updated child childFrame childMemory childState target values
        resumed handled observed}
      (found : program[method]? = some body) (fetched : body.code[pc]? = some op)
      (stepped : step body op pc args frame stack memory =
        .ok (.construct callee arguments rest nextFrame temporary kind updated))
      (lookup : program[callee]? = some child)
      (enter : enterFrame child arguments updated = .ok (childFrame, childMemory))
      (childTrace : OutcomeTrace program fuel callee 0 arguments childFrame [] childMemory
        (.error childState))
      (recovered : recover method body pc nextFrame childState.unwoundMemory
        (childState.unwind nextFrame) = .ok (target, values, resumed, handled))
      (later : RunVisits program fuel method target args resumed values handled observed) :
      RunVisits program (fuel + 1) method pc args frame stack memory observed
  | expired {fuel method pc args frame stack m result updated}
      (step : ProgramStep program method pc args frame stack m (.returned result updated)) :
      RunVisits program (fuel + 1) method pc args frame stack m (leaveFrame frame updated)

/-- Every memory observed along a run from well-formed memory and an issued activation is
    well-formed. -/
theorem runVisits_wellFormed {program : CIL.Program} {fuel method pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {m observed : Memory}
    (visit : RunVisits program fuel method pc args frame stack m observed)
    (hm : m.WellFormed) (issued : frame.activation ≤ m.nextIdentity) :
    observed.WellFormed := by
  induction visit with
  | initial => exact hm
  | stepped step => exact programStep_preserves_wellFormed _ _ _ _ _ _ _ _ hm step issued
  | next step _ ih =>
    exact ih (programStep_preserves_wellFormed _ _ _ _ _ _ _ _ hm step issued)
      (programStep_activation_issued step issued)
  | entered step _ _ enter =>
    exact enterFrame_preserves_wellFormed _ _ _ _ _
      (programStep_preserves_wellFormed _ _ _ _ _ _ _ _ hm step issued) enter
  | child step _ _ enter _ ih =>
    exact ih (enterFrame_preserves_wellFormed _ _ _ _ _
      (programStep_preserves_wellFormed _ _ _ _ _ _ _ _ hm step issued) enter)
      (enterFrame_issued enter)
  | tailChild step _ _ _ _ enter _ ih =>
    exact ih (enterFrame_preserves_wellFormed _ _ _ _ _
      (leaveFrame_preserves_wellFormed _ _
        (programStep_preserves_wellFormed _ _ _ _ _ _ _ _ hm step issued)) enter)
      (enterFrame_issued enter)
  | tailExpired step _ _ _ =>
    exact leaveFrame_preserves_wellFormed _ _
      (programStep_preserves_wellFormed _ _ _ _ _ _ _ _ hm step issued)
  | callContinue step _ enter finish _ ih
  | constructContinue step _ enter finish _ _ ih =>
    have childFormed := enterFrame_preserves_wellFormed _ _ _ _ _
      (programStep_preserves_wellFormed _ _ _ _ _ _ _ _ hm step issued) enter
    exact ih (run_preserves_wellFormed _ _ _ _ _ _ _ _ _ _ childFormed finish
        (enterFrame_issued enter))
      (Nat.le_trans (programStep_activation_issued step issued)
        (Nat.le_trans (enterFrame_setup _ _ _ _ _ enter).fresh.1.next
          (run_ok_trace finish).nextIdentity_le))
  | caught _ _ _ recovered _ ih =>
    have entered := recover_ok_effect recovered
    exact ih (entered.wellFormed hm)
      (by rw [(recover_ok_frame recovered).1]; exact Nat.le_trans issued entered.allocations.next)
  | raiseCaught _ _ stepped recovered _ ih =>
    have entered := recover_ok_effect recovered
    exact ih (entered.wellFormed (step_preserves_wellFormed _ _ _ _ _ _ _ _ hm stepped issued))
      (by
        rw [(recover_ok_frame recovered).1]
        exact Nat.le_trans (step_activation_issued stepped issued) entered.allocations.next)
  | callCaught _ _ stepped _ enter child recovered _ ih
  | constructCaught _ _ stepped _ enter child recovered _ ih =>
    have updated := step_preserves_wellFormed _ _ _ _ _ _ _ _ hm stepped issued
    have childFormed := enterFrame_preserves_wellFormed _ _ _ _ _ updated enter
    have unwound := (child.wellFormed childFormed (enterFrame_issued enter)).2
    have entered := recover_ok_effect recovered
    refine ih (entered.wellFormed unwound) ?_
    rw [(recover_ok_frame recovered).1]
    exact Nat.le_trans (step_activation_issued stepped issued)
      (Nat.le_trans (enterFrame_setup _ _ _ _ _ enter).fresh.1.next
        (Nat.le_trans child.nextIdentity_le.2 entered.allocations.next))
  | expired step =>
    exact leaveFrame_preserves_wellFormed _ _
      (programStep_preserves_wellFormed _ _ _ _ _ _ _ _ hm step issued)

#print axioms runVisits_wellFormed

/-- A successful outcome trace visits its final memory, including when the path through the
    method enters a handler after an instruction, call or constructor faults. -/
theorem OutcomeTrace.success_visits {program : CIL.Program} {fuel method pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {memory final : Memory}
    {values : List Value} {outcome : Except FaultState (Memory × List Value)}
    (trace : OutcomeTrace program fuel method pc args frame stack memory outcome)
    (ended : outcome = .ok (final, values)) :
    RunVisits program fuel method pc args frame stack memory final := by
  induction trace with
  | returned found fetched stepped _ =>
    cases ended
    exact .expired ⟨_, _, found, fetched, stepped⟩
  | next found fetched stepped _ ih =>
    exact .next ⟨_, _, found, fetched, stepped⟩ (ih ended)
  | caught found fetched failed recovered _ ih =>
    exact .caught found fetched failed recovered (ih ended)
  | raiseCaught found fetched stepped recovered _ ih =>
    exact .raiseCaught found fetched stepped recovered (ih ended)
  | tailed found fetched stepped lookup returns check enter _ ih =>
    exact .tailChild ⟨_, _, found, fetched, stepped⟩ found lookup returns check enter (ih ended)
  | called found fetched stepped lookup enter child _ _ ih =>
    exact .callContinue ⟨_, _, found, fetched, stepped⟩ lookup enter child.run_eq (ih ended)
  | constructed found fetched stepped lookup enter child load _ _ ih =>
    exact .constructContinue ⟨_, _, found, fetched, stepped⟩ lookup enter child.run_eq load
      (ih ended)
  | callCaught found fetched stepped lookup enter child recovered _ _ ih =>
    exact .callCaught found fetched stepped lookup enter child recovered (ih ended)
  | constructCaught found fetched stepped lookup enter child recovered _ _ ih =>
    exact .constructCaught found fetched stepped lookup enter child recovered (ih ended)
  | exhausted | missing | faulted | raised | callMissing | callUnentered | tailMissing
  | tailMismatched | constructMissing | constructUnentered | tailUnchecked | tailUnentered
  | returnUnchecked | callFaulted | constructFaulted | constructValued | constructUnloaded =>
    cases ended
#print axioms OutcomeTrace.success_visits

/-- The final memory of a successful run is one of its observed memories. -/
theorem run_success_visits (program : CIL.Program) (fuel method pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (m final : Memory)
    (values : List Value)
    (h : run program fuel method pc args frame stack m = .ok (final, values)) :
    RunVisits program fuel method pc args frame stack m final :=
  (run_ok_trace h).success_visits rfl

#print axioms run_success_visits

end CIL.Safety
