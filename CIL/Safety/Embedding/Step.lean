import CIL.Embedding.BaseStep
import CIL.Extraction.KernelEquation
import CIL.Safety.HandlerSteps
import CIL.Safety.OperandSteps
import CIL.TermAccess

/-!
# Relabeled steps

One checked step of a relabeled instruction at a renamed pc produces the relabeled
action, provided the fallthrough pc, profile, return arity and static descriptor agree.
`step_relabel` covers successful steps and `step_raise` covers thrown exceptions; other
faults are not matched. `Embedding.Simulation` lifts both to whole runs.

The per-instruction lemmas follow the dispatcher in `CIL/Safety/Execution.lean`: value-only
instructions reuse the base-step lemmas of `CIL.Embedding.BaseStep`. Instructions whose case
depends on the kind of an operand prove `StepOutcome`, which covers a success and a throw
together, and the rest replay both steps in lockstep with the tactics defined here.
-/

namespace CIL.Safety

open CIL.Embedding

/-- Renames the pc an action resumes at; calls, constructions and returns are unchanged. -/
def FrameAction.relabel (r : Nat → Nat) : FrameAction → FrameAction
  | .next target stack frame memory => .next (r target) stack frame memory
  | action => action

/-- A call's runtime model reads its pc only to continue at the next one. -/
theorem modelStep_at (model : Option CIL.RuntimeModel) (body : CIL.Method) (pc : Nat)
    (frame : Frame) (stack : List Value) (memory : Memory) :
    modelStep model body pc frame stack memory =
      FrameAction.relabel (fun _ => pc + 1) <$> modelStep model body 0 frame stack memory := by
  unfold modelStep observedCall runModel intrinsicCall featureCall referenceCompareCall
    referenceSubtractCall typedTransferCall skipInitCall spanInPlaceCall
  repeat' first
    | rfl
    | (simp only [map_bind, map_pure, FrameAction.relabel]; done)
    | (apply bind_congr; intro)
    | split
    | simp only [map_bind]

#print axioms modelStep_at

/-- A runtime model that continues at one pc continues alike at another, in a body of the same
    profile. -/
theorem modelStep_move {model : Option CIL.RuntimeModel} {moved body : CIL.Method} {pc q : Nat}
    {frame changed : Frame} {stack values : List Value} {memory final : Memory}
    (profile : moved.profile = body.profile)
    (executed : modelStep model body pc frame stack memory =
      .ok (.next (pc + 1) values changed final)) :
    modelStep model moved q frame stack memory = .ok (.next (q + 1) values changed final) := by
  rw [modelStep_profile_congr profile, modelStep_at (pc := q)]
  rw [modelStep_at (pc := pc)] at executed
  cases zero : modelStep model body 0 frame stack memory with
  | error fault => simp [zero, Functor.map, Except.map] at executed
  | ok action =>
    simp only [zero, Functor.map, Except.map, Except.ok.injEq] at executed ⊢
    cases action <;> simp_all [FrameAction.relabel]

#print axioms modelStep_move

/-- A runtime model that faults at one pc faults alike at another, in a body of the same
    profile. -/
theorem modelStep_move_error {model : Option CIL.RuntimeModel} {moved body : CIL.Method}
    {pc q : Nat} {frame : Frame} {stack : List Value} {memory : Memory} {fault : ExecutionFault}
    (profile : moved.profile = body.profile)
    (executed : modelStep model body pc frame stack memory = .error fault) :
    modelStep model moved q frame stack memory = .error fault := by
  rw [modelStep_profile_congr profile, modelStep_at (pc := q)]
  rw [modelStep_at (pc := pc)] at executed
  cases zero : modelStep model body 0 frame stack memory with
  | error other => simp_all [Functor.map, Except.map]
  | ok action => simp [zero, Functor.map, Except.map] at executed

#print axioms modelStep_move_error

/-- `String.Create` reads its pc only to continue at the next one. -/
theorem callbackCall_at (method : CIL.Extraction.MethodRef) (catalog : List CIL.ManagedTarget)
    (tail : Bool) (pc : Nat) (frame : Frame) (stack : List Value) (memory : Memory) :
    callbackCall method catalog tail pc frame stack memory =
      FrameAction.relabel (fun _ => pc + 1) <$>
        callbackCall method catalog tail 0 frame stack memory := by
  unfold callbackCall stringCreateStep
  repeat' first
    | rfl
    | (simp only [map_bind, map_pure, FrameAction.relabel]; done)
    | (apply bind_congr; intro)
    | split
    | simp only [map_bind]

#print axioms callbackCall_at

/-- `String.Create` that continues at one pc continues alike at another.
    Otherwise it enters the same callback at both. -/
theorem callbackCall_move {method : CIL.Extraction.MethodRef} {catalog : List CIL.ManagedTarget}
    {tail : Bool} {pc q : Nat} {frame : Frame} {stack : List Value} {memory : Memory}
    {action : FrameAction} (r : Nat → Nat) (next : r (pc + 1) = q + 1)
    (executed : callbackCall method catalog tail pc frame stack memory = .ok action) :
    callbackCall method catalog tail q frame stack memory = .ok (action.relabel r) := by
  rw [callbackCall_at (pc := q)]
  rw [callbackCall_at (pc := pc)] at executed
  cases zero : callbackCall method catalog tail 0 frame stack memory with
  | error fault => simp [zero, Functor.map, Except.map] at executed
  | ok first =>
    simp only [zero, Functor.map, Except.map, Except.ok.injEq] at executed ⊢
    subst executed
    cases first <;> simp_all [FrameAction.relabel]

#print axioms callbackCall_move

/-- `String.Create` that faults at one pc faults alike at another. -/
theorem callbackCall_move_error {method : CIL.Extraction.MethodRef}
    {catalog : List CIL.ManagedTarget} {tail : Bool} {pc q : Nat} {frame : Frame}
    {stack : List Value} {memory : Memory} {fault : ExecutionFault}
    (executed : callbackCall method catalog tail pc frame stack memory = .error fault) :
    callbackCall method catalog tail q frame stack memory = .error fault := by
  rw [callbackCall_at (pc := q)]
  rw [callbackCall_at (pc := pc)] at executed
  cases zero : callbackCall method catalog tail 0 frame stack memory with
  | error other => simp_all [Functor.map, Except.map]
  | ok action => simp [zero, Functor.map, Except.map] at executed

#print axioms callbackCall_move_error

/-- What one expected step at `pc` and its actual counterpart at `q` must share. -/
structure StepContext (expected actual : CIL.Method) (r : Nat → Nat) (op : CIL.Instruction)
    (pc q : Nat) :
    Prop where
  profile : actual.profile = expected.profile
  returnsValue : actual.returnsValue = expected.returnsValue
  declared : actual.declared = expected.declared
  environment : actual.environment = expected.environment
  arguments : actual.argumentAccess = expected.argumentAccess
  statics : actual.staticAt q = expected.staticAt pc
  link : actual.linkAt q = expected.linkAt pc
  next : op.continues = true → r (pc + 1) = q + 1
  /-- Exception clauses name pcs, so an instruction that reads them is related only in bodies
      without clauses. -/
  handlers : op.readsClauses = true → expected.handlers = [] ∧ actual.handlers = []

/-- A successful expected step is matched by the relabeled step at the renamed pc. -/
def StepRelabel (op : CIL.Instruction) : Prop :=
  ∀ (expected actual : CIL.Method) (r : Nat → Nat) (pc q : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) (m : Memory) (action : FrameAction),
    StepContext expected actual r op pc q →
    step expected op pc args frame stack m = .ok action →
    step actual (op.relabel r) q args frame stack m = .ok (action.relabel r)

/-- `ldsfld` at two pcs that resolve the same descriptor loads the same value. -/
theorem staticLoad_congr {expected actual : CIL.Method} {pc q : Nat}
    (same : actual.staticAt q = expected.staticAt pc) (memory : Memory) :
    staticLoad actual q memory = staticLoad expected pc memory := by
  unfold staticLoad
  rw [same]

#print axioms staticLoad_congr

/-- `ldsflda` at two pcs that resolve the same descriptor gives the same storage. -/
theorem staticAddress_congr {expected actual : CIL.Method} {pc q : Nat}
    (same : actual.staticAt q = expected.staticAt pc) (memory : Memory) :
    staticAddress actual q memory = staticAddress expected pc memory := by
  unfold staticAddress
  rw [same]

#print axioms staticAddress_congr

/-- The shared tail of `step` for instructions without a dedicated case. -/
theorem fallback_relabel {r : Nat → Nat} {pc q : Nat} {profile : FeatureProfile}
    {stack : List Value} {frame : Frame} {m : Memory} {action : FrameAction} (op : CIL.Instruction)
    (arity : pureArity (op.relabel r) = pureArity op)
    (base : pureArity op ≠ none → BaseRelabel op)
    (plain : pureArity op = none → ∀ result, instruction op stack m = .ok result →
      instruction (op.relabel r) stack m = .ok result ∧ r (pc + 1) = q + 1)
    (next : op.continues = true → r (pc + 1) = q + 1)
    (h : (match pureArity op with
    | some argc =>
      if stack.length < argc then Except.error ExecutionFault.invalidState
      else do
        let values ← scalars (List.take argc stack)
        match CIL.step op false none pc values (fun _ => none) profile with
          | some (CIL.Action.next target result _) => do
            let result ← List.mapM (checkedValue m) (List.map Value.scalar result)
            Pure.pure (FrameAction.next target (result ++ List.drop argc stack) frame m)
          | _ => Except.error ExecutionFault.invalidState
    | none => do
      let __x ← instruction op stack m
      Pure.pure (FrameAction.next (pc + 1) __x.snd frame __x.fst)) = Except.ok action) :
    (match pureArity (op.relabel r) with
    | some argc =>
      if stack.length < argc then Except.error ExecutionFault.invalidState
      else do
        let values ← scalars (List.take argc stack)
        match CIL.step (op.relabel r) false none q values (fun _ => none) profile with
          | some (CIL.Action.next target result _) => do
            let result ← List.mapM (checkedValue m) (List.map Value.scalar result)
            Pure.pure (FrameAction.next target (result ++ List.drop argc stack) frame m)
          | _ => Except.error ExecutionFault.invalidState
    | none => do
      let __x ← instruction (op.relabel r) stack m
      Pure.pure (FrameAction.next (q + 1) __x.snd frame __x.fst)) =
        Except.ok (action.relabel r) := by
  rw [arity]
  cases hp : pureArity op with
  | none =>
    rw [hp] at h
    simp only [bind, Except.bind] at h ⊢
    cases hi : instruction op stack m with
    | error _ => rw [hi] at h; cases h
    | ok result =>
      rw [hi] at h
      obtain ⟨same, next⟩ := plain hp result hi
      rw [same, ← next]
      cases h
      rfl
  | some argc =>
    rw [hp] at h
    simp only at h ⊢
    split at h
    · cases h
    · rename_i short
      simp only [short, ↓reduceIte]
      simp only [bind, Except.bind] at h ⊢
      cases hs : scalars (List.take argc stack) with
      | error _ => rw [hs] at h; cases h
      | ok values =>
        rw [hs] at h
        simp only at h ⊢
        split at h
        · rename_i target result memory found
          rw [base (by simp [hp]) r pc q values profile target result memory next found]
          simp only at h ⊢
          cases hc : List.mapM (checkedValue m) (List.map Value.scalar result) with
          | error _ => rw [hc] at h; cases h
          | ok checked => rw [hc] at h; cases h; rfl
        · cases h

/-- A successful step passed the unspecified-bits guard. -/
private theorem observer_ok {observed : Bool} {result : ExecutionResult FrameAction}
    {action : FrameAction}
    (h : (if observed then .error (.unsupported "Instruction observes unspecified vector bits")
      else result) = .ok action) :
    observed = false ∧ result = .ok action := by
  cases observed with
  | false => exact ⟨rfl, h⟩
  | true => cases h

/-- A step that throws passed the unspecified-bits guard. -/
private theorem observer_thrown {observed : Bool} {result : ExecutionResult FrameAction}
    {exception : ExceptionIdentity}
    (h : (if observed then .error (.unsupported "Instruction observes unspecified vector bits")
      else result) = .error exception.fault) :
    observed = false ∧ result = .error exception.fault := by
  cases observed with
  | false => exact ⟨rfl, h⟩
  | true => cases exception <;> cases h

/-- A goal guarded by an observer check that passed reduces directly to its else branch. -/
private theorem observer_if_false {observed : Bool} {result expected : ExecutionResult FrameAction}
    (clear : observed = false) (body : result = expected) :
    (if observed then .error (.unsupported "Instruction observes unspecified vector bits")
      else result) = expected := by
  simp only [clear, Bool.false_eq_true, ↓reduceIte, body]

set_option hygiene false in
/-- Discharges the unspecified-bits guard at the head of `step` in `h` and the goal, when
    `h` is a success or a throw; otherwise does nothing. -/
macro "step_observers" : tactic => `(tactic| (
  first
  | (obtain ⟨observed, h⟩ := observer_ok h
     refine observer_if_false observed ?_)
  | (obtain ⟨observed, h⟩ := observer_thrown h
     refine observer_if_false observed ?_)
  | skip))

set_option hygiene false in
/-- Replays the shared monadic prefix of both steps, then matches the final action. -/
macro "lockstep" : tactic => `(tactic| (
  repeat (obtain ⟨_, found, h⟩ := except_bind_ok h; simp only [found, ok_bind_eq])
  cases h
  first
  | rfl
  | (simp only [FrameAction.relabel]; rw [context.next rfl]; rfl)))

set_option hygiene false in
/-- Introduces a `StepRelabel` or `StepRaise` goal, unfolds both steps and clears the guard. -/
macro "explicit_intro" : tactic => `(tactic| (
  intro expected actual r pc q args frame stack m action context h
  unfold step referenceCompareCall referenceSubtractCall at h ⊢
  dsimp only [CIL.Instruction.relabel] at h ⊢
  step_observers))

set_option hygiene false in
/-- `explicit_intro`, then rewrites the profile and return arity where they occur. -/
macro "plain_cases" : tactic => `(tactic| (
  intro expected actual r pc q args frame stack m action context h
  unfold step at h ⊢
  dsimp only [CIL.Instruction.relabel] at h ⊢
  step_observers
  (try rw [context.profile])
  (try rw [context.returnsValue])))

set_option hygiene false in
/-- Reads the call site's link in both steps through the context and splits on it: a link of
    another kind faults alike in both, and the matching one is substituted in the goal. -/
macro "link_cases" : tactic => `(tactic| (
  rw [context.link]
  split at h
  rotate_left
  · first | cases h | (simp [unlinkedCall] at h)
  try simp only [‹expected.linkAt pc = _›]))

set_option hygiene false in
/-- Splits an optional lookup shared by both steps. -/
macro "lookup_lockstep" : tactic => `(tactic| (
  split at h
  · rename_i found
    (try simp only [found])
    lockstep
  · cases h))

/-- An expected step that throws is matched by the same throw from the relabeled step at the
    renamed pc. -/
def StepRaise (op : CIL.Instruction) : Prop :=
  ∀ (expected actual : CIL.Method) (r : Nat → Nat) (pc q : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) (m : Memory) (exception : ExceptionIdentity),
    StepContext expected actual r op pc q →
    step expected op pc args frame stack m = .error exception.fault →
    step actual (op.relabel r) q args frame stack m = .error exception.fault

/-- The shared tail of `step` throws only from `instruction`, which both steps share. -/
theorem fallback_raise {r : Nat → Nat} {pc q : Nat} {profile : FeatureProfile}
    {stack : List Value} {frame : Frame} {m : Memory} {exception : ExceptionIdentity}
    (op : CIL.Instruction)
    (arity : pureArity (op.relabel r) = pureArity op)
    (base : pureArity op ≠ none → BaseRelabel op)
    (plain : pureArity op = none → instruction op stack m = .error exception.fault →
      instruction (op.relabel r) stack m = .error exception.fault)
    (next : op.continues = true → r (pc + 1) = q + 1)
    (h : (match pureArity op with
    | some argc =>
      if stack.length < argc then Except.error ExecutionFault.invalidState
      else do
        let values ← scalars (List.take argc stack)
        match CIL.step op false none pc values (fun _ => none) profile with
          | some (CIL.Action.next target result _) => do
            let result ← List.mapM (checkedValue m) (List.map Value.scalar result)
            Pure.pure (FrameAction.next target (result ++ List.drop argc stack) frame m)
          | _ => Except.error ExecutionFault.invalidState
    | none => do
      let __x ← instruction op stack m
      Pure.pure (FrameAction.next (pc + 1) __x.snd frame __x.fst)) =
        Except.error exception.fault) :
    (match pureArity (op.relabel r) with
    | some argc =>
      if stack.length < argc then Except.error ExecutionFault.invalidState
      else do
        let values ← scalars (List.take argc stack)
        match CIL.step (op.relabel r) false none q values (fun _ => none) profile with
          | some (CIL.Action.next target result _) => do
            let result ← List.mapM (checkedValue m) (List.map Value.scalar result)
            Pure.pure (FrameAction.next target (result ++ List.drop argc stack) frame m)
          | _ => Except.error ExecutionFault.invalidState
    | none => do
      let __x ← instruction (op.relabel r) stack m
      Pure.pure (FrameAction.next (q + 1) __x.snd frame __x.fst)) =
        Except.error exception.fault := by
  rw [arity]
  cases hp : pureArity op with
  | none =>
    rw [hp] at h
    simp only [bind, Except.bind] at h ⊢
    cases hi : instruction op stack m with
    | error _ =>
      rw [hi] at h
      cases h
      rw [plain hp hi]
    | ok _ => rw [hi] at h; cases h
  | some argc =>
    rw [hp] at h
    simp only at h ⊢
    split at h
    · cases exception <;> cases h
    · rename_i short
      simp only [short, ↓reduceIte]
      simp only [bind, Except.bind] at h ⊢
      cases hs : scalars (List.take argc stack) with
      | error _ => rw [hs] at h; cases h; rfl
      | ok values =>
        rw [hs] at h
        simp only at h ⊢
        split at h
        · rename_i target result memory found
          rw [base (by simp [hp]) r pc q values profile target result memory next found]
          simp only at h ⊢
          cases hc : List.mapM (checkedValue m) (List.map Value.scalar result) with
          | error _ => rw [hc] at h; cases h; rfl
          | ok _ => rw [hc] at h; cases h
        · cases exception <;> cases h
#print axioms fallback_raise

open Lean Elab Tactic Meta in
/-- Selects the proved base-step equation for the goal's opcode constructor. -/
elab "base_relabels" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOfArity ``BaseRelabel 1 do
    throwError "Expected a BaseRelabel goal"
  let operation ← whnfR (← argumentAt "base_relabels" target 0)
  let some constructor := operation.getAppFn.constName? |
    throwError "Expected an opcode constructor"
  let .str _ opcode := constructor |
    throwError "base_relabels: expected an opcode constructor, but found {constructor}"
  let theoremName := `CIL.Embedding ++ Name.mkSimple s!"base_relabel_{opcode}"
  let goals ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels theoremName)
  unless goals.isEmpty do throwError "The base-step equation left unsolved goals"
  replaceMainGoal []

/-- A success is matched by the relabeled action and a throw by the same throw; other faults are
    not matched. -/
private def RelabeledOutcome (r : Nat → Nat) (expected actual : ExecutionResult FrameAction) :
    Prop :=
  (∀ action, expected = .ok action → actual = .ok (action.relabel r)) ∧
    ∀ exception : ExceptionIdentity,
      expected = .error exception.fault → actual = .error exception.fault

/-- Every outcome of the expected step is matched by the relabeled step at the renamed pc. -/
private def StepOutcome (op : CIL.Instruction) : Prop :=
  ∀ (expected actual : CIL.Method) (r : Nat → Nat) (pc q : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) (memory : Memory),
    StepContext expected actual r op pc q →
    RelabeledOutcome r (step expected op pc args frame stack memory)
      (step actual (op.relabel r) q args frame stack memory)

/-- The successful half of a matched outcome. -/
private theorem StepOutcome.relabel {op : CIL.Instruction} (matched : StepOutcome op) :
    StepRelabel op :=
  fun _ _ _ _ _ _ _ _ _ action context => (matched _ _ _ _ _ _ _ _ _ context).1 action

/-- The throwing half of a matched outcome. -/
private theorem StepOutcome.raise {op : CIL.Instruction} (matched : StepOutcome op) :
    StepRaise op :=
  fun _ _ _ _ _ _ _ _ _ exception context => (matched _ _ _ _ _ _ _ _ _ context).2 exception

namespace RelabeledOutcome

variable {r : Nat → Nat}

/-- A fault that names no pc is its own relabeling. -/
private theorem error (fault : ExecutionFault) :
    RelabeledOutcome r (.error fault) (.error fault) :=
  ⟨(fun _ found => by cases found), fun _ found => found⟩

/-- A computation both steps share passes its value or its fault to both. -/
private theorem bind {α : Type} (shared : ExecutionResult α)
    {expected actual : α → ExecutionResult FrameAction}
    (rest : ∀ value, RelabeledOutcome r (expected value) (actual value)) :
    RelabeledOutcome r (shared >>= expected) (shared >>= actual) := by
  cases shared with
  | error fault => exact error fault
  | ok value => exact rest value
#print axioms RelabeledOutcome.bind

/-- Resuming at a pc is matched by resuming at its renaming. -/
private theorem next {target renamed : Nat} (same : r target = renamed) (stack : List Value)
    (frame : Frame) (memory : Memory) :
    RelabeledOutcome r (pure (.next target stack frame memory))
      (pure (.next renamed stack frame memory)) := by
  subst same
  exact ⟨(fun _ found => by cases found; rfl), fun _ found => by cases found⟩
#print axioms RelabeledOutcome.next

/-- The outcomes of `step` match when those past the unspecified-bits guard do. -/
private theorem specified {observed : Bool} {expected actual : ExecutionResult FrameAction}
    (rest : RelabeledOutcome r expected actual) :
    RelabeledOutcome r
      (if observed then .error (.unsupported "Instruction observes unspecified vector bits")
        else expected)
      (if observed then .error (.unsupported "Instruction observes unspecified vector bits")
        else actual) := by
  cases observed with
  | false => exact rest
  | true => exact error _
#print axioms RelabeledOutcome.specified

end RelabeledOutcome

/-- The shared tails of both steps match. -/
private theorem RelabeledOutcome.sharedTail {r : Nat → Nat} {pc q : Nat}
    {profile : FeatureProfile} {frame : Frame} {stack : List Value} {memory : Memory}
    (op : CIL.Instruction) (arity : pureArity (op.relabel r) = pureArity op)
    (base : pureArity op ≠ none → BaseRelabel op)
    (plain : pureArity op = none → op.relabel r = op ∧ op.continues = true)
    (next : op.continues = true → r (pc + 1) = q + 1) :
    RelabeledOutcome r (Dispatch.sharedTail profile op pc frame stack memory)
      (Dispatch.sharedTail profile (op.relabel r) q frame stack memory) := by
  constructor
  · intro action found
    exact fallback_relabel op arity base (fun absent _ ran =>
      ⟨by rw [(plain absent).1]; exact ran, next (plain absent).2⟩) next found
  · intro exception found
    exact fallback_raise op arity base (fun absent ran => by
      rw [(plain absent).1]; exact ran) next found
#print axioms RelabeledOutcome.sharedTail

/-- The instructions besides branches whose case in `step` depends on the kind of an operand. -/
private def matchesOperands : CIL.Instruction → Bool
  | .add | .add_ovf | .add_ovf_un | .sub_ovf | .sub_ovf_un | .mul_ovf | .mul_ovf_un
  | .div | .div_un | .rem | .rem_un | .conv_ovf _ | .conv_ovf_un _
  | .ceq | .cgt_un | .clt_un | .sub | .castclass _ | .isinst _
  | .starg _ | .stloc _ | .newarr _ => true
  | _ => false

namespace RelabeledOutcome

variable {r : Nat → Nat} {resume renamed : Bool → List Value → ExecutionResult FrameAction}
  {tail renamedTail : ExecutionResult FrameAction}

private theorem branchTo {frame : Frame} {memory : Memory} {first second first' second' : Nat}
    (taken : r first = first') (skipped : r second = second') (holds : Bool)
    (rest : List Value) :
    RelabeledOutcome r (Dispatch.branchTo frame memory first second holds rest)
      (Dispatch.branchTo frame memory first' second' holds rest) :=
  .next (by cases holds <;> assumption) _ _ _
#print axioms RelabeledOutcome.branchTo

-- Both steps read one operand stack, so each operand test selects the same case in both.

private theorem comparedValues
    {types : Extraction.TypeExpr → Extraction.TypeExpr → ExecutionResult Bool}
    {objects : ManagedReference → ManagedReference → ExecutionResult Bool}
    {arrays : ArrayView → ManagedReference → ExecutionResult Bool}
    (resumes : ∀ holds rest, RelabeledOutcome r (resume holds rest) (renamed holds rest))
    (tails : RelabeledOutcome r tail renamedTail) (stack : List Value) :
    RelabeledOutcome r (Dispatch.comparedValues types objects arrays resume tail stack)
      (Dispatch.comparedValues types objects arrays renamed renamedTail stack) := by
  unfold Dispatch.comparedValues
  split <;> first | exact tails | exact .bind _ fun _ => resumes _ _
#print axioms RelabeledOutcome.comparedValues

private theorem comparedObjects
    {objects : ManagedReference → ManagedReference → ExecutionResult Bool}
    {arrays : ArrayView → ManagedReference → ExecutionResult Bool}
    (resumes : ∀ holds rest, RelabeledOutcome r (resume holds rest) (renamed holds rest))
    (tails : RelabeledOutcome r tail renamedTail) (stack : List Value) :
    RelabeledOutcome r (Dispatch.comparedObjects objects arrays resume tail stack)
      (Dispatch.comparedObjects objects arrays renamed renamedTail stack) := by
  unfold Dispatch.comparedObjects
  split <;> first | exact tails | exact .bind _ fun _ => resumes _ _
#print axioms RelabeledOutcome.comparedObjects

private theorem comparedReferences
    {references : ManagedReference → ManagedReference → ExecutionResult Bool}
    (resumes : ∀ holds rest, RelabeledOutcome r (resume holds rest) (renamed holds rest))
    (tails : RelabeledOutcome r tail renamedTail) (stack : List Value) :
    RelabeledOutcome r (Dispatch.comparedReferences references resume tail stack)
      (Dispatch.comparedReferences references renamed renamedTail stack) := by
  unfold Dispatch.comparedReferences
  split <;> first | exact tails | exact .bind _ fun _ => resumes _ _
#print axioms RelabeledOutcome.comparedReferences

private theorem testedObject {α : Type} {objects : ManagedReference → ExecutionResult α}
    {resume renamed : α → List Value → ExecutionResult FrameAction}
    (resumes : ∀ answer rest, RelabeledOutcome r (resume answer rest) (renamed answer rest))
    (tails : RelabeledOutcome r tail renamedTail) (stack : List Value) :
    RelabeledOutcome r (Dispatch.testedObject objects resume tail stack)
      (Dispatch.testedObject objects renamed renamedTail stack) := by
  unfold Dispatch.testedObject
  split <;> first | exact tails | exact .bind _ fun _ => resumes _ _
#print axioms RelabeledOutcome.testedObject

private theorem testedReference
    {references : ManagedReference → ExecutionResult Bool}
    {arrays : ArrayView → ManagedReference → ExecutionResult Bool}
    (resumes : ∀ holds rest, RelabeledOutcome r (resume holds rest) (renamed holds rest))
    (tails : RelabeledOutcome r tail renamedTail) (stack : List Value) :
    RelabeledOutcome r (Dispatch.testedReference references arrays resume tail stack)
      (Dispatch.testedReference references arrays renamed renamedTail stack) := by
  unfold Dispatch.testedReference
  split <;> first | exact tails | exact .bind _ fun _ => resumes _ _
#print axioms RelabeledOutcome.testedReference

private theorem referencePair {pair renamedPair : ExecutionResult FrameAction}
    (pairs : RelabeledOutcome r pair renamedPair)
    (tails : RelabeledOutcome r tail renamedTail) (stack : List Value) :
    RelabeledOutcome r (Dispatch.referencePair pair tail stack)
      (Dispatch.referencePair renamedPair renamedTail stack) := by
  unfold Dispatch.referencePair
  split <;> first | exact tails | exact pairs
#print axioms RelabeledOutcome.referencePair

private theorem referenceOffset {offset renamedOffset : ExecutionResult FrameAction}
    (offsets : RelabeledOutcome r offset renamedOffset)
    (tails : RelabeledOutcome r tail renamedTail) (stack : List Value) :
    RelabeledOutcome r (Dispatch.referenceOffset offset tail stack)
      (Dispatch.referenceOffset renamedOffset renamedTail stack) := by
  unfold Dispatch.referenceOffset
  split <;> first | exact tails | exact offsets
#print axioms RelabeledOutcome.referenceOffset

private theorem referenceSubtraction {offset renamedOffset : ExecutionResult FrameAction}
    {difference renamedDifference :
      ManagedReference → ManagedReference → List Value → ExecutionResult FrameAction}
    (offsets : RelabeledOutcome r offset renamedOffset)
    (differences : ∀ left right rest,
      RelabeledOutcome r (difference left right rest) (renamedDifference left right rest))
    (tails : RelabeledOutcome r tail renamedTail) (stack : List Value) :
    RelabeledOutcome r (Dispatch.referenceSubtraction offset difference tail stack)
      (Dispatch.referenceSubtraction renamedOffset renamedDifference renamedTail stack) := by
  unfold Dispatch.referenceSubtraction
  split <;> first | exact tails | exact offsets | exact differences _ _ _
#print axioms RelabeledOutcome.referenceSubtraction

private theorem tableOffset
    {advance renamedAdvance :
      CIL.Value → CIL.MethodTable → List Value → ExecutionResult FrameAction}
    (advances : ∀ offset table rest,
      RelabeledOutcome r (advance offset table rest) (renamedAdvance offset table rest))
    (tails : RelabeledOutcome r tail renamedTail) (stack : List Value) :
    RelabeledOutcome r (Dispatch.tableOffset advance tail stack)
      (Dispatch.tableOffset renamedAdvance renamedTail stack) := by
  unfold Dispatch.tableOffset
  split <;> first | exact tails | exact advances _ _ _
#print axioms RelabeledOutcome.tableOffset

private theorem arithmeticPair
    {operate : CIL.Value → CIL.Value → Except CIL.ArithmeticFault CIL.Value}
    {push renamedPush :
      Except CIL.ArithmeticFault CIL.Value → List Value → ExecutionResult FrameAction}
    (pushes : ∀ result rest, RelabeledOutcome r (push result rest) (renamedPush result rest))
    (tails : RelabeledOutcome r tail renamedTail) (stack : List Value) :
    RelabeledOutcome r (Dispatch.arithmeticPair operate push tail stack)
      (Dispatch.arithmeticPair operate renamedPush renamedTail stack) := by
  unfold Dispatch.arithmeticPair
  split <;> first | exact tails | exact pushes _ _
#print axioms RelabeledOutcome.arithmeticPair

private theorem convertedNumber
    {convert : CIL.Value → Except CIL.ArithmeticFault CIL.Value}
    {push renamedPush :
      Except CIL.ArithmeticFault CIL.Value → List Value → ExecutionResult FrameAction}
    (pushes : ∀ result rest, RelabeledOutcome r (push result rest) (renamedPush result rest))
    (tails : RelabeledOutcome r tail renamedTail) (stack : List Value) :
    RelabeledOutcome r (Dispatch.convertedNumber convert push tail stack)
      (Dispatch.convertedNumber convert renamedPush renamedTail stack) := by
  unfold Dispatch.convertedNumber
  split <;> first | exact tails | exact pushes _ _
#print axioms RelabeledOutcome.convertedNumber

private theorem topOperand
    {use renamedUse : Value → List Value → ExecutionResult FrameAction}
    (uses : ∀ value rest, RelabeledOutcome r (use value rest) (renamedUse value rest))
    (tails : RelabeledOutcome r tail renamedTail) (stack : List Value) :
    RelabeledOutcome r (Dispatch.topOperand use tail stack)
      (Dispatch.topOperand renamedUse renamedTail stack) := by
  unfold Dispatch.topOperand
  split <;> first | exact tails | exact uses _ _
#print axioms RelabeledOutcome.topOperand

private theorem topNumber
    {use renamedUse : CIL.Value → List Value → ExecutionResult FrameAction}
    (uses : ∀ value rest, RelabeledOutcome r (use value rest) (renamedUse value rest))
    (tails : RelabeledOutcome r tail renamedTail) (stack : List Value) :
    RelabeledOutcome r (Dispatch.topNumber use tail stack)
      (Dispatch.topNumber renamedUse renamedTail stack) := by
  unfold Dispatch.topNumber
  split <;> first | exact tails | exact uses _ _
#print axioms RelabeledOutcome.topNumber

end RelabeledOutcome

/-- An instruction that chooses its case by the kind of its operands has matched outcomes. -/
private theorem step_operands_outcome (op : CIL.Instruction)
    (matched : matchesOperands op = true) : StepOutcome op := by
  intro expected actual r pc q args frame stack memory context
  have fixed : op.relabel r = op := by
    cases op <;> first | (cases matched; done) | rfl
  have next : r (pc + 1) = q + 1 := context.next (by
    cases op <;> first | (cases matched; done) | rfl)
  have tails : RelabeledOutcome r
      (Dispatch.sharedTail expected.profile op pc frame stack memory)
      (Dispatch.sharedTail expected.profile op q frame stack memory) := by
    cases op <;> first
      | (cases matched; done)
      | exact .sharedTail _ rfl (fun _ => by base_relabels) (fun absent => by cases absent)
          context.next
      | exact .sharedTail _ rfl (fun absent => absurd rfl absent) (fun _ => ⟨rfl, rfl⟩)
          context.next
  have tests (holds : Bool) (rest : List Value) : RelabeledOutcome r
      (Dispatch.pushTest frame memory (pc + 1) holds rest)
      (Dispatch.pushTest frame memory (q + 1) holds rest) := .next next _ _ _
  have compares (relation : CIL.ReferenceRelation) : RelabeledOutcome r
      (referenceCompareCall relation pc frame stack memory)
      (referenceCompareCall relation q frame stack memory) := by
    unfold referenceCompareCall
    split <;> first
      | exact .error _
      | (cases relation <;> exact .bind _ fun _ => .next next _ _ _)
  have pushes (result : Except CIL.ArithmeticFault CIL.Value) (rest : List Value) :
      RelabeledOutcome r (Dispatch.pushArithmetic pc frame memory result rest)
        (Dispatch.pushArithmetic q frame memory result rest) :=
    .bind _ fun _ => .bind _ fun _ => .next next _ _ _
  rw [fixed]
  cases pair : Dispatch.faultingPair? op with
  | some operate =>
    rw [Dispatch.step_faultingPair _ _ _ _ _ _ pair, Dispatch.step_faultingPair _ _ _ _ _ _ pair,
      context.profile]
    exact .specified (.arithmeticPair pushes tails _)
  | none =>
  cases conversion : Dispatch.faultingConversion? op with
  | some convert =>
    rw [Dispatch.step_faultingConversion _ _ _ _ _ _ conversion,
      Dispatch.step_faultingConversion _ _ _ _ _ _ conversion, context.profile]
    exact .specified (.convertedNumber pushes tails _)
  | none =>
  cases op <;> first | (cases matched; done) | (cases pair; done) | (cases conversion; done) | skip
  case add =>
    rw [Dispatch.step_add, Dispatch.step_add, context.profile]
    exact .specified (.tableOffset
      (fun offset _ _ => by
        cases offset <;> exact .bind _ fun _ => .bind _ fun _ => .next next _ _ _)
      (.referenceOffset (.bind _ fun _ => .next next _ _ _) tails _) _)
  case sub =>
    rw [Dispatch.step_sub, Dispatch.step_sub, context.profile]
    refine .specified (.referenceSubtraction ?_
      (fun _ _ _ => .bind _ fun _ => .next next _ _ _) tails _)
    unfold referenceSubtractCall
    split <;> first | exact .error _ | exact .bind _ fun _ => .next next _ _ _
  case ceq =>
    rw [Dispatch.step_ceq, Dispatch.step_ceq, context.profile]
    exact .specified (.comparedValues tests (.referencePair (compares .same) tails _) _)
  case cgt_un =>
    rw [Dispatch.step_cgt_un, Dispatch.step_cgt_un, context.profile]
    exact .specified (.comparedObjects tests (.referencePair (compares .greater) tails _) _)
  case clt_un =>
    rw [Dispatch.step_clt_un, Dispatch.step_clt_un, context.profile]
    exact .specified (.referencePair (compares .less) tails _)
  case castclass =>
    rw [Dispatch.step_castclass, Dispatch.step_castclass, context.profile]
    exact .specified (.testedObject (fun _ _ => .next next _ _ _) tails _)
  case isinst =>
    rw [Dispatch.step_isinst, Dispatch.step_isinst, context.profile]
    exact .specified (.testedObject (fun _ _ => .next next _ _ _) tails _)
  case starg =>
    rw [Dispatch.step_starg, Dispatch.step_starg, context.profile]
    refine .specified (.topOperand (fun _ _ => ?_) tails _)
    simp only [storeArgument, context.arguments]
    exact .bind _ fun _ => .next next _ _ _
  case stloc index =>
    rw [Dispatch.step_stloc, Dispatch.step_stloc, context.profile]
    refine .specified (.topOperand (fun _ _ => ?_) tails _)
    cases frame.locals[index]? with
    | none => exact .error _
    | some slot => exact .bind _ fun _ => .next next _ _ _
  case newarr =>
    rw [Dispatch.step_newarr, Dispatch.step_newarr, context.profile]
    refine .specified (.topNumber (fun _ _ => ?_) tails _)
    simp only [CIL.Method.elementShape, context.environment]
    exact .bind _ fun _ => .next next _ _ _

#print axioms step_operands_outcome

/-- Proves the outcomes of a branch matched from the tests its view names. -/
local macro "branch_outcome" view:ident : tactic => `(tactic| (
  intro expected actual r pc q args frame stack memory context
  dsimp only [CIL.Instruction.relabel]
  rw [$view:ident, $view:ident, context.profile]
  refine .specified ?_
  have tails := RelabeledOutcome.sharedTail (r := r) (pc := pc) (q := q)
    (profile := expected.profile) (frame := frame) (stack := stack) (memory := memory)
    _ rfl (fun _ => by base_relabels) (fun absent => by cases absent) context.next
  have next := context.next rfl
  repeat first
    | exact tails
    | refine .comparedValues (.branchTo ?_ ?_) ?_ _
    | refine .comparedReferences (.branchTo ?_ ?_) ?_ _
    | refine .testedObject (.branchTo ?_ ?_) ?_ _
    | refine .testedReference (.branchTo ?_ ?_) ?_ _
    | rfl
    | exact next))

private theorem step_beq_outcome (target : Nat) : StepOutcome (.beq target) := by
  branch_outcome Dispatch.step_beq

private theorem step_bne_un_outcome (target : Nat) : StepOutcome (.bne_un target) := by
  branch_outcome Dispatch.step_bne_un
#print axioms step_bne_un_outcome

private theorem step_blt_un_outcome (target : Nat) : StepOutcome (.blt_un target) := by
  branch_outcome Dispatch.step_blt_un
#print axioms step_blt_un_outcome

private theorem step_bge_un_outcome (target : Nat) : StepOutcome (.bge_un target) := by
  branch_outcome Dispatch.step_bge_un
#print axioms step_bge_un_outcome

private theorem step_bgt_un_outcome (target : Nat) : StepOutcome (.bgt_un target) := by
  branch_outcome Dispatch.step_bgt_un
#print axioms step_bgt_un_outcome

private theorem step_ble_un_outcome (target : Nat) : StepOutcome (.ble_un target) := by
  branch_outcome Dispatch.step_ble_un
#print axioms step_ble_un_outcome

private theorem step_brfalse_outcome (target : Nat) : StepOutcome (.brfalse target) := by
  branch_outcome Dispatch.step_brfalse

private theorem step_brtrue_outcome (target : Nat) : StepOutcome (.brtrue target) := by
  branch_outcome Dispatch.step_brtrue

#print axioms step_beq_outcome
#print axioms step_brfalse_outcome

/-- An instruction of the shared tail has matched outcomes. -/
private theorem step_tail_outcome (op : CIL.Instruction) (tail : Dispatch.runsInTail op = true) :
    StepOutcome op := by
  intro expected actual r pc q args frame stack memory context
  have renamed : Dispatch.runsInTail (op.relabel r) = true := by
    cases op <;> first | (cases tail; done) | rfl
  have observed : observerCount (op.relabel r) = observerCount op := by
    cases op <;> first | (cases tail; done) | rfl
  rw [Dispatch.step_tail _ _ _ _ _ _ tail, Dispatch.step_tail _ _ _ _ _ _ renamed,
    context.profile]
  unfold Dispatch.specified
  rw [observed]
  refine .specified ?_
  cases op <;> first
    | (cases tail; done)
    | exact .sharedTail _ rfl (fun _ => by base_relabels) (fun absent => by cases absent)
        context.next
    | exact .sharedTail _ rfl (fun absent => absurd rfl absent) (fun _ => ⟨rfl, rfl⟩) context.next

#print axioms step_tail_outcome

/-- Division, remainder and overflow-checked arithmetic step in lockstep with their relabeling. -/
theorem step_relabel_faulting (op : Instruction)
    (faulting : op.divideKind?.isSome || op.checkedKind?.isSome) : StepRelabel op :=
  (step_operands_outcome op (by
    cases op <;> first | rfl | (cases faulting; done))).relabel
#print axioms step_relabel_faulting

/-- A successful checked conversion of a signed operand is matched by the relabeled step. -/
theorem step_relabel_conv_ovf (target : ConvTarget) : StepRelabel (.conv_ovf target) :=
  (step_operands_outcome _ rfl).relabel
#print axioms step_relabel_conv_ovf

/-- A successful checked conversion of an unsigned operand is matched by the relabeled step. -/
theorem step_relabel_conv_ovf_un (target : ConvTarget) : StepRelabel (.conv_ovf_un target) :=
  (step_operands_outcome _ rfl).relabel
#print axioms step_relabel_conv_ovf_un

/-- An argument store writes the home `Method.argumentAccess` gives, which both methods share. -/
theorem step_relabel_starg (index : Nat) : StepRelabel (.starg index) :=
  (step_operands_outcome _ rfl).relabel
#print axioms step_relabel_starg

theorem step_relabel_stloc (index : Nat) : StepRelabel (.stloc index) :=
  (step_operands_outcome _ rfl).relabel
#print axioms step_relabel_stloc

/-- Relabel scalar or reference observations while preserving their result. -/
theorem step_relabel_ceq : StepRelabel .ceq := (step_operands_outcome _ rfl).relabel
#print axioms step_relabel_ceq

/-- Relabel scalar or reference observations while preserving their result. -/
theorem step_relabel_brfalse (target : Nat) : StepRelabel (.brfalse target) :=
  (step_brfalse_outcome target).relabel
#print axioms step_relabel_brfalse

/-- Relabel scalar or reference observations while preserving their result. -/
theorem step_relabel_brtrue (target : Nat) : StepRelabel (.brtrue target) :=
  (step_brtrue_outcome target).relabel
#print axioms step_relabel_brtrue

/-- A cast continues at the next pc with the tested reference. -/
theorem step_relabel_castclass (type : CIL.Extraction.TypeExpr) :
    StepRelabel (.castclass type) := (step_operands_outcome _ rfl).relabel
#print axioms step_relabel_castclass

/-- A type test continues at the next pc with the tested reference or null. -/
theorem step_relabel_isinst (type : CIL.Extraction.TypeExpr) :
    StepRelabel (.isinst type) := (step_operands_outcome _ rfl).relabel
#print axioms step_relabel_isinst

/-- Relabel scalar or reference observations while preserving their result. -/
theorem step_relabel_beq (target : Nat) : StepRelabel (.beq target) :=
  (step_beq_outcome target).relabel
#print axioms step_relabel_beq

/-- Relabel scalar or reference observations while preserving their result. -/
theorem step_relabel_bne_un (target : Nat) : StepRelabel (.bne_un target) :=
  (step_bne_un_outcome target).relabel
#print axioms step_relabel_bne_un

/-- Relabel scalar, reference or native table operands while preserving their result. -/
theorem step_relabel_add : StepRelabel .add := (step_operands_outcome _ rfl).relabel
#print axioms step_relabel_add

/-- Relabel scalar or reference observations while preserving their result. -/
theorem step_relabel_sub : StepRelabel .sub := (step_operands_outcome _ rfl).relabel
#print axioms step_relabel_sub

/-- Relabel scalar or reference observations while preserving their result. -/
theorem step_relabel_clt_un : StepRelabel .clt_un := (step_operands_outcome _ rfl).relabel
#print axioms step_relabel_clt_un

/-- Relabel scalar or reference observations while preserving their result. -/
theorem step_relabel_cgt_un : StepRelabel .cgt_un := (step_operands_outcome _ rfl).relabel
#print axioms step_relabel_cgt_un

/-- Relabel scalar or reference observations while preserving their result. -/
theorem step_relabel_blt_un (target : Nat) : StepRelabel (.blt_un target) :=
  (step_blt_un_outcome target).relabel
#print axioms step_relabel_blt_un

/-- Relabel scalar or reference observations while preserving their result. -/
theorem step_relabel_bge_un (target : Nat) : StepRelabel (.bge_un target) :=
  (step_bge_un_outcome target).relabel
#print axioms step_relabel_bge_un

/-- Relabel scalar or reference observations while preserving their result. -/
theorem step_relabel_bgt_un (target : Nat) : StepRelabel (.bgt_un target) :=
  (step_bgt_un_outcome target).relabel
#print axioms step_relabel_bgt_un

/-- Relabel scalar or reference observations while preserving their result. -/
theorem step_relabel_ble_un (target : Nat) : StepRelabel (.ble_un target) :=
  (step_ble_un_outcome target).relabel
#print axioms step_relabel_ble_un

-- Instructions with a dedicated case in `step`.

/-- An argument load reads as `Method.argumentAccess` says, which both methods share. -/
theorem step_relabel_ldarg (index : Nat) : StepRelabel (.ldarg index) := by
  plain_cases
  rw [show loadArgument actual index args frame m = loadArgument expected index args frame m by
    simp only [loadArgument, context.arguments]]
  lockstep

#print axioms step_relabel_ldarg

/-- An argument address is the home `Method.argumentAccess` gives, which both methods share. -/
theorem step_relabel_ldarga (index : Nat) : StepRelabel (.ldarga index) := by
  plain_cases
  rw [show addressArgument actual index frame m = addressArgument expected index frame m by
    simp only [addressArgument, context.arguments]]
  lockstep
#print axioms step_relabel_ldarga

theorem step_relabel_ldloc (index : Nat) : StepRelabel (.ldloc index) := by
  plain_cases
  lookup_lockstep

theorem step_relabel_ldloca (index : Nat) : StepRelabel (.ldloca index) := by
  plain_cases
  lookup_lockstep

/-- A call relocates no pc; a tail call has no continuation and an ordinary one returns to the
    pc after it. -/
theorem step_relabel_call (method : CIL.Extraction.MethodRef) (prefixes : CallPrefixes) :
    StepRelabel (.call method prefixes) := by
  plain_cases
  rw [context.link]
  split at h
  · rename_i unlinked
    try simp only [unlinked]
    by_cases tail : prefixes.tail = true
    · simp only [tail, ↓reduceIte, unlinkedCall] at h; cases h
    · simp only [tail, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [context.environment]
      obtain ⟨values, final, changed, rfl, _⟩ := modelStep_frame h
      simp only [FrameAction.relabel]
      rw [context.next (by simp [CIL.Instruction.continues, tail])]
      exact modelStep_move context.profile h
  · rename_i link linked
    try simp only [linked]
    dsimp only [observedCall] at h ⊢
    obtain ⟨observed, h⟩ := observer_ok h
    simp only [observed, Bool.false_eq_true, ↓reduceIte]
    cases link <;> try cases h
    case indirect catalog =>
      have untailed := (callbackCall_action h).1
      exact callbackCall_move r (context.next (by simp [CIL.Instruction.continues, untailed])) h
    by_cases tail : prefixes.tail = true
    · by_cases short : (stack.length != method.argumentCount) = true
      · simp only [tail, short, ↓reduceIte] at h; cases h
      · simp only [tail, short, ↓reduceIte, Bool.false_eq_true] at h ⊢
        lockstep
    · by_cases short : stack.length < method.argumentCount
      · simp only [tail, short, ↓reduceIte, Bool.false_eq_true] at h; cases h
      · simp only [tail, short, ↓reduceIte, Bool.false_eq_true] at h ⊢
        lockstep

#print axioms step_relabel_call

/-- Receiver calls preserve direct, virtual and modeled execution at the relocated pc. -/
theorem step_relabel_callvirt (method : CIL.Extraction.MethodRef) :
    StepRelabel (.callvirt method) := by
  plain_cases
  rw [context.link]
  rcases linked : expected.linkAt pc with _ | link
  · simp only [linked] at h
    rw [context.environment]
    obtain ⟨values, final, changed, rfl, _⟩ := modelStep_frame h
    simp only [FrameAction.relabel]
    rw [context.next (by simp [CIL.Instruction.continues])]
    exact modelStep_move context.profile h
  simp only [linked] at h ⊢
  cases link <;> try cases h
  all_goals
    by_cases short : stack.length < method.argumentCount
    · simp [short] at h
    · simp only [short, ↓reduceIte] at h ⊢
      obtain ⟨arguments, found, h⟩ := except_bind_ok h
      simp only [found, ok_bind_eq]
      split at h
      all_goals first
        | (obtain ⟨callee, selected, h⟩ := except_bind_ok h
           simp only [selected, ok_bind_eq]
           cases h
           rfl)
        | (cases h <;> rfl)

#print axioms step_relabel_callvirt

/-- Both constructions enter the same linked body or continue after the same runtime model. -/
theorem step_relabel_newobj (constructor : Extraction.MethodRef) :
    StepRelabel (.newobj constructor) := by

  plain_cases
  unfold newobjStep constructAggregate constructHolder constructObject at h ⊢
  rw [context.link]
  rcases linked : expected.linkAt pc with _ | link
  · simp only [linked] at h
    rw [context.environment]
    obtain ⟨values, final, changed, rfl, _⟩ := modelStep_frame h
    simp only [FrameAction.relabel]
    rw [context.next (by simp [CIL.Instruction.continues])]
    exact modelStep_move context.profile h
  simp only [linked] at h ⊢
  cases link
  case aggregate callee size =>
    by_cases short : (size = 0 || stack.length < constructor.parameters.length) = true
    · simp only [short, ↓reduceIte] at h; cases h
    · simp only [short, ↓reduceIte, Bool.false_eq_true] at h ⊢
      lockstep
  case holder callee size field =>
    by_cases short :
        (size.val < field.offset + spanFieldSize || stack.length < constructor.parameters.length) =
          true
    · simp only [short, ↓reduceIte] at h; cases h
    · simp only [short, ↓reduceIte, Bool.false_eq_true] at h ⊢
      lockstep
  case object callee bases size =>
    by_cases short : stack.length < constructor.parameters.length
    · simp [short] at h
    · simp only [short, ↓reduceIte] at h ⊢
      lockstep
  all_goals first | cases h | (simp [unlinkedCall] at h)

#print axioms step_relabel_newobj

theorem step_relabel_ldsfld (field : Extraction.FieldRef) : StepRelabel (.ldsfld field) := by
  plain_cases
  rw [staticLoad_congr context.statics]
  lockstep

#print axioms step_relabel_ldsfld

theorem step_relabel_ldsflda (field : Extraction.FieldRef) : StepRelabel (.ldsflda field) := by
  plain_cases
  rw [staticAddress_congr context.statics]
  lockstep

#print axioms step_relabel_ldsflda

/-- A typed element access reads its element's shape from the layouts, which relabeling keeps. -/
theorem step_relabel_ldelem_any (element : Extraction.TypeExpr) :
    StepRelabel (.ldelem_any element) := by
  plain_cases
  simp only [CIL.Method.elementShape, context.environment] at h ⊢
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
  repeat (obtain ⟨_, found, h⟩ := except_bind_ok h; simp only [found])
  cases h
  simp only [FrameAction.relabel]
  rw [context.next rfl]

#print axioms step_relabel_ldelem_any

/-- A typed element store reads its element's shape from the layouts, which relabeling keeps. -/
theorem step_relabel_stelem_any (element : Extraction.TypeExpr) :
    StepRelabel (.stelem_any element) := by
  plain_cases
  simp only [CIL.Method.elementShape, context.environment] at h ⊢
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
  repeat (obtain ⟨_, found, h⟩ := except_bind_ok h; simp only [found])
  cases h
  simp only [FrameAction.relabel]
  rw [context.next rfl]

#print axioms step_relabel_stelem_any

/-- An element address reads its element's shape from the layouts, which relabeling keeps. -/
theorem step_relabel_ldelema (element : Extraction.TypeExpr) (readOnly : Bool) :
    StepRelabel (.ldelema element readOnly) := by
  plain_cases
  simp only [CIL.Method.elementShape, context.environment] at h ⊢
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
  repeat (obtain ⟨_, found, h⟩ := except_bind_ok h; simp only [found])
  cases h
  simp only [FrameAction.relabel]
  rw [context.next rfl]

#print axioms step_relabel_ldelema

theorem step_relabel_ldtoken (operand : TokenOperand) : StepRelabel (.ldtoken operand) := by
  cases operand <;> plain_cases
  case type =>
    cases h
    simp only [FrameAction.relabel, context.next rfl]
  case field => rw [staticAddress_congr context.statics]; lockstep

#print axioms step_relabel_ldtoken

theorem step_relabel_stsfld (field : Extraction.FieldRef) : StepRelabel (.stsfld field) := by
  plain_cases
  cases h

#print axioms step_relabel_stsfld

theorem step_relabel_ret : StepRelabel .ret := by
  intro expected actual r pc q args frame stack m action context h
  unfold step at h ⊢
  dsimp only [CIL.Instruction.relabel] at h ⊢
  step_observers
  rw [context.returnsValue, show actual.returnNarrow = expected.returnNarrow from by
    simp only [CIL.Method.returnNarrow, context.returnsValue, context.declared,
      context.environment]]
  have returned : ∃ values memory, action = .returned values memory := by
    unfold returnFrom at h
    repeat' first
      | split at h
      | (obtain ⟨_, _, h⟩ := except_bind_ok h)
      | (cases h <;> exact ⟨_, _, rfl⟩)
  obtain ⟨values, memory, rfl⟩ := returned
  exact h

#print axioms step_relabel_ret

theorem step_relabel_unadmitted (opcode : Nat) : StepRelabel (.unadmitted opcode) := by
  explicit_intro
  cases h

theorem step_relabel_throw (exception : Option ExceptionType) :
    StepRelabel (.throw exception) := by
  explicit_intro
  cases h

/-- An instance field load resolves its field in the layout environment both methods share. -/
theorem step_relabel_ldfld (field : CIL.Extraction.FieldRef) : StepRelabel (.ldfld field) := by
  plain_cases
  rw [show fieldLoad actual field stack m = fieldLoad expected field stack m by
    simp only [fieldLoad, CIL.Method.fieldShape, context.environment]]
  lockstep

#print axioms step_relabel_ldfld

/-- An instance field store resolves its field in the layout environment both methods share. -/
theorem step_relabel_stfld (field : CIL.Extraction.FieldRef) : StepRelabel (.stfld field) := by
  plain_cases
  rw [show fieldStore actual field stack m = fieldStore expected field stack m by
    simp only [fieldStore, CIL.Method.fieldShape, context.environment]]
  lockstep

#print axioms step_relabel_stfld

/-- An instance field address resolves its field in the layout environment both methods
    share. -/
theorem step_relabel_ldflda (field : CIL.Extraction.FieldRef) : StepRelabel (.ldflda field) := by
  plain_cases
  rw [show fieldReference actual field stack m = fieldReference expected field stack m by
    simp only [fieldReference, CIL.Method.fieldShape, context.environment]]
  lockstep

#print axioms step_relabel_ldflda

/-- A `leave` in a body without exception clauses jumps to its relabeled target. -/
theorem step_relabel_leave (target : Nat) : StepRelabel (.leave target) := by
  explicit_intro
  obtain ⟨expectedFree, actualFree⟩ := context.handlers rfl
  rw [leaveStep_of_handlers_nil expectedFree] at h
  rw [leaveStep_of_handlers_nil actualFree]
  cases h
  rfl

#print axioms step_relabel_leave

/-- An `endfinally` never succeeds in a body without exception clauses. -/
theorem step_relabel_endfinally : StepRelabel .endfinally := by
  explicit_intro
  rw [endFinallyStep_of_handlers_nil (context.handlers rfl).1] at h
  cases h

#print axioms step_relabel_endfinally

/-- An indirect call enters its target or replaces its frame, so its action names no pc. -/
private theorem calliStep_relabel {signature : CIL.ManagedSignature} {tail : Bool}
    {link : Option CIL.Link} {frame : Frame} {stack : List Value} {memory : Memory}
    {action : FrameAction} (r : Nat → Nat)
    (executed : calliStep signature tail link frame stack memory = .ok action) :
    action.relabel r = action := by
  unfold calliStep at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | (cases executed; done)
    | (cases executed; rfl)
    | split at executed
#print axioms calliStep_relabel

/-- Every instruction steps in lockstep with its relabeled form. Pure operations
    share the base-step contract; ordinary memory operations share an unchanged
    instruction result. Dedicated dispatcher cases retain their own proofs. -/
theorem step_relabel (op : CIL.Instruction) : StepRelabel op := by
  cases op
  case calli =>
    plain_cases
    rw [context.link, calliStep_relabel r h]
    exact h
  case localloc =>
    plain_cases
    rw [context.declared]
    unfold localAllocation at h ⊢
    split at h
    · split at h <;> first | lockstep | cases h
    · cases h
  case newarr => exact (step_operands_outcome _ rfl).relabel
  case div | div_un | rem | rem_un | add_ovf | add_ovf_un | sub_ovf | sub_ovf_un | mul_ovf
    | mul_ovf_un => exact step_relabel_faulting _ rfl
  case conv_ovf target => exact step_relabel_conv_ovf target
  case conv_ovf_un target => exact step_relabel_conv_ovf_un target
  case ldarg index => exact step_relabel_ldarg index
  case starg index => exact step_relabel_starg index
  case ldarga index => exact step_relabel_ldarga index
  case ldloc index => exact step_relabel_ldloc index
  case ldloca index => exact step_relabel_ldloca index
  case stloc index => exact step_relabel_stloc index
  case call method prefixes => exact step_relabel_call method prefixes
  case callvirt method => exact step_relabel_callvirt method
  case newobj constructor => exact step_relabel_newobj constructor
  case cpblk | initblk | ldftn | ldstr | newString => plain_cases; lockstep
  case ldsfld field => exact step_relabel_ldsfld field
  case ldsflda field => exact step_relabel_ldsflda field
  case ldobj | stobj | cpobj | sizeof =>
    plain_cases
    simp only [Method.valueShape, context.environment] at h ⊢
    first | lockstep | lookup_lockstep
  case initobj type =>
    plain_cases
    simp only [Method.valueShape, context.environment] at h ⊢
    generalize expected.environment.valueShape type = shape at h ⊢
    cases shape <;> simp only [ValueShape.size?] at h ⊢
    case span =>
      unfold initializeSpanHome at h ⊢
      split at h
      · lookup_lockstep
      · cases h
    all_goals first | lockstep | cases h
  case ldelem_any element => exact step_relabel_ldelem_any element
  case stelem_any element => exact step_relabel_stelem_any element
  case ldelema element readOnly => exact step_relabel_ldelema element readOnly
  case ldtoken operand => exact step_relabel_ldtoken operand
  case stsfld field => exact step_relabel_stsfld field
  case ret => exact step_relabel_ret
  case throw exception => exact step_relabel_throw exception
  case leave target => exact step_relabel_leave target
  case endfinally => exact step_relabel_endfinally
  case unadmitted opcode => exact step_relabel_unadmitted opcode
  case add => exact step_relabel_add
  case sub => exact step_relabel_sub
  case clt_un => exact step_relabel_clt_un
  case cgt_un => exact step_relabel_cgt_un
  case blt_un target => exact step_relabel_blt_un target
  case bge_un target => exact step_relabel_bge_un target
  case bgt_un target => exact step_relabel_bgt_un target
  case ble_un target => exact step_relabel_ble_un target
  case ceq => exact step_relabel_ceq
  case brfalse target => exact step_relabel_brfalse target
  case brtrue target => exact step_relabel_brtrue target
  case castclass type => exact step_relabel_castclass type
  case isinst type => exact step_relabel_isinst type
  case ldfld field => exact step_relabel_ldfld field
  case ldflda field => exact step_relabel_ldflda field
  case stfld field => exact step_relabel_stfld field
  case beq target => exact step_relabel_beq target
  case bne_un target => exact step_relabel_bne_un target
  all_goals exact (step_tail_outcome _ rfl).relabel

#print axioms step_relabel

set_option hygiene false in
/-- Success and faults outside both exception families cannot witness the requested throw. -/
macro "exclude_raise" : tactic => `(tactic| (
  first | (cases h; done) | (cases action <;> cases h; done)))

set_option hygiene false in
/-- Replays the shared monadic prefix of both steps up to the bind that throws. -/
macro "raise_lockstep" : tactic => `(tactic| (
  repeat (rcases except_bind_error h with found | ⟨_, found, h⟩ <;> simp only [found,
    error_bind_eq, ok_bind_eq])
  first | exact h | exclude_raise))

set_option hygiene false in
/-- Splits an optional lookup shared by both steps before a throw. -/
macro "lookup_raise" : tactic => `(tactic| (
  split at h
  · rename_i found
    (try simp only [found])
    raise_lockstep
  · exclude_raise))

/-- Division, remainder and overflow-checked arithmetic raise in lockstep with their
    relabeling. -/
theorem step_raise_faulting (op : Instruction)
    (faulting : op.divideKind?.isSome || op.checkedKind?.isSome) : StepRaise op :=
  (step_operands_outcome op (by
    cases op <;> first | rfl | (cases faulting; done))).raise
#print axioms step_raise_faulting

/-- A throwing checked conversion of a signed operand throws the same from the relabeled step. -/
theorem step_raise_conv_ovf (target : ConvTarget) : StepRaise (.conv_ovf target) :=
  (step_operands_outcome _ rfl).raise
#print axioms step_raise_conv_ovf

/-- A throwing checked conversion of an unsigned operand throws the same from the relabeled
    step. -/
theorem step_raise_conv_ovf_un (target : ConvTarget) : StepRaise (.conv_ovf_un target) :=
  (step_operands_outcome _ rfl).raise
#print axioms step_raise_conv_ovf_un

/-- Reference observations preserve exceptional outcomes under relabeling. -/
theorem step_raise_ceq : StepRaise .ceq := (step_operands_outcome _ rfl).raise
#print axioms step_raise_ceq

/-- Reference observations preserve exceptional outcomes under relabeling. -/
theorem step_raise_brfalse (target : Nat) : StepRaise (.brfalse target) :=
  (step_brfalse_outcome target).raise
#print axioms step_raise_brfalse

/-- Reference observations preserve exceptional outcomes under relabeling. -/
theorem step_raise_brtrue (target : Nat) : StepRaise (.brtrue target) :=
  (step_brtrue_outcome target).raise
#print axioms step_raise_brtrue

/-- A failed cast raises `InvalidCastException` at the same relabelled location. -/
theorem step_raise_castclass (type : CIL.Extraction.TypeExpr) : StepRaise (.castclass type) :=
  (step_operands_outcome _ rfl).raise
#print axioms step_raise_castclass

/-- A throwing `isinst` step throws the same at the relabelled location. -/
theorem step_raise_isinst (type : CIL.Extraction.TypeExpr) : StepRaise (.isinst type) :=
  (step_operands_outcome _ rfl).raise
#print axioms step_raise_isinst

/-- Reference observations preserve exceptional outcomes under relabeling. -/
theorem step_raise_beq (target : Nat) : StepRaise (.beq target) := (step_beq_outcome target).raise
#print axioms step_raise_beq

/-- Reference observations preserve exceptional outcomes under relabeling. -/
theorem step_raise_bne_un (target : Nat) : StepRaise (.bne_un target) :=
  (step_bne_un_outcome target).raise
#print axioms step_raise_bne_un

/-- Reference and native table additions preserve exceptional outcomes under relabeling. -/
theorem step_raise_add : StepRaise .add := (step_operands_outcome _ rfl).raise
#print axioms step_raise_add

/-- Reference observations preserve exceptional outcomes under relabeling. -/
theorem step_raise_sub : StepRaise .sub := (step_operands_outcome _ rfl).raise
#print axioms step_raise_sub

/-- Reference observations preserve exceptional outcomes under relabeling. -/
theorem step_raise_clt_un : StepRaise .clt_un := (step_operands_outcome _ rfl).raise
#print axioms step_raise_clt_un

/-- Reference observations preserve exceptional outcomes under relabeling. -/
theorem step_raise_cgt_un : StepRaise .cgt_un := (step_operands_outcome _ rfl).raise
#print axioms step_raise_cgt_un

/-- Reference observations preserve exceptional outcomes under relabeling. -/
theorem step_raise_blt_un (target : Nat) : StepRaise (.blt_un target) :=
  (step_blt_un_outcome target).raise
#print axioms step_raise_blt_un

/-- Reference observations preserve exceptional outcomes under relabeling. -/
theorem step_raise_bge_un (target : Nat) : StepRaise (.bge_un target) :=
  (step_bge_un_outcome target).raise
#print axioms step_raise_bge_un

/-- Reference observations preserve exceptional outcomes under relabeling. -/
theorem step_raise_bgt_un (target : Nat) : StepRaise (.bgt_un target) :=
  (step_bgt_un_outcome target).raise
#print axioms step_raise_bgt_un

/-- Reference observations preserve exceptional outcomes under relabeling. -/
theorem step_raise_ble_un (target : Nat) : StepRaise (.ble_un target) :=
  (step_ble_un_outcome target).raise
#print axioms step_raise_ble_un

-- Instructions with a dedicated case in `step`.

/-- A call raises nothing of its own; its faults keep their location under pc relocation. -/
theorem step_raise_call (method : CIL.Extraction.MethodRef) (prefixes : CallPrefixes) :
    StepRaise (.call method prefixes) := by
  plain_cases
  rw [context.link]
  split at h
  · rename_i unlinked
    try simp only [unlinked]
    by_cases tail : prefixes.tail = true
    · simp [tail, unlinkedCall] at h
    · simp only [tail, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [context.environment]
      exact modelStep_move_error context.profile h
  · rename_i link linked
    try simp only [linked]
    dsimp only [observedCall] at h ⊢
    obtain ⟨observed, h⟩ := observer_thrown h
    simp only [observed, Bool.false_eq_true, ↓reduceIte]
    cases link <;> try (simp [unlinkedCall] at h; done)
    case indirect catalog => exact callbackCall_move_error h
    by_cases tail : prefixes.tail = true
    · simp only [tail, ↓reduceIte] at h ⊢
      exact h
    · by_cases short : stack.length < method.argumentCount
      · simp [tail, short] at h
      · simp only [tail, short, ↓reduceIte, Bool.false_eq_true] at h ⊢
        raise_lockstep

#print axioms step_raise_call

/-- Receiver checks and runtime models raise the same exception at the relocated pc. -/
theorem step_raise_callvirt (method : CIL.Extraction.MethodRef) :
    StepRaise (.callvirt method) := by
  plain_cases
  rw [context.link]
  rcases linked : expected.linkAt pc with _ | link
  · simp only [linked] at h
    rw [context.environment]
    exact modelStep_move_error context.profile h
  simp only [linked] at h ⊢
  cases link <;> try exclude_raise
  all_goals
    by_cases short : stack.length < method.argumentCount
    · simp [short] at h
    · simp only [short, ↓reduceIte] at h ⊢
      raise_lockstep

#print axioms step_raise_callvirt

/-- Relocation preserves the fault from a constructor body or its runtime model. -/
theorem step_raise_newobj (constructor : Extraction.MethodRef) :
    StepRaise (.newobj constructor) := by

  plain_cases
  unfold newobjStep constructAggregate constructHolder constructObject at h ⊢
  rw [context.link]
  rcases linked : expected.linkAt pc with _ | link
  · simp only [linked] at h
    rw [context.environment]
    exact modelStep_move_error context.profile h
  simp only [linked] at h ⊢
  cases link
  case aggregate callee size =>
    by_cases short : (size = 0 || stack.length < constructor.parameters.length) = true
    · simp only [short, ↓reduceIte] at h; exclude_raise
    · simp only [short, ↓reduceIte, Bool.false_eq_true] at h ⊢
      raise_lockstep
  case holder callee size field =>
    by_cases short :
        (size.val < field.offset + spanFieldSize || stack.length < constructor.parameters.length) =
          true
    · simp only [short, ↓reduceIte] at h; exclude_raise
    · simp only [short, ↓reduceIte, Bool.false_eq_true] at h ⊢
      raise_lockstep
  case object callee bases size =>
    by_cases short : stack.length < constructor.parameters.length
    · simp [short] at h
    · simp only [short, ↓reduceIte] at h ⊢
      raise_lockstep
  all_goals first | exclude_raise | (simp [unlinkedCall] at h)

#print axioms step_raise_newobj

theorem step_raise_ret : StepRaise .ret := by
  intro expected actual r pc q args frame stack m action context h
  unfold step at h ⊢
  dsimp only [CIL.Instruction.relabel] at h ⊢
  step_observers
  rw [context.returnsValue, show actual.returnNarrow = expected.returnNarrow from by
    simp only [CIL.Method.returnNarrow, context.returnsValue, context.declared,
      context.environment]]
  unfold returnFrom at h ⊢
  repeat' first
    | (split at h <;> simp_all only)
    | raise_lockstep
    | exclude_raise

#print axioms step_raise_ret

/-- A thrown instance field load, such as a null receiver, is thrown by the relabeled load. -/
theorem step_raise_ldfld (field : CIL.Extraction.FieldRef) : StepRaise (.ldfld field) := by
  plain_cases
  rw [show fieldLoad actual field stack m = fieldLoad expected field stack m by
    simp only [fieldLoad, CIL.Method.fieldShape, context.environment]]
  raise_lockstep

#print axioms step_raise_ldfld

/-- A thrown instance field store is thrown by the relabeled store. -/
theorem step_raise_stfld (field : CIL.Extraction.FieldRef) : StepRaise (.stfld field) := by
  plain_cases
  rw [show fieldStore actual field stack m = fieldStore expected field stack m by
    simp only [fieldStore, CIL.Method.fieldShape, context.environment]]
  raise_lockstep

#print axioms step_raise_stfld

/-- A thrown field address is thrown by the relabeled address, which resolves the field alike. -/
theorem step_raise_ldflda (field : CIL.Extraction.FieldRef) : StepRaise (.ldflda field) := by
  plain_cases
  rw [show fieldReference actual field stack m = fieldReference expected field stack m by
    simp only [fieldReference, CIL.Method.fieldShape, context.environment]]
  raise_lockstep

#print axioms step_raise_ldflda

/-- Instructions dispatched directly to the memory evaluator preserve its faults. -/
theorem step_raise_instruction (op : CIL.Instruction)
    (relabels : ∀ r, op.relabel r = op)
    (dispatch : ∀ body pc args frame stack memory,
      step body op pc args frame stack memory =
        if unspecifiedOperands (observerCount op) stack then
          .error (.unsupported "Instruction observes unspecified vector bits")
        else do
          let (result, values) ← instruction op stack memory
          return .next (pc + 1) values frame result) : StepRaise op := by
  intro expected actual r pc q args frame stack memory exception context raised
  rw [dispatch] at raised
  rw [relabels, dispatch]
  split at raised
  · cases exception <;> cases raised
  · rename_i observed
    simp only [observed, Bool.false_eq_true, ↓reduceIte] at raised ⊢
    cases found : instruction op stack memory with
    | error fault => simpa only [found, bind, Except.bind] using raised
    | ok result =>
      simp only [found, bind, Except.bind, Pure.pure, Except.pure] at raised
      cases raised

#print axioms step_raise_instruction

/-- Only `throw` raises by itself; every other throw comes from a computation both steps share. -/
theorem step_raise (op : CIL.Instruction) : StepRaise op := by
  cases op
  case calli =>
    plain_cases
    rw [context.link]
    exact h
  case localloc =>
    plain_cases
    rw [context.declared]
    unfold localAllocation at h ⊢
    split at h
    · split at h <;> first | raise_lockstep | exclude_raise
    · exclude_raise
  case newarr | starg | stloc => exact (step_operands_outcome _ rfl).raise
  case div | div_un | rem | rem_un | add_ovf | add_ovf_un | sub_ovf | sub_ovf_un | mul_ovf
    | mul_ovf_un => exact step_raise_faulting _ rfl
  case conv_ovf target => exact step_raise_conv_ovf target
  case conv_ovf_un target => exact step_raise_conv_ovf_un target
  case ldarg index =>
    plain_cases
    rw [show loadArgument actual index args frame m = loadArgument expected index args frame m by
      simp only [loadArgument, context.arguments]]
    raise_lockstep
  case ldarga index =>
    plain_cases
    rw [show addressArgument actual index frame m = addressArgument expected index frame m by
      simp only [addressArgument, context.arguments]]
    raise_lockstep
  case ldloc | ldloca =>
    plain_cases
    lookup_raise
  case call method prefixes => exact step_raise_call method prefixes
  case callvirt method => exact step_raise_callvirt method
  case newobj constructor => exact step_raise_newobj constructor
  case cpblk | initblk | ldftn | ldstr | newString => plain_cases; raise_lockstep
  case ldsfld =>
    plain_cases
    rw [staticLoad_congr context.statics]
    raise_lockstep
  case ldsflda =>
    plain_cases
    rw [staticAddress_congr context.statics]
    raise_lockstep
  case ldobj | stobj | cpobj | sizeof =>
    plain_cases
    simp only [Method.valueShape, context.environment] at h ⊢
    first | solve | raise_lockstep | lookup_raise
  case initobj type =>
    plain_cases
    simp only [Method.valueShape, context.environment] at h ⊢
    generalize expected.environment.valueShape type = shape at h ⊢
    cases shape <;> simp only [ValueShape.size?] at h ⊢
    case span =>
      unfold initializeSpanHome at h ⊢
      split at h
      · lookup_raise
      · exclude_raise
    all_goals first | solve | raise_lockstep | exclude_raise
  case ldelem_any | stelem_any | ldelema =>
    plain_cases
    simp only [CIL.Method.elementShape, context.environment] at h ⊢
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
    first | exclude_raise | raise_lockstep
  case ldtoken operand =>
    cases operand <;> plain_cases
    case type => raise_lockstep
    case field => rw [staticAddress_congr context.statics]; raise_lockstep
  case stsfld =>
    plain_cases
    exclude_raise
  case ret => exact step_raise_ret
  case throw =>
    explicit_intro
    exact h
  case leave =>
    explicit_intro
    unfold leaveStep at h
    split at h <;> exclude_raise
  case endfinally =>
    explicit_intro
    unfold endFinallyStep at h
    repeat' first | (exclude_raise; done) | split at h
  case unadmitted =>
    explicit_intro
    exact h
  case add => exact step_raise_add
  case sub => exact step_raise_sub
  case clt_un => exact step_raise_clt_un
  case cgt_un => exact step_raise_cgt_un
  case blt_un target => exact step_raise_blt_un target
  case bge_un target => exact step_raise_bge_un target
  case bgt_un target => exact step_raise_bgt_un target
  case ble_un target => exact step_raise_ble_un target
  case ceq => exact step_raise_ceq
  case brfalse target => exact step_raise_brfalse target
  case brtrue target => exact step_raise_brtrue target
  case castclass type => exact step_raise_castclass type
  case isinst type => exact step_raise_isinst type
  case ldfld field => exact step_raise_ldfld field
  case ldflda field => exact step_raise_ldflda field
  case stfld field => exact step_raise_stfld field
  case beq target => exact step_raise_beq target
  case bne_un target => exact step_raise_bne_un target
  all_goals exact (step_tail_outcome _ rfl).raise

#print axioms step_raise
end CIL.Safety
