import CIL.Safety.HandlerSteps
import CIL.Safety.OperandSteps

/-!
# Step control flow

Where one checked step of `CIL.Safety.step` can go: the pc it resumes at and the method it
enters. These bound the control-flow graph of a method from its code alone, so region and
loop proofs can enumerate successors without stepping. `step_origin` classifies the action of
every successful step in one walk through `step`; the other theorems read their case from it.
-/

namespace CIL

/-- Every method index the call site at `pc` may enter: the callees of its link, none when the
    link table gives the pc no entry. -/
def Method.calleesAt (body : Method) (pc : Nat) : List Nat :=
  ((body.linkAt pc).map Link.callees).getD []

/-- A method a call site may enter is a callee of an entry of the link table at that pc. -/
theorem Method.calleesAt_mem {body : Method} {pc callee : Nat}
    (member : callee ∈ body.calleesAt pc) :
    ∃ entry ∈ body.links, entry.1 = pc ∧ callee ∈ entry.2.callees := by
  simp only [Method.calleesAt, Method.linkAt, linkLookup] at member
  cases found : body.links.find? (fun entry => entry.1 == pc) with
  | none => simp [found] at member
  | some entry =>
    simp only [found, Option.map_some, Option.getD_some] at member
    exact ⟨entry, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, member⟩

#print axioms Method.calleesAt_mem

end CIL

namespace CIL.Safety

/-- The method an action enters, if any. -/
def FrameAction.callee : FrameAction → Option Nat
  | .call callee .. | .tailCall callee .. | .construct callee .. => some callee
  | _ => none

/-- An indirect call can enter only a body named in the authenticated catalog of its link. -/
theorem calliStep_callee {signature : CIL.ManagedSignature} {tail : Bool} {link : Option CIL.Link}
    {frame : Frame} {stack : List Value} {memory : Memory} {action : FrameAction} {callee : Nat}
    (executed : calliStep signature tail link frame stack memory = .ok action)
    (enters : action.callee = some callee) :
      (CIL.Instruction.calli signature tail).readsLink = true ∧
        callee ∈ (link.map CIL.Link.callees).getD [] := by
  unfold calliStep at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve |
      cases executed
      simp only [FrameAction.callee, Option.some.injEq] at enters
      subst callee
      refine ⟨rfl, ?_⟩
      simp only [Option.map_some, Option.getD_some, CIL.Link.callees]
      exact indirectTarget_mem (by assumption)
    | solve | cases executed; cases enters
    | cases executed
    | split at executed
#print axioms calliStep_callee

/-- A successful step passed the unspecified-bits guard. -/
private theorem observer_ok {observed : Bool} {result : ExecutionResult FrameAction}
    {action : FrameAction}
    (h : (if observed then .error (.unsupported "Instruction observes unspecified vector bits")
      else result) = .ok action) :
    result = .ok action := by
  cases observed with
  | false => exact h
  | true => cases h

/-- What the action of a successful step says about the instruction that took it: where the frame
    resumes, which method the step enters, that only `ret` returns and that only `endfinally`
    raises. It does not bound where an instruction that reads exception clauses resumes. -/
def StepOrigin (body : CIL.Method) (op : CIL.Instruction) (pc : Nat) : FrameAction → Prop
  | .next target .. =>
    op.readsClauses = true ∨ (op.continues = true ∧ target = pc + 1) ∨ target ∈ op.targets
  | .call callee .. | .tailCall callee .. | .construct callee .. =>
    op.readsLink = true ∧ callee ∈ body.calleesAt pc
  | .returned .. => op = .ret
  | .raise .. => op = .endfinally

namespace StepOrigin

variable {body : CIL.Method} {op : CIL.Instruction} {pc target : Nat} {stack : List Value}
  {frame : Frame} {memory : Memory}

private theorem next (continues : op.continues = true) :
    StepOrigin body op pc (.next (pc + 1) stack frame memory) :=
  .inr (.inl ⟨continues, rfl⟩)
#print axioms StepOrigin.next

private theorem jump (among : target ∈ op.targets) :
    StepOrigin body op pc (.next target stack frame memory) :=
  .inr (.inr among)
#print axioms StepOrigin.jump

private theorem clauses (reads : op.readsClauses = true) :
    StepOrigin body op pc (.next target stack frame memory) :=
  .inl reads
#print axioms StepOrigin.clauses

end StepOrigin

/-- Every success of `result` is an action with the property. -/
private def Yields (property : FrameAction → Prop) (result : ExecutionResult FrameAction) : Prop :=
  ∀ action, result = .ok action → property action

namespace Yields

variable {property : FrameAction → Prop}

private theorem error (fault : ExecutionFault) : Yields property (.error fault) :=
  fun _ found => by cases found
#print axioms Yields.error

private theorem pure {action : FrameAction} (holds : property action) :
    Yields property (.ok action) :=
  fun _ found => by cases found; exact holds
#print axioms Yields.pure

private theorem bind {α : Type} {source : ExecutionResult α}
    {rest : α → ExecutionResult FrameAction}
    (yields : ∀ value, source = .ok value → Yields property (rest value)) :
    Yields property (source >>= rest) := by
  cases source with
  | error fault => exact error fault
  | ok value => exact yields value rfl
#print axioms Yields.bind

private theorem guarded {observed : Bool} {result : ExecutionResult FrameAction}
    (yields : Yields property result) :
    Yields property
      (if observed then .error (.unsupported "Instruction observes unspecified vector bits")
        else result) := by
  cases observed with
  | false => exact yields
  | true => exact error _
#print axioms Yields.guarded

end Yields

/-- The shared tail resumes at a target of `CIL.step` or at the next pc. -/
private theorem tail_origin {profile : FeatureProfile} {body : CIL.Method} (op : CIL.Instruction)
    (pc : Nat) (frame : Frame) (stack : List Value) (memory : Memory) :
    Yields (StepOrigin body op pc) (Dispatch.sharedTail profile op pc frame stack memory) := by
  unfold Dispatch.sharedTail
  split
  · split
    · exact .error _
    · refine .bind fun _ _ => ?_
      split
      · refine .bind fun _ _ => .pure (.inr ?_)
        exact CIL.step_next_target ‹_›
      · exact .error _
  · exact .bind fun _ found => .pure (StepOrigin.next (instruction_continues found))
#print axioms tail_origin

/-- Follows the shared computations and branches of a dispatcher arm to its actions. -/
local macro "yield_actions" : tactic => `(tactic| (
  repeat' first
    | exact .error _
    | exact .pure (StepOrigin.next rfl)
    | exact .pure (StepOrigin.jump (List.Mem.head _))
    | refine .bind fun _ _ => ?_
    | split))

/-- A runtime model resumes at the next pc. -/
private theorem model_origin {model : Option CIL.RuntimeModel} {body : CIL.Method}
    {op : CIL.Instruction} {pc : Nat} {frame : Frame} {stack : List Value} {memory : Memory}
    (continues : op.continues = true) :
    Yields (StepOrigin body op pc) (modelStep model body pc frame stack memory) := by
  intro _ found
  obtain ⟨_, _, _, rfl, _⟩ := modelStep_frame found
  exact StepOrigin.next continues
#print axioms model_origin

/-- An indirect call enters a method of the catalog its link names. -/
private theorem calli_origin {body : CIL.Method} {signature : CIL.ManagedSignature} {tail : Bool}
    {pc : Nat} {frame : Frame} {stack : List Value} {memory : Memory} :
    Yields (StepOrigin body (.calli signature tail) pc)
      (calliStep signature tail (body.linkAt pc) frame stack memory) := by
  intro action found
  cases action with
  | call | tailCall | construct => exact calliStep_callee found rfl
  | next | returned | raise =>
    unfold calliStep at found
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at found
    repeat' first | (cases found; done) | split at found
#print axioms calli_origin

/-- What the action of a successful step says about its instruction. -/
theorem step_origin {body : CIL.Method} {op : CIL.Instruction} {pc : Nat} {args : List Value}
    {frame : Frame} {stack : List Value} {memory : Memory} {action : FrameAction}
    (stepped : step body op pc args frame stack memory = .ok action) :
    StepOrigin body op pc action := by
  revert stepped action
  change Yields (StepOrigin body op pc) _
  by_cases shared : Dispatch.runsInTail op = true
  · rw [Dispatch.step_tail _ _ _ _ _ _ shared]
    exact .guarded (tail_origin op pc frame stack memory)
  cases pair : Dispatch.faultingPair? op with
  | some operate =>
    have continues : op.continues = true := by cases op <;> first | rfl | cases pair
    rw [Dispatch.step_faultingPair _ _ _ _ _ _ pair]
    refine .guarded ?_
    unfold Dispatch.arithmeticPair Dispatch.pushArithmetic
    split
    · exact .bind fun _ _ => .bind fun _ _ => .pure (StepOrigin.next continues)
    · exact tail_origin op pc frame stack memory
  | none =>
  cases conversion : Dispatch.faultingConversion? op with
  | some convert =>
    have continues : op.continues = true := by cases op <;> first | rfl | cases conversion
    rw [Dispatch.step_faultingConversion _ _ _ _ _ _ conversion]
    refine .guarded ?_
    unfold Dispatch.convertedNumber Dispatch.pushArithmetic
    split
    · exact .bind fun _ _ => .bind fun _ _ => .pure (StepOrigin.next continues)
    · exact tail_origin op pc frame stack memory
  | none =>
  by_cases tests : Dispatch.testsOperands op = true
  · cases op <;> first | (cases tests; done) | skip
    all_goals
      operand_tests
      refine .guarded ?_
    all_goals repeat' first
      | exact .error _
      | exact .pure (StepOrigin.next rfl)
      | exact .pure (StepOrigin.jump (List.Mem.head _))
      | (with_reducible exact tail_origin _ _ _ _ _)
      | refine .bind fun _ _ => ?_
      | unfold referenceCompareCall
      | unfold referenceSubtractCall
      | split
  cases op <;> first
    | exact absurd rfl shared
    | exact absurd rfl tests
    | (cases pair; done)
    | (cases conversion; done)
    | skip
  case' ldtoken operand => cases operand
  all_goals
    unfold step
    refine .guarded (observed := unspecifiedOperands _ _) ?_
    dsimp only
  all_goals first | (yield_actions; done) | skip
  case neg.localloc => unfold localAllocation; yield_actions
  case neg.initobj => unfold initializeSpanHome; yield_actions
  case neg.calli => exact calli_origin
  case neg.call =>
    split
    · split
      · exact .error _
      · exact model_origin (by simp_all [CIL.Instruction.continues])
    · refine .guarded (observed := unspecifiedOperands _ _) ?_
      split
      · repeat' first
          | exact .error _
          | exact .pure ⟨rfl, by simp [CIL.Method.calleesAt, *, CIL.Link.callees]⟩
          | refine .bind fun _ _ => ?_
          | split
      · intro _ found
        obtain ⟨untailed, ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl, member⟩⟩ := callbackCall_action found
        · exact StepOrigin.next (by simp [CIL.Instruction.continues, untailed])
        · exact ⟨rfl, by simp [CIL.Method.calleesAt, *, CIL.Link.callees]⟩
      · exact .error _
  case neg.callvirt =>
    repeat' first
      | exact .error _
      | exact model_origin rfl
      | exact .pure ⟨rfl, by simp [CIL.Method.calleesAt, *, CIL.Link.callees]⟩
      | (refine .bind fun _ selected => .pure ⟨rfl, ?_⟩
         simp only [CIL.Method.calleesAt, *, Option.map_some, Option.getD_some, CIL.Link.callees]
         exact virtualTarget_mem selected)
      | refine .bind fun _ _ => ?_
      | split
  case neg.newobj =>
    unfold newobjStep constructAggregate constructHolder constructObject
    repeat' first
      | exact .error _
      | exact model_origin rfl
      | exact .pure ⟨rfl, by simp [CIL.Method.calleesAt, *, CIL.Link.callees]⟩
      | refine .bind fun _ _ => ?_
      | split
      | dsimp only
  case neg.ret =>
    unfold returnFrom
    repeat' first
      | exact .error _
      | exact .pure rfl
      | refine .bind fun _ _ => ?_
      | split
  case neg.leave =>
    unfold leaveStep leaveFrom
    repeat' first | exact .error _ | exact .pure (StepOrigin.clauses rfl) | split
  case neg.endfinally =>
    unfold endFinallyStep leaveFrom
    repeat' first | exact .error _ | exact .pure rfl | exact .pure (StepOrigin.clauses rfl) | split

#print axioms step_origin

/-- A successful call or construction is a step of an instruction that reads its link, and enters
    a method its link at the step's pc lists. -/
theorem step_callee {body : CIL.Method} {op : CIL.Instruction} {pc : Nat} {args : List Value}
    {frame : Frame} {stack : List Value} {m : Memory} {action : FrameAction} {callee : Nat}
    (h : step body op pc args frame stack m = .ok action)
    (enters : action.callee = some callee) :
    op.readsLink = true ∧ callee ∈ body.calleesAt pc := by
  have origin := step_origin h
  cases action <;> cases enters <;> exact origin
#print axioms step_callee

/-- Only `endfinally` raises a recorded exception again, so no step of a body without exception
    clauses produces a `raise`. -/
theorem step_ne_raise {body : CIL.Method} {operation : CIL.Instruction} {pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {m : Memory}
    {location : LocatedFault} {object : Option Reference} {raised : Frame} {after : Memory}
    (empty : body.handlers = [])
    (h : step body operation pc args frame stack m = .ok (.raise location object raised after)) :
    False := by
  obtain rfl : operation = .endfinally := step_origin h
  rw [step_endfinally_of_handlers_nil empty] at h
  cases h

#print axioms step_ne_raise

/-- An indirect tail call cannot leave a caller continuation behind. -/
theorem step_managed_tail_action {body : CIL.Method} {signature : CIL.ManagedSignature}
    {pc : Nat} {args : List Value} {frame : Frame}
    {stack : List Value} {memory : Memory} {action : FrameAction}
    (executed : step body (.calli signature true) pc args frame stack memory =
      .ok action) :
    ∃ callee arguments result, action = .tailCall callee arguments result := by
  unfold step at executed
  replace executed := observer_ok executed
  unfold calliStep at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve | cases executed; exact ⟨_, _, _, rfl⟩
    | cases executed
    | split at executed
  all_goals simp_all
#print axioms step_managed_tail_action

/-- A step that stays in the frame resumes at the fallthrough of a continuing instruction or
    at one of its targets. -/
theorem step_next_target {body : CIL.Method} {op : CIL.Instruction} {pc : Nat} {args : List Value}
    {frame : Frame} {stack : List Value} {m : Memory} {target : Nat} {stack' : List Value}
    {frame' : Frame} {m' : Memory}
    (h : step body op pc args frame stack m = .ok (.next target stack' frame' m'))
    (free : op.readsClauses = true → body.handlers = [] := by
      first | assumption | (intro reads; cases reads)) :
    (op.continues = true ∧ target = pc + 1) ∨ target ∈ op.targets := by
  rcases step_origin h with reads | resumed
  · cases op <;> first | (cases reads; done) | skip
    · rw [step_leave_of_handlers_nil (free rfl)] at h
      cases h
      exact .inr (List.mem_singleton.mpr rfl)
    · rw [step_endfinally_of_handlers_nil (free rfl)] at h
      cases h
  · exact resumed

#print axioms step_next_target

/-- A `call` only ever enters the method its link names, never as a construction.
    Under a `tail.` prefix it retires the frame, and otherwise it calls and continues.
    A call whose pc states no link runs its runtime model, which continues at the next pc.
    Only a span constructor run in place changes the frame, and only in its home's span slot.
    A call under a catalog link runs outside `tail.`.
    It continues in the same frame or enters a callee. -/
theorem step_call_action {body : CIL.Method} {method : CIL.Extraction.MethodRef}
    {prefixes : CIL.CallPrefixes} {pc : Nat} {args : List Value}
    {frame : Frame} {stack : List Value} {m : Memory} {action : FrameAction}
    (h : step body (.call method prefixes) pc args frame stack m = .ok action) :
    (∃ callee, body.linkAt pc = some (.direct callee) ∧
      if prefixes.tail then ∃ arguments updated, action = .tailCall callee arguments updated
      else ∃ arguments rest m', action = .call callee arguments rest m') ∨
    (body.linkAt pc = none ∧ prefixes.tail = false ∧
      ∃ values final changed, action = .next (pc + 1) values changed final ∧
        (changed = frame ∨ ∃ constructor index width writable view newView,
          Extraction.runtimeModel body.environment .call method =
            some (.spanInPlace constructor) ∧
          constructor.shape = (width, writable) ∧
          frame.locals[index]? = some (.span width writable view) ∧
          changed = { frame with
            locals := frame.locals.set index (.span width writable (some newView)) })) ∨
    (∃ catalog, body.linkAt pc = some (.indirect catalog) ∧ prefixes.tail = false ∧
      ((∃ values final, action = .next (pc + 1) values frame final) ∨
        ∃ callee arguments rest m', action = .call callee arguments rest m')) := by
  unfold step observedCall at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' (first | contradiction | split at h)
  all_goals first
    | (cases h; exact .inl ⟨_, by assumption, by simp_all⟩)
    | (obtain ⟨_, _, _, rfl, framed⟩ := modelStep_frame (model := Extraction.runtimeModel
          body.environment .call method) (body := body) (pc := pc) (frame := frame)
          (stack := stack) (memory := m) h
       exact .inr (.inl ⟨by assumption, by simp_all, _, _, _, rfl, framed⟩))
    | (obtain ⟨untailed, ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl, _⟩⟩ := callbackCall_action h
       · exact .inr (.inr ⟨_, by assumption, untailed, .inl ⟨_, _, rfl⟩⟩)
       · exact .inr (.inr ⟨_, by assumption, untailed, .inr ⟨_, _, _, _, rfl⟩⟩))
#print axioms step_call_action

/-- A construction under an `.aggregate` link enters the constructor the link names with a
    temporary, never as a plain call. -/
theorem step_newobj_aggregate_action {body : CIL.Method} {constructor : CIL.Extraction.MethodRef}
    {callee pc : Nat} {size : Fin (2^64)} {args : List Value} {frame : Frame}
    {stack : List Value} {m : Memory} {action : FrameAction}
    (linked : body.linkAt pc = some (.aggregate callee size))
    (h : step body (.newobj constructor) pc args frame stack m = .ok action) :
    ∃ arguments rest frame' temporary kind m',
      action = .construct callee arguments rest frame' temporary kind m' := by
  unfold step newobjStep constructAggregate at h
  simp only [linked, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' (first | contradiction | split at h)
  all_goals (cases h; exact ⟨_, _, _, _, _, _, rfl⟩)
#print axioms step_newobj_aggregate_action

end CIL.Safety
