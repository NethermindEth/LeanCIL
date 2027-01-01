import CIL.Extraction.KernelEquation
import CIL.Safety.HandlerRelocation
import CIL.Safety.Imports
import CIL.Safety.StepFlow

/-!
# Linking separately proved libraries

A closed library relocated into a linked program runs exactly as it does alone; only method
indices are renamed, and static identities are not. Contracts proved on the library alone
therefore hold at the relocated indices, and `link` places each library's entry at an import
slot of the application, so a caller proved with `HoldsGiven` over its imports' contracts
holds for the concrete linked program (`composed`).
-/

namespace CIL

/-- Moves a catalog body index without changing its stable metadata identity. -/
def ManagedTarget.relocate (f : Nat → Nat) (target : ManagedTarget) : ManagedTarget :=
  { target with method := f target.method }

/-- Catalog relocation preserves the identity selected by an indirect call. -/
theorem ManagedTarget.find?_relocate (f : Nat → Nat) (catalog : List ManagedTarget)
    (identity : ManagedIdentity) :
    (catalog.map (ManagedTarget.relocate f)).find? (·.identity == identity) =
      (catalog.find? (·.identity == identity)).map (ManagedTarget.relocate f) := by
  induction catalog with
  | nil => rfl
  | cons target catalog ih =>
    simp only [List.map_cons, List.find?_cons, ManagedTarget.relocate]
    split <;> simp_all [ManagedTarget.relocate]

#print axioms ManagedTarget.find?_relocate

/-- Renames every method index a link enters. -/
def Link.relocate (f : Nat → Nat) : Link → Link
  | .direct method => .direct (f method)
  | .address method => .address method
  | .virtual targets => .virtual (targets.map fun (type, method) => (type, f method))
  | .aggregate constructor size => .aggregate (f constructor) size
  | .holder constructor size field => .holder (f constructor) size field
  | .object constructor bases size fields => .object (f constructor) bases size fields
  | .indirect catalog => .indirect (catalog.map (ManagedTarget.relocate f))

/-- A relocated link enters exactly the renamed methods of the original. -/
theorem Link.callees_relocate (f : Nat → Nat) (link : Link) :
    (link.relocate f).callees = link.callees.map f := by
  cases link <;> simp [Link.relocate, Link.callees, List.map_map, Function.comp_def,
    ManagedTarget.relocate]

#print axioms Link.callees_relocate

/-- Renames the method indices in a body's link table; its code, pcs, locals, profile and static
    sites are unchanged, since a call reads the method it enters from the table. -/
def Method.relocate (f : Nat → Nat) (body : Method) : Method :=
  { body with links := body.links.map fun entry => (entry.1, entry.2.relocate f) }

/-- A relocated body gives each pc the relocated link of the original. -/
theorem Method.linkAt_relocate (f : Nat → Nat) (body : Method) (pc : Nat) :
    (body.relocate f).linkAt pc = (body.linkAt pc).map (Link.relocate f) := by
  simp only [Method.linkAt, linkLookup, Method.relocate, List.find?_map, Option.map_map]
  rfl

#print axioms Method.linkAt_relocate

end CIL

namespace CIL.Safety

/-- Every method index the link tables of `lib`'s bodies enter is one of its own methods. -/
def Closed (lib : CIL.Program) : Prop :=
  ∀ (i : Nat) (body : CIL.Method), lib[i]? = some body →
    ∀ entry ∈ body.links, ∀ callee ∈ entry.2.callees, callee < lib.length

/-- Decides `Closed` for a concrete library. -/
def closedCheck (lib : CIL.Program) : Bool :=
  lib.all fun body => body.links.all fun entry => entry.2.callees.all (· < lib.length)

theorem Closed.of_check {lib : CIL.Program} (checked : closedCheck lib = true) : Closed lib := by
  intro i body found entry listed callee member
  simp only [closedCheck, List.all_eq_true, decide_eq_true_eq] at checked
  exact checked body (List.mem_of_getElem? found) entry listed callee member

/-- Method `i` of `lib` sits at `f i` in `linked`, relocated by `f`. -/
def RelocatesInto (lib linked : CIL.Program) (f : Nat → Nat) : Prop :=
  ∀ i (bound : i < lib.length), linked[f i]? = some (lib[i].relocate f)

/-- Renames the method a call or construction enters. -/
def FrameAction.relocate (f : Nat → Nat) : FrameAction → FrameAction
  | .call callee arguments rest memory => .call (f callee) arguments rest memory
  | .tailCall callee arguments memory => .tailCall (f callee) arguments memory
  | .construct callee arguments rest frame temporary kind memory =>
    .construct (f callee) arguments rest frame temporary kind memory
  | action => action

/-- A call's runtime model enters no callee, so relocating the body's links changes nothing it
    does. -/
theorem modelStep_relocate (f : Nat → Nat) (model : Option CIL.RuntimeModel) (body : Method)
    (pc : Nat) (frame : Frame) (stack : List Value) (memory : Memory) :
    modelStep model (body.relocate f) pc frame stack memory =
      (modelStep model body pc frame stack memory).map (FrameAction.relocate f) := by
  rw [modelStep_profile_congr (moved := body.relocate f) (body := body) rfl]
  cases executed : modelStep model body pc frame stack memory with
  | error => rfl
  | ok action =>
    obtain ⟨_, _, _, rfl, _⟩ := modelStep_frame executed
    rfl

#print axioms modelStep_relocate

theorem FrameAction.relocate_of_callee_none (f : Nat → Nat) (action : FrameAction)
    (none : action.callee = .none) : action.relocate f = action := by
  cases action <;> simp_all [FrameAction.relocate, FrameAction.callee]

theorem enterFrame_relocate (f : Nat → Nat) (body : CIL.Method) (args : List Value) (m : Memory) :
    enterFrame (body.relocate f) args m = enterFrame body args m := rfl

/-- Relocating a catalog renames the body an indirect call selects and selects no other. -/
theorem indirectTarget_relocate (f : Nat → Nat) (signature : CIL.ManagedSignature)
    (catalog : List CIL.ManagedTarget) (pointer : CIL.MethodPointer) :
    indirectTarget signature (catalog.map (CIL.ManagedTarget.relocate f)) pointer =
      (indirectTarget signature catalog pointer).map f := by
  unfold indirectTarget
  cases pointer.signature != signature with
  | true => rfl
  | false =>
    cases pointer.target with
    | none => rfl
    | some identity =>
      simp only [Bool.false_eq_true, ite_false, Option.bind, CIL.ManagedTarget.find?_relocate,
        Option.map_map]
      rfl

#print axioms indirectTarget_relocate

/-- Relocating the catalog an indirect call reads from its link changes only the body index of
    its selected action. -/
private theorem calliStep_relocate (f : Nat → Nat) (signature : CIL.ManagedSignature)
    (tail : Bool) (link : Option CIL.Link)
    (frame : Frame) (stack : List Value) (memory : Memory) :
    calliStep signature tail (link.map (CIL.Link.relocate f)) frame stack
        memory =
      (calliStep signature tail link frame stack memory).map
        (FrameAction.relocate f) := by
  cases stack with
  | nil => rfl
  | cons value values =>
    cases value <;> try rfl
    rename_i pointer
    rcases link with _ | link
    · rfl
    cases link <;> try rfl
    rename_i catalog
    cases selected : indirectTarget signature catalog pointer with
    | none =>
      simp only [calliStep, Option.map_some, CIL.Link.relocate, indirectTarget_relocate,
        selected, Option.map_none]
      rfl
    | some method =>
      simp only [calliStep, Option.map_some, CIL.Link.relocate, indirectTarget_relocate,
        selected]
      repeat' first
        | rfl
        | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map,
            FrameAction.relocate]
        | split

#print axioms calliStep_relocate

/-- Relocating the catalog that `String.Create` reads from its link renames its callback.
    Nothing else that the call does changes. -/
private theorem callbackCall_relocate (f : Nat → Nat) (method : CIL.Extraction.MethodRef)
    (catalog : List CIL.ManagedTarget) (tail : Bool) (pc : Nat) (frame : Frame)
    (stack : List Value) (memory : Memory) :
    callbackCall method (catalog.map (CIL.ManagedTarget.relocate f)) tail pc frame stack memory =
      (callbackCall method catalog tail pc frame stack memory).map (FrameAction.relocate f) := by
  unfold callbackCall
  split
  · split
    · rfl
    · unfold stringCreateStep
      split
      · rename_i pointer state length rest
        rw [indirectTarget_relocate]
        cases indirectTarget _ catalog pointer with
        | none => rfl
        | some callee =>
          simp only [Option.map_some]
          repeat' first
            | rfl
            | (split <;> try simp only [*, Bind.bind, Except.bind, Pure.pure, Except.pure,
                Except.map, FrameAction.relocate])
      · rfl
  · rfl

#print axioms callbackCall_relocate

/-- Relocating a dispatch table renames the selected body and keeps every fault. -/
private theorem virtualTarget_relocate (f : Nat → Nat) (memory : Memory)
    (targets : List (CIL.Extraction.TypeExpr × Nat)) (receiver : Reference) :
    virtualTarget memory (targets.map fun (type, method) => (type, f method)) receiver =
      (virtualTarget memory targets receiver).map f := by
  have lookup (identity : CIL.Extraction.TypeExpr) :
      (targets.map fun (type, method) => (type, f method)).lookup identity =
        (targets.lookup identity).map f := by
    induction targets with
    | nil => rfl
    | cons head tail ih =>
      obtain ⟨type, method⟩ := head
      simp only [List.map_cons, List.lookup_cons]
      split <;> simp_all
  unfold virtualTarget
  cases runtimeTypeOf memory receiver with
  | error => rfl
  | ok type =>
    simp only [Bind.bind, Except.bind, lookup]
    cases targets.lookup type.identity <;> rfl

#print axioms virtualTarget_relocate

/-- An instruction that reads no link steps alike whatever link table its body carries. -/
private theorem step_relinked {body : CIL.Method} (links : List (Nat × CIL.Link))
    {op : CIL.Instruction} (unlinked : op.readsLink = false) (pc : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) (m : Memory) :
    step { body with links := links } op pc args frame stack m =
      step body op pc args frame stack m := by
  -- The kernel unfolds a match that waits for an operand and compares the arms this
  -- instruction can still reach.
  cases op <;> first | (cases unlinked; done) | cil_kernel_rfl

#print axioms step_relinked

/-- A relocated body steps each instruction exactly as the original, entering the renamed
    method. -/
theorem step_relocate (f : Nat → Nat) (body : CIL.Method) (op : CIL.Instruction) (pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (m : Memory) :
    step (body.relocate f) op pc args frame stack m =
      (step body op pc args frame stack m).map (FrameAction.relocate f) := by
  cases linked : op.readsLink with
  | false =>
    rw [CIL.Method.relocate, step_relinked _ linked]
    cases stepped : step body op pc args frame stack m with
    | error => rfl
    | ok action =>
      have none : action.callee = .none := by
        cases enters : action.callee with
        | none => rfl
        | some callee => simpa [linked] using (step_callee stepped enters).1
      simp only [Except.map, FrameAction.relocate_of_callee_none f action none]
  | true =>
    cases op <;> simp only [CIL.Instruction.readsLink, Bool.false_eq_true] at linked
    case calli =>
      simp only [step, CIL.Method.linkAt_relocate]
      rw [apply_ite (Except.map (FrameAction.relocate f))]
      refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
      exact calliStep_relocate f _ _ (body.linkAt pc) frame stack m
    case callvirt method =>
      simp only [step, observerCount, CIL.Method.linkAt_relocate]
      by_cases unknown : unspecifiedOperands method.argumentCount stack = true
      · simp only [unknown, ite_true]
        rfl
      simp only [unknown, Bool.false_eq_true, ite_false]
      rcases body.linkAt pc with _ | link
      · exact modelStep_relocate f _ body pc frame stack m
      cases link <;> try rfl
      case direct index =>
        simp only [Option.map_some, CIL.Link.relocate]
        repeat' first
          | rfl
          | (split <;> try simp only [*, Bind.bind, Except.bind, Pure.pure, Except.pure,
              Except.map, FrameAction.relocate])
      rename_i table
      simp only [Option.map_some, CIL.Link.relocate, virtualTarget_relocate]
      split
      · rfl
      cases (stack.take method.argumentCount).reverse.mapM (callArgument frame m) with
      | error => rfl
      | ok arguments =>
        simp only [Bind.bind, Except.bind]
        split
        · rename_i receiver _
          cases virtualTarget m table receiver <;> rfl
        all_goals rfl
    all_goals
      simp only [step, observedCall, CIL.Method.linkAt_relocate]
      rw [apply_ite (Except.map (FrameAction.relocate f))]
      refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
      rcases body.linkAt pc with _ | link
      · first
        | rfl
        | exact modelStep_relocate ..
        | (dsimp only
           rw [apply_ite (Except.map (FrameAction.relocate f))]
           exact ite_congr rfl (fun _ => rfl) (fun _ => modelStep_relocate ..))
      cases link <;> try rfl
      all_goals simp only [Option.map_some, CIL.Link.relocate, newobjStep, constructAggregate,
        constructHolder, constructObject]
      all_goals repeat' first
        | rfl
        | exact callbackCall_relocate f _ _ _ _ _ _ _
        | (split <;> try simp only [*, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map,
            FrameAction.relocate])

/-- A method that `step` enters is one its link table lists, so it is in a closed library. -/
theorem Closed.callee {lib : CIL.Program} (closed : Closed lib) {method pc : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args : List Value} {frame : Frame}
    {stack : List Value}
    {m : Memory} {action : FrameAction} {callee : Nat} (found : lib[method]? = some body)
    (stepped : step body op pc args frame stack m = .ok action)
    (enters : action.callee = some callee) :
    callee < lib.length := by
  obtain ⟨entry, listed, _, member⟩ := CIL.Method.calleesAt_mem (step_callee stepped enters).2
  exact closed method body found entry listed callee member

/-- Only the origin of a fault moves. Its memory and the raised exception are preserved. -/
def FaultState.relocate (f : Nat → Nat) (state : FaultState) : FaultState :=
  { state with location := state.location.relocateMethod f }

/-- Expiring a frame reads only the allocations it owns. -/
private theorem leaveFrame_relocate (f : Nat → Nat) (frame : Frame) (memory : Memory) :
    leaveFrame (frame.relocate f) memory = leaveFrame frame memory := rfl

#print axioms leaveFrame_relocate

/-- Fresh activations have no handlers to resume. -/
private theorem entered_relocate {body : CIL.Method} {args : List Value} {memory after : Memory}
    {frame : Frame} (f : Nat → Nat) (entered : enterFrame body args memory = .ok (frame, after)) :
    frame.relocate f = frame := by
  simp only [enterFrame, Bind.bind, Except.bind, Pure.pure, Except.pure] at entered
  split at entered
  · contradiction
  split at entered
  · contradiction
  cases entered
  rfl

#print axioms entered_relocate

/-- Moving link targets preserves whether the faulting operation accesses a null pointer. -/
private theorem raisedException_relocate (f : Nat → Nat) (body : CIL.Method) (pc : Nat)
    (op : CIL.Instruction) (stack : List Value) (fault : ExecutionFault)
    (object : Option Reference) :
    raisedException (body.relocate f) pc op stack fault object =
      raisedException body pc op stack fault object := by
  have same : accessedAddresses (body.relocate f) pc op stack =
      accessedAddresses body pc op stack := by
    cases op <;> try rfl
    simp only [accessedAddresses, CIL.Method.linkAt_relocate]
    cases body.linkAt pc <;> rfl
  simp only [raisedException, accessesNull, same]
  split <;> rfl

#print axioms raisedException_relocate

/-- A handler abandons precisely the same pending resumptions when execution moves. -/
private theorem exitHandlers_relocate (f : Nat → Nat) (body : CIL.Method)
    (pc target : Nat) (frame : Frame) :
    exitHandlers (body.relocate f) pc target (frame.relocate f) =
      (exitHandlers body pc target frame).relocate f := by
  simp only [exitHandlers, Frame.relocate, List.filter_map]
  rfl

#print axioms exitHandlers_relocate

/-- A catch receives the same exception object. A finally clause saves its relocated origin. -/
private theorem recover_relocate (f : Nat → Nat) (method : Nat) (body : CIL.Method) (pc : Nat)
    (frame : Frame) (memory : Memory) (state : FaultState) :
    recover (f method) (body.relocate f) pc (frame.relocate f) memory (state.relocate f) =
      ((recover method body pc frame memory state).mapError (FaultState.relocate f)).map
        (fun (target, stack, next, updated) => (target, stack, next.relocate f, updated)) := by
  have unprotected : (body.relocate f).unprotectedAt pc = body.unprotectedAt pc := rfl
  have handlers : (body.relocate f).handlers = body.handlers := rfl
  simp only [recover, unprotected, handlers, exitHandlers_relocate, FaultState.relocate,
    LocatedFault.relocateMethod]
  repeat' first | rfl | split

#print axioms recover_relocate

/-- Checked execution relocates every fault origin, including a pending raise in a finally
    handler, preserving the exception object, fault memory and unwound memory. -/
theorem runFaulting_relocate {lib linked : CIL.Program} {f : Nat → Nat} (closed : Closed lib)
    (relocates : RelocatesInto lib linked f) (fuel method pc : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) (memory : Memory) (bound : method < lib.length) :
    runFaulting (linked[·]?) fuel (f method) pc args (frame.relocate f) stack memory =
      (runFaulting (lib[·]?) fuel method pc args frame stack memory).mapError
        (FaultState.relocate f) := by
  induction fuel generalizing method pc args frame stack memory with
  | zero => rfl
  | succ fuel ih =>
    have found : lib[method]? = some lib[method] := List.getElem?_eq_getElem bound
    have moved := relocates method bound
    generalize lib[method] = body at found moved
    have recovering (active : Frame) (current : Memory) (state : FaultState) :
        (do
          let (target, values, next, updated) ← recover (f method) (body.relocate f) pc
            (active.relocate f) current (state.relocate f)
          runFaulting (linked[·]?) fuel (f method) target args next values updated) =
        (do
          let (target, values, next, updated) ← recover method body pc active current state
          runFaulting (lib[·]?) fuel method target args next values updated).mapError
            (FaultState.relocate f) := by
      rw [recover_relocate]
      cases recover method body pc active current state with
      | error => rfl
      | ok resumed =>
        obtain ⟨target, values, next, updated⟩ := resumed
        exact ih method target args next values updated bound
    have entering {callee : Nat} {child : CIL.Method} {arguments : List Value}
        {current : Memory} {setup : Frame × Memory} (inside : callee < lib.length)
        (entered : enterFrame child arguments current = .ok setup) :
        runFaulting (linked[·]?) fuel (f callee) 0 arguments setup.1 [] setup.2 =
          (runFaulting (lib[·]?) fuel callee 0 arguments setup.1 [] setup.2).mapError
            (FaultState.relocate f) := by
      have movedChild := ih callee 0 arguments setup.1 [] setup.2 inside
      rw [entered_relocate f entered] at movedChild
      exact movedChild
    rw [runFaulting_succ, runFaulting_succ]
    cases ho : body.code[pc]? with
    | none =>
      have lo : (body.relocate f).code[pc]? = none := ho
      simp only [found, moved, ho, lo]
      rfl
    | some op =>
      have lo : (body.relocate f).code[pc]? = some op := ho
      simp only [found, moved, ho, lo, step_relocate, step_relocateHandlers]
      cases hs : step body op pc args frame stack memory with
      | error fault =>
        simp only [Except.map, raisedException_relocate]
        exact recovering frame memory ⟨⟨method, pc, fault⟩, memory, leaveFrame frame memory,
          raisedException body pc op stack fault (thrownReference memory op stack)⟩
      | ok action =>
        cases action <;>
          simp only [Except.map, FrameAction.relocateHandlers, FrameAction.relocate]
        case next target values nextFrame updated =>
          exact ih method target args nextFrame values updated bound
        case returned values updated =>
          rw [leaveFrame_relocate]
          cases values.mapM (checkedValue (leaveFrame frame updated)) <;> rfl
        case raise location object raised after =>
          simp only [raisedException_relocate]
          exact recovering raised after ⟨location, after, leaveFrame raised after,
            raisedException body pc op stack location.fault object⟩
        case call callee arguments rest updated =>
          have inside := closed.callee found hs rfl
          have child : lib[callee]? = some lib[callee] := List.getElem?_eq_getElem inside
          have childMoved := relocates callee inside
          generalize lib[callee] = callBody at child childMoved
          simp only [child, childMoved, enterFrame_relocate, Bind.bind, Except.bind,
            Except.mapError]
          cases he : enterFrame callBody arguments updated with
          | error => rfl
          | ok setup =>
            simp only
            rw [entering inside he]
            cases runFaulting (lib[·]?) fuel callee 0 arguments setup.1 [] setup.2 with
            | error state => exact recovering frame state.unwoundMemory (state.unwind frame)
            | ok result =>
              exact ih method (pc + 1) args frame (result.2 ++ rest) result.1 bound
        case tailCall callee arguments updated =>
          have inside := closed.callee found hs rfl
          have child : lib[callee]? = some lib[callee] := List.getElem?_eq_getElem inside
          have childMoved := relocates callee inside
          generalize lib[callee] = callBody at child childMoved
          simp only [child, childMoved, enterFrame_relocate, Bind.bind, Except.bind,
            Except.mapError]
          change (if (callBody.returnsValue != body.returnsValue) then _ else _) = _
          cases returns : callBody.returnsValue != body.returnsValue with
          | true => rfl
          | false =>
            simp only [Bool.false_eq_true, ite_false, leaveFrame_relocate]
            cases checked : arguments.mapM (checkedValue (leaveFrame frame updated)) with
            | error => rfl
            | ok values =>
              simp only
              cases he : enterFrame callBody values (leaveFrame frame updated) with
              | error => rfl
              | ok setup => exact entering inside he
        case construct callee arguments rest nextFrame temporary kind updated =>
          have inside := closed.callee found hs rfl
          have child : lib[callee]? = some lib[callee] := List.getElem?_eq_getElem inside
          have childMoved := relocates callee inside
          generalize lib[callee] = callBody at child childMoved
          simp only [child, childMoved, enterFrame_relocate, Bind.bind, Except.bind,
            Except.mapError]
          cases he : enterFrame callBody arguments updated with
          | error => rfl
          | ok setup =>
            simp only
            rw [entering inside he]
            cases runFaulting (lib[·]?) fuel callee 0 arguments setup.1 [] setup.2 with
            | error state =>
              exact recovering nextFrame state.unwoundMemory (state.unwind nextFrame)
            | ok result =>
              obtain ⟨final, values⟩ := result
              simp only [Except.mapError]
              cases !values.isEmpty with
              | true => rfl
              | false =>
                simp only [Bool.false_eq_true, ite_false]
                cases loadLocal final (constructorSlot kind temporary) with
                | error => rfl
                | ok value => exact ih method (pc + 1) args nextFrame (value :: rest) final bound

#print axioms runFaulting_relocate

/-- A closed library runs in the linked program with the same handlers and memory. The
    relocated frame and the result name fault origins by their linked method indices. -/
theorem run_relocate {lib linked : CIL.Program} {f : Nat → Nat} (closed : Closed lib)
    (relocates : RelocatesInto lib linked f) (fuel method pc : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) (memory : Memory) (bound : method < lib.length) :
    run linked fuel (f method) pc args (frame.relocate f) stack memory =
      (run lib fuel method pc args frame stack memory).mapError
        (LocatedFault.relocateMethod f) := by
  unfold run runWith
  rw [runFaulting_relocate closed relocates _ _ _ _ _ _ _ bound]
  cases runFaulting (lib[·]?) fuel method pc args frame stack memory <;> rfl

/-- `run_relocate` from a method entry. -/
theorem invoke_relocate {lib linked : CIL.Program} {f : Nat → Nat} (closed : Closed lib)
    (relocates : RelocatesInto lib linked f) (fuel method : Nat) (args : List Value)
    (memory : Memory) (bound : method < lib.length) :
    invoke linked fuel (f method) args memory =
      (invoke lib fuel method args memory).mapError (LocatedFault.relocateMethod f) := by
  have found : lib[method]? = some lib[method] := List.getElem?_eq_getElem bound
  have moved := relocates method bound
  generalize lib[method] = body at found moved
  simp only [invoke_eq, found, moved, enterFrame_relocate, Bind.bind, Except.bind, Except.mapError]
  cases args.mapM (checkedValue memory) with
  | error fault => rfl
  | ok checked =>
    simp only
    cases he : enterFrame body checked memory with
    | error fault => rfl
    | ok entered =>
      obtain ⟨frame, entered⟩ := entered
      have result := run_relocate closed relocates fuel method 0 checked frame [] entered bound
      rw [entered_relocate f he] at result
      exact result

/-- Only an index the library has can return or raise. -/
theorem invoke_bound {lib : CIL.Program} {fuel method : Nat} {args : List Value} {memory : Memory}
    {outcome : Except LocatedFault (Memory × List Value)} (resolved : NoInvalidState outcome)
    (invoked : invoke lib fuel method args memory = outcome) : method < lib.length := by
  apply Classical.byContradiction
  intro outside
  rw [invoke_unlinked (List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt outside))] at invoked
  exact resolved _ invoked.symm rfl

/-- A raised exception is raised by the relocated method. -/
theorem Raises.relocate {lib linked : CIL.Program} {f : Nat → Nat} {method : Nat}
    {args : List Value} {memory : Memory} {exception : ExceptionIdentity}
    (raised : Raises lib method args memory exception)
    (closed : Closed lib) (relocates : RelocatesInto lib linked f) :
    Raises linked (f method) args memory exception := by
  obtain ⟨fuel, fault, invoked, thrown⟩ := raised
  have bound := invoke_bound (fun located same => by
    cases same
    rw [thrown]
    exact (ExecutionFault.invalidState_ne_raise exception).symm) invoked
  refine ⟨fuel, fault.relocateMethod f, ?_, thrown⟩
  rw [invoke_relocate closed relocates fuel method args memory bound, invoked]
  rfl

/-- A contract proved on a closed library holds at the relocated index. -/
theorem MethodContract.Holds.relocate {Input Output : Type} {c : MethodContract Input Output}
    {lib linked : CIL.Program} {f : Nat → Nat} {method : Nat} (holds : c.Holds lib method)
    (closed : Closed lib) (relocates : RelocatesInto lib linked f) :
    c.Holds linked (f method) := by
  intro input initial permitted
  obtain ⟨fuel, ⟨final, values⟩, invoked, framed, returns⟩ := holds input initial permitted
  have bound := invoke_bound (outcome := .ok (final, values)) (fun _ h => nomatch h) invoked
  refine ⟨fuel, (final, values), ?_, framed, returns⟩
  dsimp only [Execution] at invoked ⊢
  rw [invoke_relocate closed relocates fuel method _ initial bound, invoked]
  rfl

/-- Both outcomes transfer: a normal return as for `MethodContract`, a raise by
    `Raises.relocate`. -/
theorem OutcomeContract.Holds.relocate {Input Output : Type} {c : OutcomeContract Input Output}
    {lib linked : CIL.Program} {f : Nat → Nat} {method : Nat} (holds : c.Holds lib method)
    (closed : Closed lib) (relocates : RelocatesInto lib linked f) :
    c.Holds linked (f method) := by
  intro input initial permitted
  have outcome := holds input initial permitted
  revert outcome
  cases c.raises input initial with
  | some exception => exact fun raised => raised.relocate closed relocates
  | none =>
    intro ⟨fuel, final, values, invoked, framed, returns⟩
    have bound := invoke_bound (outcome := .ok (final, values)) (fun _ h => nomatch h) invoked
    refine ⟨fuel, final, values, ?_, framed, returns⟩
    rw [invoke_relocate closed relocates fuel method _ initial bound, invoked]
    rfl

/-- A contract proved given its imports holds at the relocated index of any closed completion
    whose imports meet their contracts. -/
theorem MethodContract.relocateGiven {Input Output : Type} {c : MethodContract Input Output}
    {base completion target : CIL.Program} {imports : CIL.Program -> Prop} {method : Nat}
    {f : Nat -> Nat}
    (given : HoldsGiven base imports (fun linked => c.Holds linked method))
    (linkedPrefix : Links base completion) (met : imports completion) (closed : Closed completion)
    (relocates : RelocatesInto completion target f) : c.Holds target (f method) :=
  (given completion linkedPrefix met).relocate closed relocates

/-- `MethodContract.relocateGiven` for outcome contracts. -/
theorem OutcomeContract.relocateGiven {Input Output : Type} {c : OutcomeContract Input Output}
    {base completion target : CIL.Program} {imports : CIL.Program -> Prop} {method : Nat}
    {f : Nat -> Nat}
    (given : HoldsGiven base imports (fun linked => c.Holds linked method))
    (linkedPrefix : Links base completion) (met : imports completion) (closed : Closed completion)
    (relocates : RelocatesInto completion target f) : c.Holds target (f method) :=
  (given completion linkedPrefix met).relocate closed relocates

/-- A separately extracted library: its exported method at index 0, then its private helpers. -/
structure Library where
  entry : CIL.Method
  helpers : CIL.Program := []

/-- The library as a standalone program: the entry at index 0, then the helpers. -/
def Library.program (lib : Library) : CIL.Program := lib.entry :: lib.helpers

/-- Helpers of the libraries before `j`. -/
def helperOffset (libs : List Library) (j : Nat) : Nat :=
  ((libs.take j).map (·.helpers.length)).sum

/-- Library `j`'s entry fills import slot `j`; its helpers follow every entry, after earlier
    libraries' helpers. -/
def linkSlot (app : CIL.Program) (libs : List Library) (j : Nat) : Nat → Nat
  | 0 => importIndex app j
  | i + 1 => app.length + libs.length + helperOffset libs j + i

/-- `app`, then every library entry at its import slot, then every library's helpers. -/
def link (app : CIL.Program) (libs : List Library) : CIL.Program :=
  app ++ libs.mapIdx (fun j lib => lib.entry.relocate (linkSlot app libs j)) ++
    (libs.mapIdx fun j lib => lib.helpers.map (CIL.Method.relocate (linkSlot app libs j))).flatten

theorem link_links (app : CIL.Program) (libs : List Library) : Links app (link app libs) :=
  ⟨_, List.append_assoc _ _ _⟩

/-- Element `k` of block `j` sits after the lengths of the earlier blocks in the flattening. -/
theorem getElem?_flatten_offset {blocks : List (List α)} {j k : Nat} (hj : j < blocks.length)
    (hk : k < blocks[j].length) :
    blocks.flatten[((blocks.take j).map List.length).sum + k]? = blocks[j][k]? := by
  induction blocks generalizing j with
  | nil => cases hj
  | cons block rest ih =>
    cases j with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons,
        List.getElem_cons_zero] at hk ⊢
      exact List.getElem?_append_left hk
    | succ j =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
        List.getElem_cons_succ] at hk ⊢
      rw [List.getElem?_append_right (by omega),
        show block.length + ((rest.take j).map List.length).sum + k - block.length =
          ((rest.take j).map List.length).sum + k by omega]
      exact ih (Nat.lt_of_succ_lt_succ hj) hk

/-- Every library lands in the linked program relocated by its slot map. -/
theorem link_relocates (app : CIL.Program) (libs : List Library) {j : Nat}
    (hj : j < libs.length) :
    RelocatesInto libs[j].program (link app libs) (linkSlot app libs j) := by
  intro i bound
  cases i with
  | zero =>
    simp only [link, linkSlot, importIndex, Library.program, List.getElem_cons_zero,
      List.append_assoc]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using hj), List.getElem?_mapIdx,
      List.getElem?_eq_getElem hj]
    rfl
  | succ i =>
    simp only [Library.program, List.length_cons] at bound
    simp only [link, linkSlot, Library.program, List.getElem_cons_succ, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
    have lengths :
        (libs.mapIdx fun j lib =>
          lib.helpers.map (CIL.Method.relocate (linkSlot app libs j))).map List.length =
        libs.map (·.helpers.length) :=
      List.ext_getElem (by simp) (by intro n _ _; simp)
    have offset : app.length + libs.length + helperOffset libs j + i - app.length -
        (libs.mapIdx fun j lib => lib.entry.relocate (linkSlot app libs j)).length =
        (((libs.mapIdx fun j lib =>
          lib.helpers.map (CIL.Method.relocate (linkSlot app libs j))).take j).map
            List.length).sum + i := by
      rw [List.map_take, lengths, ← List.map_take]
      simp only [helperOffset, List.length_mapIdx]
      omega
    rw [offset, getElem?_flatten_offset (by simpa using hj)
      (by simpa using Nat.lt_of_succ_lt_succ bound)]
    simp only [List.getElem_mapIdx, List.getElem?_map,
      List.getElem?_eq_getElem (Nat.lt_of_succ_lt_succ bound)]
    rfl

/-- A method property that survives relocating its closed library, such as a proved contract. -/
structure Relocatable where
  holds : CIL.Program → Nat → Prop
  relocate : ∀ {lib linked : CIL.Program} {f : Nat → Nat} {method : Nat},
    Closed lib → HandlerFree lib → RelocatesInto lib linked f → holds lib method →
      holds linked (f method)

/-- A method contract as an import specification. -/
def MethodContract.relocatable {Input Output : Type} (c : MethodContract Input Output) :
    Relocatable :=
  ⟨c.Holds, fun closed _ relocates holds => holds.relocate closed relocates⟩

/-- An outcome contract as an import specification. -/
def OutcomeContract.relocatable {Input Output : Type} (c : OutcomeContract Input Output) :
    Relocatable :=
  ⟨c.Holds, fun closed _ relocates holds => holds.relocate closed relocates⟩

/-- Import slot `j` of `app` meets `specs[j]`. -/
def Imports (app : CIL.Program) (specs : List Relocatable) (linked : CIL.Program) : Prop :=
  ∀ j (bound : j < specs.length), specs[j].holds linked (importIndex app j)

/-- Libraries proved alone meet their import specifications in the linked program. -/
theorem link_imports {app : CIL.Program} {libs : List Library} {specs : List Relocatable}
    (length : libs.length = specs.length)
    (closed : ∀ j (bound : j < libs.length), Closed libs[j].program)
    (free : ∀ j (bound : j < libs.length), HandlerFree libs[j].program)
    (proved : ∀ j (bound : j < libs.length) (spec : j < specs.length),
      specs[j].holds libs[j].program 0) :
    Imports app specs (link app libs) := fun j spec =>
  have bound : j < libs.length := length ▸ spec
  specs[j].relocate (f := linkSlot app libs j) (method := 0) (closed j bound) (free j bound)
    (link_relocates app libs bound) (proved j bound spec)

/-- A caller proved given its imports holds for the concrete program linking libraries proved
    alone. -/
theorem composed {app : CIL.Program} {libs : List Library} {specs : List Relocatable}
    {claim : CIL.Program → Prop} (given : HoldsGiven app (Imports app specs) claim)
    (length : libs.length = specs.length)
    (closed : ∀ j (bound : j < libs.length), Closed libs[j].program)
    (free : ∀ j (bound : j < libs.length), HandlerFree libs[j].program)
    (proved : ∀ j (bound : j < libs.length) (spec : j < specs.length),
      specs[j].holds libs[j].program 0) :
    claim (link app libs) :=
  given.discharge (link_links app libs) (link_imports length closed free proved)

/-- A claim given stronger imports. -/
theorem HoldsGiven.mono {base : CIL.Program} {weak strong claim : CIL.Program → Prop}
    (given : HoldsGiven base weak claim) (implies : ∀ linked, strong linked → weak linked) :
    HoldsGiven base strong claim :=
  fun linked links met => given linked links (implies linked met)

#print axioms step_callee
#print axioms step_relocate
#print axioms run_relocate
#print axioms invoke_relocate
#print axioms Raises.relocate
#print axioms MethodContract.Holds.relocate
#print axioms OutcomeContract.Holds.relocate
#print axioms MethodContract.relocateGiven
#print axioms OutcomeContract.relocateGiven
#print axioms link_relocates
#print axioms composed

end CIL.Safety
