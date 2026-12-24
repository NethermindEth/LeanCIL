import CIL.Safety.Loops
import CIL.Safety.SymbolicExecution
import CIL.Safety.LoopFacts
import CIL.Safety.NumericLocals
import CIL.Safety.Obligations
import CIL.Safety.MissingFacts
import CIL.TermAccess

/-!
# Loop path automation

Fuel-free reasoning about loops in the checked interpreter. `LoopReaches` is a checked path
between two loop states whose fuel cost is existential, so proofs compose fetched
instructions without counting steps. `cil_loop_steps` walks a goal to an invariant cutpoint, and
`loopSteps` is the walk the frame tactics of `CIL.Safety.LoopFrameSteps` share; each reuses the
symbolic stepping tactics and takes, besides an explicit list, the facts `gatherLoopFacts` finds
in the proof context.
-/

namespace CIL.Safety

/-- Locate an invariant cutpoint by instruction shape. Missing matches point past
    the body and cannot satisfy the checked fetch obligations below. -/
def instructionLocation (body : CIL.Method) (predicate : CIL.Instruction → Bool) : Nat :=
  body.code.findIdx predicate

/-- A finite checked path whose cost is inferred while composing its instructions. -/
def LoopReaches (program : CIL.Program) (method : Nat) (args : List Value)
    (source target : LoopState) : Prop :=
  WP (fun cost reached => LoopSegment program method args source reached cost)
    (fun reached => reached = target)

theorem loop_reaches_refl {program : CIL.Program} {method : Nat} {args : List Value}
    {state : LoopState} : LoopReaches program method args state state :=
  ⟨0, state, (fun _ => rfl), rfl⟩

/-- Prepends one fetched non-branching step to a loop path. -/
theorem loop_reaches_next {program : CIL.Program} {method pc next : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack values : List Value}
    {frame nextFrame : Frame} {memory updated : Memory} {target : LoopState}
    (found : program[method]? = some body)
    (instruction : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory = .ok (.next next values nextFrame updated))
    (rest : LoopReaches program method args ⟨next, nextFrame, values, updated⟩ target) :
    LoopReaches program method args ⟨pc, frame, stack, memory⟩ target := by
  obtain ⟨cost, reached, segment, rfl⟩ := rest
  refine ⟨cost + 1, reached, ?_, rfl⟩
  intro fuel
  change run program (fuel + (cost + 1)) method pc args frame stack memory = _
  rw [← Nat.add_assoc, run_next found instruction stepped]
  exact segment fuel

/-- A state terminates if its fetched instruction steps to a state that terminates. -/
theorem loop_terminates_next {program : CIL.Program} {method pc next : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack values : List Value}
    {frame nextFrame : Frame} {memory updated : Memory} {post : Memory → List Value → Prop}
    (found : program[method]? = some body)
    (instruction : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory = .ok (.next next values nextFrame updated))
    (rest : LoopTerminates program method args post ⟨next, nextFrame, values, updated⟩) :
    LoopTerminates program method args post ⟨pc, frame, stack, memory⟩ :=
  WP.step found instruction stepped rest

/-- A fetched `ret` whose checked results satisfy `post` terminates. -/
theorem loop_terminates_return {program : CIL.Program} {method pc : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack values : List Value}
    {frame : Frame} {memory updated : Memory} {post : Memory → List Value → Prop}
    (found : program[method]? = some body)
    (instruction : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory = .ok (.returned values updated))
    (checked : values.mapM (checkedValue (leaveFrame frame updated)) = .ok values)
    (satisfied : post (leaveFrame frame updated) values) :
    LoopTerminates program method args post ⟨pc, frame, stack, memory⟩ :=
  WP.returned found instruction stepped checked satisfied

theorem loop_reaches_terminates {program : CIL.Program} {method : Nat} {args : List Value}
    {source target : LoopState} {post : Memory → List Value → Prop}
    (path : LoopReaches program method args source target)
    (finished : LoopTerminates program method args post target) :
    LoopTerminates program method args post source := by
  obtain ⟨cost, reached, segment, rfl⟩ := path
  exact WP.of_prefix segment finished

#print axioms loop_reaches_next
#print axioms loop_terminates_return
#print axioms loop_reaches_terminates

/-- Where a loop stepping tactic takes its goal: to the target state of a `LoopReaches`, or along
    a `LoopTerminates` through its return, up to a linked call or return, or up to the pc `target`
    and any struct store before it. -/
inductive LoopStepping where
  | reach
  | finish
  | advance
  | resume (target : Nat)
  deriving BEq

/-- The list lemmas that put a stepped stack in literal form. -/
def loopStackLemmas : Array Lean.Name :=
  #[``List.drop_succ_cons, ``List.drop_zero, ``List.drop_nil, ``List.take_succ_cons,
    ``List.take_zero, ``List.take_nil, ``List.reverse_cons, ``List.reverse_nil,
    ``List.nil_append, ``List.cons_append, ``List.append_nil]

open Lean Meta in
/-- The source state of a loop goal and, for `LoopReaches`, its target. A `LoopUnwinds` goal,
    defined in `CIL.Safety.Unwinding`, has a source state and no target. -/
def loopGoalStates (target : Expr) : MetaM (Option (Expr × Option Expr)) := do
  let target := (← instantiateMVars target).consumeMData
  if let some #[_, _, _, source, reached] := argumentsOf? target ``LoopReaches 5 then
    return some (source, some reached)
  if let some #[_, _, _, _, source] := argumentsOf? target ``LoopTerminates 5 then
    return some (source, none)
  if let some #[_, _, _, _, _, source] := argumentsOf? target `CIL.Safety.LoopUnwinds 6 then
    return some (source, none)
  return none

/-- Whether `target` is a `LoopUnwinds` goal, a path that raises out of the method. -/
def loopUnwinding (target : Lean.Expr) : Bool :=
  target.consumeMData.isAppOfArity `CIL.Safety.LoopUnwinds 6

/-- The rule that takes one fetched step continuing at a pc in a goal of `target`'s kind. -/
def loopNextLemma (target : Lean.Expr) : Lean.Name :=
  if target.consumeMData.isAppOfArity ``LoopReaches 5 then ``loop_reaches_next
  else if loopUnwinding target then `CIL.Safety.loop_unwinds_next
  else ``loop_terminates_next

/-- Instructions an unwinding walk leaves for `cil_loop_unwind` when they do not step: a `throw`,
    and an `endfinally` that raises its recorded exception again. -/
def loopRaisesOut (op : Lean.Name) : Bool :=
  op == ``CIL.Instruction.throw || op == ``CIL.Instruction.endfinally

open Lean Meta in
/-- The literal value of a natural-number expression, reducing definitions such as a cutpoint's
    generated `pc`. -/
def literalNat? (value : Expr) : MetaM (Option Nat) := do
  let value ← instantiateMVars value
  if let some literal ← getNatValue? (← whnf value) then return literal
  if value.hasFVar || value.hasMVar then return none
  (Meta.evalNat (← Meta.reduce value)).run

open Lean Meta in
/-- `term` with each sum of two natural-number literals, such as a stepped pc `17 + 1`, written
    as its literal value; the result is definitionally equal to `term`. -/
def loopLiteralSums (term : Expr) : Expr :=
  term.replace fun part =>
    if let some #[carrier, _, _, _, augend, addend] := argumentsOf? part ``HAdd.hAdd 6 then
      if carrier.isConstOf ``Nat then
        match augend.nat?, addend.nat? with
        | some left, some right => some (mkNatLit (left + right))
        | _, _ => none
      else none
    else none

open Lean Elab Tactic Meta in
/-- Write the main goal's literal sums, such as its pc, as literals (`loopLiteralSums`). -/
def loopLiteralGoal : TacticM Unit := do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let literal := loopLiteralSums target
  unless literal == target do replaceMainGoal [← goal.replaceTargetDefEq literal]

open Lean Meta in
/-- The pc, frame, stack and memory of a loop state up to reduction. -/
def loopStateParts? (state : Expr) : MetaM (Option (Array Expr)) := do
  let state ← whnf (← instantiateMVars state)
  unless state.isAppOfArity ``LoopState.mk 4 do return none
  return some state.getAppArgs

/-- The instruction a loop goal's source state fetches, the proofs of its method and
    instruction lookups, and the step obligation taking it leaves. -/
structure LoopFetched where
  /-- The instruction used to select loop facts. -/
  op : Lean.Expr
  /-- An unlinked call runs its model or faults in the current frame. -/
  unlinkedCall : Bool
  /-- The offset and checked shape equation for a primitive or vector struct field. -/
  valueField : Option (Lean.Expr × Lean.Expr)
  /-- A proof that the program holds the goal's method. -/
  found : Lean.Expr
  /-- A proof of the original instruction lookup at the goal's pc. -/
  instruction : Lean.Expr
  /-- The obligation that `op` steps to a next state. -/
  step : Lean.MVarId

open Lean Elab Tactic Meta in
/-- The instruction a loop goal's source state fetches, with the lookups closed by
    `cil_lookup [facts]`. Fails when they do not close. -/
def loopFetch (facts : Array Term) : TacticM LoopFetched := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let lemma := loopNextLemma target
  let (premises, _, conclusion) ←
    forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels lemma))
  unless ← isDefEq conclusion target do throwError "the goal is not a loop path at a literal state"
  let lookups := premises.size - 4
  let methodLookup ← entryAt "loopFetch" premises lookups
  let instructionLookup ← entryAt "loopFetch" premises (lookups + 1)
  let stepPremise ← entryAt "loopFetch" premises (lookups + 2)
  for proof in [methodLookup, instructionLookup] do
    let .mvar lookup := proof | throwError "loopFetch: expected a lookup premise, but found\
      {indentExpr proof}"
    let remaining ← Tactic.run lookup <| Term.withoutErrToSorry <| withoutRecover <|
      evalTactic (← `(tactic| cil_lookup [$facts,*]))
    unless remaining.isEmpty do throwError "the method or instruction lookup did not close"
  let fetched ← instantiateMVars (← inferType instructionLookup)
  let some (_, _, op) := fetched.eq? | throwError "unexpected instruction lookup"
  let found ← instantiateMVars methodLookup
  let instruction ← instantiateMVars instructionLookup
  let op ← lastArgument "loopFetch" op
  let code? := fetched.find? (·.isAppOfArity ``CIL.Method.code 1)
  let resolvedField : MetaM (Option (Expr × Expr)) := do
    let some code := code? | return none
    let (name, #[field]) := (← whnfR op).getAppFnArgs | pure none
    unless name == ``CIL.Instruction.ldfld || name == ``CIL.Instruction.stfld do return none
    let some (shape, proof) ← fieldShapeKnown? code.appArg! field | pure none
    let_expr CIL.FieldShape.value offset _ _ := shape | pure none
    return some (offset, proof)
  let valueField ← resolvedField
  let .mvar step := stepPremise
    | throwError "loopFetch: expected a step premise, but found{indentExpr stepPremise}"
  let operation := (← whnfR op).getAppFn.constName?.getD Name.anonymous
  let unlinkedCall ← if callsCallee operation then do
      let some (_, action, _) := (← instantiateMVars (← step.getType)).eq? | pure false
      let some #[body, _, pc, _, _, _, _] := argumentsOf? action ``CIL.Safety.step 7 | pure false
      unlinkedPc body pc
    else pure false
  return { op, unlinkedCall, valueField, found, instruction, step }

/-- Instructions that only move values, which no case split decides. -/
def loopMovesOnly : List Lean.Name :=
  [``CIL.Instruction.nop, ``CIL.Instruction.ldarg, ``CIL.Instruction.starg,
    ``CIL.Instruction.ldarga, ``CIL.Instruction.ldloc, ``CIL.Instruction.ldloca,
    ``CIL.Instruction.stloc, ``CIL.Instruction.ldc_i4,
    ``CIL.Instruction.ldc_i8, ``CIL.Instruction.br,
    ``CIL.Instruction.initobj, ``CIL.Instruction.ldflda]

/-- Instructions that read no reference: they compare or compute on scalars, or move a value
    that `loopReadsReferences` shows is a scalar. -/
def loopScalarOnly : List Lean.Name :=
  [``CIL.Instruction.nop, ``CIL.Instruction.ldarg, ``CIL.Instruction.starg,
    ``CIL.Instruction.ldarga, ``CIL.Instruction.ldloc, ``CIL.Instruction.ldloca,
    ``CIL.Instruction.stloc, ``CIL.Instruction.ldc_i4, ``CIL.Instruction.ldc_i8,
    ``CIL.Instruction.br,
    ``CIL.Instruction.div, ``CIL.Instruction.div_un, ``CIL.Instruction.rem,
    ``CIL.Instruction.rem_un, ``CIL.Instruction.add_ovf, ``CIL.Instruction.add_ovf_un,
    ``CIL.Instruction.sub_ovf, ``CIL.Instruction.sub_ovf_un, ``CIL.Instruction.mul_ovf,
    ``CIL.Instruction.mul_ovf_un, ``CIL.Instruction.conv_ovf, ``CIL.Instruction.conv_ovf_un,
    ``CIL.Instruction.conv_u2, ``CIL.Instruction.xor,
    ``CIL.Instruction.pop, ``CIL.Instruction.cgt, ``CIL.Instruction.bgt, ``CIL.Instruction.ble,
    ``CIL.Instruction.ble_un, ``CIL.Instruction.switch, ``CIL.Instruction.brfalse,
    ``CIL.Instruction.brtrue, ``CIL.Instruction.blt_un, ``CIL.Instruction.bge_un,
    ``CIL.Instruction.bgt_un, ``CIL.Instruction.bge, ``CIL.Instruction.blt,
    ``CIL.Instruction.beq, ``CIL.Instruction.bne_un]

open Lean Meta in
/-- Constructor-spine entries of the last local list inspected by a loop walk. Slot expressions
    are reduced afresh in the current context; no context-dependent reduction is retained. -/
structure LoopLocalIndex where
  /-- The exact list expression whose constructor prefix is indexed. -/
  source : Option Expr := none
  /-- The syntactically present slots, in list order. -/
  entries : Array Expr := #[]
  /-- The tail after those slots; a literal nil proves every later position absent. -/
  tail : Option Expr := none
  deriving Inhabited

open Lean Meta in
/-- Read a local slot, indexing an unchanged constructor spine once per walk. A nonconstructor
    tail is reduced in the current context on each access beyond the indexed prefix. -/
def loopLocalAt (locals : Expr) (index : Nat) : StateT LoopLocalIndex MetaM (Option Expr) := do
  let locals ← instantiateMVars locals
  let cached ← get
  let (entries, tail) ← if !locals.hasMVar && cached.source == some locals then
      pure (cached.entries, cached.tail.getD locals)
    else do
      let mut entries := #[]
      let mut tail := locals
      while let some #[_, slot, rest] := argumentsOf? tail.consumeMData ``List.cons 3 do
        entries := entries.push slot
        tail := rest
      if !locals.hasMVar then
        set ({ source := some locals, entries, tail := some tail } : LoopLocalIndex)
      pure (entries, tail)
  if let some slot := entries[index]? then return some slot
  let mut tail := tail
  let mut position := entries.size
  repeat
    let some #[_, slot, rest] := argumentsOf? (← whnf tail) ``List.cons 3 | return none
    if position == index then return some slot
    position := position + 1
    tail := rest
  return none

open Lean Meta in
/-- The frame slot of the home of argument `indexTerm` of `body`, when the body reads it from a
    home. -/
def loopHomeSlot? (body indexTerm : Expr) : MetaM (Option Nat) := do
  let some (slot, _) ← ResolutionFacts.argumentHome? body indexTerm | return none
  literalNat? slot

open Lean Meta in
/-- Whether the step obligation `step` of the fetched `op` can check a reference or span: any
    instruction but `loopScalarOnly`, an argument load or local store of a non-scalar, a load of a
    local that is not a byte home or holds a reference, and the address of a local that is not a
    byte home. A homed argument is loaded, stored and addressed as its home's local. -/
def loopReadsReferences (op : Expr) (step : MVarId) : StateT LoopLocalIndex MetaM Bool := do
  let op ← whnfR op
  let some name := op.getAppFn.constName? | return true
  unless loopScalarOnly.contains name do return true
  let scalar (value : Expr) : MetaM Bool := return (← whnfR value).isAppOf ``Value.scalar
  let some (_, lhs, _) := (← instantiateMVars (← step.getType)).consumeMData.eq? | return true
  let some #[body, _, _, args, frame, stack, _] := argumentsOf? lhs ``step 7 | return true
  let argumentOp := name == ``CIL.Instruction.ldarg || name == ``CIL.Instruction.starg ||
    name == ``CIL.Instruction.ldarga
  let home ← if argumentOp then
      match argument? op 0 with
      | some indexTerm => loopHomeSlot? body indexTerm
      | none => pure none
    else pure none
  if argumentOp && home.isNone then
    -- An argument is checked as it is loaded, so a reference argument's `form` is read; a store
    -- or address of an argument without a home faults.
    unless name == ``CIL.Instruction.ldarg do return true
    let some indexTerm := argument? op 0 | return true
    let some index ← literalNat? indexTerm | return true
    let some access ← ResolutionFacts.argumentAccessProof? body indexTerm | return true
    let some (_, _, access) := (← inferType access).eq? | return true
    unless (← whnfD access).isAppOf ``CIL.ArgumentAccess.value do return true
    let entries ← listEntries args
    let some (_, value) := entries.find? (·.1 == index) | return true
    return !(← scalar value)
  if name == ``CIL.Instruction.stloc || name == ``CIL.Instruction.starg then
    let stack ← whnfR stack
    let some #[_, top, _] := argumentsOf? stack ``List.cons 3 | return true
    return !(← scalar top)
  let loads := name == ``CIL.Instruction.ldloc || name == ``CIL.Instruction.ldarg
  if loads || name == ``CIL.Instruction.ldloca || name == ``CIL.Instruction.ldarga then
    -- Loading a span or reference local checks it, and so does taking a span local's address.
    let mut index := 0
    if let some slot := home then index := slot
    else
      let some indexTerm := argument? op 0 | return true
      let some literal ← literalNat? indexTerm | return true
      index := literal
    let frame ← whnfR frame
    let some #[_, locals, _, _, _] := argumentsOf? frame ``Frame.mk 5 | return true
    let some slot ← loopLocalAt locals index | return true
    let slot ← whnfR slot
    let some #[kind, _] := argumentsOf? slot ``LocalSlot.bytes 2 | return true
    return loads && (← whnfR kind).isConstOf ``CIL.LocalKind.reference
  return false

open Lean Meta in
/-- Whether the store `op` with obligation `step` can step without the frame lemmas: it is not a
    byte home's local store or a struct field store or zeroing, or a hypothesis or one of `known`
    states a store or step at its memory, such as the frame lemmas produce. -/
def loopStoreKnown (op : Expr) (step : MVarId) (known : Array Expr) :
    StateT LoopLocalIndex MetaM Bool :=
    step.withContext do
  let op ← whnfR op
  let some (_, lhs, _) := (← instantiateMVars (← step.getType)).consumeMData.eq? | return true
  let some #[body, _, _, _, frame, _, memory] := argumentsOf? lhs ``CIL.Safety.step 7
    | return true
  let homed := op.isAppOf ``CIL.Instruction.starg
  if op.isAppOf ``CIL.Instruction.stloc || homed then
    -- A span or reference local's store reduces without a fact; a homed argument's store is the
    -- store to its home's local.
    let some indexTerm := argument? op 0 | return true
    let some index ← (if homed then loopHomeSlot? body indexTerm else literalNat? indexTerm)
      | return true
    let frame ← whnfR frame
    let some #[_, locals, _, _, _] := argumentsOf? frame ``Frame.mk 5 | return true
    let some slot ← loopLocalAt locals index | return true
    unless (← whnfR slot).isAppOf ``LocalSlot.bytes do return true
  else unless
      op.isAppOf ``CIL.Instruction.stfld || op.isAppOf ``CIL.Instruction.initobj do
    return true
  let heads := [``storeLocal, ``storeValue, ``CIL.Safety.step]
  let states (type : Expr) : Bool := (type.find? fun part =>
    heads.any part.isAppOf && part.getAppArgs.contains memory).isSome
  if known.any states then return true
  (← getLCtx).anyM fun declaration => do
    if declaration.isImplementationDetail then return false
    return states (← instantiateMVars declaration.type)

/-- The groups of `facts` the instruction `op` reads besides its core: a return reads them all,
    since its postcondition may speak of anything the loop proved, and the reference facts only
    an instruction that `references` says can check a reference or span. -/
def LoopFacts.readBy (facts : LoopFacts) (op : Lean.Name) (references valueField : Bool) :
    Array (Array Lean.Syntax.Term) :=
  if op == ``CIL.Instruction.ret then
    #[facts.addresses, facts.fields, facts.cases, facts.references] else
  #[if op == ``CIL.Instruction.ldloca || op == ``CIL.Instruction.ldarga then facts.addresses
      else #[],
    if op == ``CIL.Instruction.ldfld && valueField then facts.fields else #[],
    if loopMovesOnly.contains op then #[] else facts.cases,
    if references then facts.references else #[]]

/-- A hint naming the fact a stuck step needs, from the residual of that step. -/
def loopMissingHint (residual : Array Lean.Expr) : Lean.MetaM Lean.MessageData :=
  return missingFactHint residual

open Lean Elab Tactic Meta in
/-- Fail, as `tactic`, naming why the loop goal cannot be stepped: an undecided branch, an
    instruction that cannot be fetched, a call into a callee, a call with neither a link nor a
    model, or the residual of the step at its pc, which for a call or construction without a link
    is the step of its runtime model. Returns
    instead when `stops` accepts the fetched opcode, as a call or return a later tactic takes. -/
def loopStuck (tactic : String) (facts prepared : Array Term)
    (stops : Lean.Name → Bool) : TacticM Unit := withMainContext do
  let saved ← saveState
  let some (source, _) ← loopGoalStates (← getMainTarget)
    | throwError "{tactic}: expected a `LoopReaches`, `LoopTerminates` or `LoopUnwinds` goal\
        {← obligationNote}"
  let some #[pc, _, _, memory] ← loopStateParts? source
    | throwError "{tactic}: the source state does not reduce to a literal state:\
        {indentExpr (loopLiteralSums source)}"
  let some position ← literalNat? pc
    | throwError "{tactic}: the pc is not a literal, so a branch was not decided; supply a fact \
        deciding its condition. The pc is{indentExpr pc}"
  let fetched ← try loopFetch facts catch error =>
    saved.restore
    throwError "{tactic}: cannot fetch the instruction at pc {position}: {error.toMessageData}"
  let op := fetched.op
  let opName := ((← whnfR op).getAppFn.constName?).getD Name.anonymous
  let frameStore := opName != ``CIL.Instruction.stfld || fetched.valueField.isSome
  if !fetched.unlinkedCall && frameStore && stops opName then saved.restore; return
  -- A call without a link runs its model in this method, so its step is shown like any other.
  let modelled ← if opName == ``CIL.Instruction.call || opName == ``CIL.Instruction.newobj then
      modelledCallStep? fetched.step
    else pure none
  if modelled.isNone && (← unmodelledCall fetched.step) then
    saved.restore
    throwError "{tactic}: pc {position} ({op}) has neither a link nor a runtime model, so no step \
      crosses it"
  let stepGoal := modelled.getD fetched.step
  if !fetched.unlinkedCall && callsCallee opName then
    saved.restore
    throwError "{tactic}: pc {position} is a call ({op}); cross it with `cil_loop_call` and the \
      callee's contract"
  let obligation := loopLiteralSums (← instantiateMVars (← stepGoal.getType))
  -- The step rewritten as far as its equations and the facts go shows the term left unproved.
  let residual ← stepResidual stepGoal prepared
  saved.restore
  let shown := match residual with
    | some goals => MessageData.joinSep (goals.toList.map (m!"{loopLiteralSums ·}")) "\n"
    | none => m!"no step equation or fact rewrites it"
  let hint ← loopMissingHint (residual.getD #[obligation])
  -- Unassigned parts print as `?_`, so the text does not depend on metavariable numbering.
  withOptions (pp.mvars.set · false) do
    throwError "{tactic}: cannot step pc {position} ({op}) at memory{indentExpr memory}\n\
      The step is{indentExpr obligation}\n\
      With the step equations and facts it reduces to{indentD shown}\n\
      Supply {hint}."

open Lean Elab Tactic Meta in
/-- Fail, as `tactic`, for a `LoopReaches` goal that has stepped back to its target's pc in
    another state, naming each differing part instead of stepping past the cutpoint. -/
def loopTargetMismatch (tactic : String) (position : Nat) (source target : Expr) :
    TacticM Unit := withMainContext do
  let some reached ← loopStateParts? source | return
  let some expected ← loopStateParts? target | return
  let names := #["pc", "frame", "stack", "memory"]
  let mut differing : MessageData := m!""
  for (name, reachedPart, expectedPart) in names.zip (reached.zip expected) do
    unless ← withNewMCtxDepth (isDefEq reachedPart expectedPart) do
      differing := differing ++ m!"\n{name}: reached\
        {indentExpr (loopLiteralSums reachedPart)}\n\
        but the target has{indentExpr (loopLiteralSums expectedPart)}"
  throwError "{tactic}: target state not matched at pc {position}:{differing}\nState a fact in \
    the reached form, or state the target in it."

open Lean Elab Tactic Meta in
/-- Whether a loop goal mentions a list operation that `loopStackLemmas` puts in literal form. -/
def loopMentionsStackOperations : TacticM Bool := withMainContext do
  let operations := [``List.drop, ``List.take, ``List.reverse, ``HAppend.hAppend]
  -- Once the walk uses the record, the terms below which none occurs are remembered, so a long
  -- walk reads only the terms each step produced.
  if (← usableNormalNodes).isNone then
    return ((← instantiateMVars (← getMainTarget)).find? fun term =>
      term.constName?.any operations.contains).isSome
  let name := "loopMentionsStackOperations"
  let known ← normalNodesFor name
  let (found, (_, clean)) := (cleanWalk (·.constName?.any operations.contains) known
    (← instantiateMVars (← getMainTarget))).run ({}, #[])
  recordNormalNodes name clean
  return found

open Lean Elab Tactic Meta in
/-- Step a loop goal through fetched instructions with the `facts` as `mode` directs, failing
    through `loopStuck` or `loopTargetMismatch` where it cannot go on. Each instruction steps with
    `prepared`, the normalised core, and the groups about it, each normalised once when first
    read. A resumed walk stops at its target pc once a step is taken, which `stepped` says
    happened before this call; any walk but `.reach` also stops at a struct store or zeroing no
    fact steps. A finishing walk takes its return through `finishReturn`, given the fetched
    return and the facts it reads, or else leaves a return the facts do not close as the goal.
    Returns the opcode the walk stopped at before stepping it, if any. -/
private def loopStepsRun (tactic : String) (mode : LoopStepping) (facts : LoopFacts)
    (prepared : Array Term) (stepped : Bool)
    (finishReturn : Option (LoopFetched → Array Term → TacticM Unit)) :
    TacticM (Option Lean.Name) := do
  let stackLemmas : Array Term := loopStackLemmas.map fun name => mkIdent (`_root_ ++ name)
  let core := facts.core
  let withStack := core ++ stackLemmas
  let rewrite ← `(tactic| cil_simp_only [$[$core:term],*])
  let rewriteStack ← `(tactic| cil_simp_only [$[$withStack:term],*])
  let close ← `(tactic| exact CIL.Safety.loop_reaches_refl)
  -- Each group of `LoopFacts.readBy`, once normalised.
  let mut normalised : Array (Option (Array Term)) := #[none, none, none, none]
  let groupBases := #[`homeForm, `fieldRead, `caseSplit, `callerFact]
  let attempt (step : Syntax) : TacticM Bool := do
    let saved ← saveState
    -- Without recovery a failed alternative throws instead of logging an error and admitting.
    try Term.withoutErrToSorry <| withoutRecover <| evalTactic step; return true
    catch _ => saved.restore; return false
  let reachedPc : TacticM (Option (Nat × Expr × Expr)) := withMainContext do
    let some (source, some target) ← loopGoalStates (← getMainTarget) | return none
    let some #[pc, _, _, _] ← loopStateParts? source | return none
    let some #[targetPc, _, _, _] ← loopStateParts? target | return none
    let some position ← literalNat? pc | return none
    unless (← literalNat? targetPc) == some position do return none
    return some (position, source, target)
  let currentPc : TacticM (Option Nat) := withMainContext do
    let some (source, _) ← loopGoalStates (← getMainTarget) | return none
    let some #[pc, _, _, _] ← loopStateParts? source | return none
    literalNat? pc
  let stops : Lean.Name → Bool := match mode with
    | .reach => fun _ => false
    | .finish => (· == ``CIL.Instruction.ret)
    | .advance => fun op => callsCallee op || op == ``CIL.Instruction.ret
    | .resume _ => fun op =>
      op == ``CIL.Instruction.stfld || op == ``CIL.Instruction.initobj
  let unwinding ← withMainContext do return loopUnwinding (← instantiateMVars (← getMainTarget))
  -- A struct store no fact steps ends any walk but `.reach`, for the frame lemmas to take, and a
  -- raise that is no step ends an unwinding walk.
  let yields : Lean.Name → Bool := fun op => stops op || (mode != .reach &&
    (op == ``CIL.Instruction.stfld || op == ``CIL.Instruction.initobj ||
      op == ``CIL.Instruction.stloc || op == ``CIL.Instruction.starg ||
      (unwinding && loopRaisesOut op)))
  let mut taken := 0
  let mut localIndex : LoopLocalIndex := {}
  repeat
    if (← getGoals).isEmpty then return none
    let rewriting := if ← withNormalNodes prepared loopMentionsStackOperations then rewriteStack
      else rewrite
    let rewrote ← withNormalNodes prepared do
      let saved ← saveState
      -- As for `attempt`: a fact that is no simp lemma fails the rewrite quietly instead of
      -- logging an error and admitting.
      try Term.withoutErrToSorry <| withoutRecover <| cilSimpProgress rewriting
      catch _ => saved.restore; pure false
    if rewrote then continue
    if let .resume target := mode then
      if taken > 0 || stepped then
        if (← currentPc) == some target then return none
    if mode == .reach then
      if ← attempt close then return none
      if taken > 0 then
        if let some (position, source, target) ← reachedPc then
          loopTargetMismatch tactic position source target
    -- Fetching unifies the goal with a step lemma; only its closed lookup proofs are kept.
    -- The fetch runs on the record of the facts, so its lookups read the equation hypotheses the
    -- record holds; the restore inside the step undoes the fetch and keeps the record.
    let fetched? ← withNormalNodes prepared do
      let saved ← saveState
      let fetched? ← observing? do
        let fetched ← loopFetch core
        let stores := [``CIL.Instruction.stloc, ``CIL.Instruction.starg,
          ``CIL.Instruction.stfld, ``CIL.Instruction.initobj]
        let frameStore := !(← whnfR fetched.op).isAppOf ``CIL.Instruction.stfld || fetched.valueField.isSome
        let classify : StateT LoopLocalIndex MetaM (Bool × Bool) := do
          let unknownStore ← if frameStore && stores.any (← whnfR fetched.op).isAppOf then
              pure !(← loopStoreKnown fetched.op fetched.step facts.known)
            else pure false
          return (← loopReadsReferences fetched.op fetched.step, unknownStore)
        let ((references, unknownStore), indexed) ← classify.run localIndex
        return (fetched, references, unknownStore, indexed)
      saved.restore
      pure fetched?
    let some (fetched, references, unknownStore, indexed) := fetched?
      | loopStuck tactic facts.all prepared stops; return none
    localIndex := indexed
    let op := ((← whnfR fetched.op).getAppFn.constName?).getD Name.anonymous
    let finishing := mode == .finish && op == ``CIL.Instruction.ret
    -- A call or return ends an advance before any step; a resumed walk tries the store first,
    -- since a store fact the frame lemmas just produced may step it.
    let resuming := match mode with | .resume _ => true | _ => false
    let frameStore := op != ``CIL.Instruction.stfld || fetched.valueField.isSome
    if !fetched.unlinkedCall && frameStore && stops op && !finishing && !resuming then return some op
    -- A store no fact states steps only through the frame lemmas.
    if mode != .reach && unknownStore then return some op
    -- The groups this instruction reads, normalised in the goal the first time one is read.
    let mut reading := prepared
    let read := facts.readBy op references fetched.valueField.isSome
    for h : index in [:read.size] do
      if read[index].isEmpty then continue
      let cached ← entryAt tactic normalised index
      let base ← entryAt tactic groupBases index
      let ready ← match cached with
        | some ready => pure ready
        | none => do
          let asserted ← assertLoopFacts base read[index] facts.known
          normaliseStepFacts (← `(Lean.Parser.Tactic.optConfig|)) asserted
      normalised := normalised.set! index (some ready)
      reading := reading ++ ready
    let found ← Term.exprToSyntax fetched.found
    let instruction ← Term.exprToSyntax fetched.instruction
    if finishing then
      if let some take := finishReturn then take fetched reading; return none
      let finish ← `(tactic| (
          apply CIL.Safety.loop_terminates_return $found $instruction
          · cil_checked_step_normalized [$[$reading:term],*]
          · rfl
          · first
            | simp [$[$reading:term],*]; done
            -- Frame cleanup only after the facts fail, since unfolding `leaveFrame` first
            -- would hide it from a supplied fact about the exited frame's memory.
            | simp [CIL.Safety.leaveFrame, CIL.NarrowKind.extend, $[$reading:term],*]))
      if ← attempt finish then continue
      -- A return whose results or postcondition the facts do not prove is left as the goal.
      return some op
    let next ← match mode with
      | .reach => `(tactic| (
          apply CIL.Safety.loop_reaches_next $found $instruction
          · cil_checked_step_normalized [$[$reading:term],*]))
      | _ =>
        if unwinding then `(tactic| (
          apply $(mkIdent `CIL.Safety.loop_unwinds_next) $found $instruction
          · cil_checked_step_normalized [$[$reading:term],*]))
        else `(tactic| (
          apply CIL.Safety.loop_terminates_next $found $instruction
          · cil_checked_step_normalized [$[$reading:term],*]))
    if ← withNormalNodes reading (attempt next) then
      taken := taken + 1
      continue
    if !fetched.unlinkedCall && frameStore && yields op then return some op
    -- An unwinding walk hands back an instruction it cannot step, which may fault.
    if unwinding && !fetched.unlinkedCall then return some op
    loopStuck tactic facts.all reading yields
    return none
  return none

open Lean Elab Tactic Meta in
/-- `loopStepsRun` on the record of normal-form nodes of this walk, so that the whole-goal
    rewrite and the step simplifications leave alone what earlier steps visited and left
    unchanged. -/
def loopSteps (tactic : String) (mode : LoopStepping) (facts : LoopFacts) (prepared : Array Term)
    (stepped : Bool := false)
    (finishReturn : Option (LoopFetched → Array Term → TacticM Unit) := none) :
    TacticM (Option Lean.Name) :=
  withNormalRun (loopStepsRun tactic mode facts prepared stepped finishReturn)

/-- Compose actual fetched instructions until the requested invariant state.
    Fuel is inferred from the path, including NOPs and unconditional branches. The facts are
    the optional list and those `gatherLoopFacts` finds. Fails naming the pc, the instruction
    and the residual step where a step cannot be taken, and the differing parts where the path
    returns to the target's pc in another state. -/
syntax "cil_loop_steps" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| cil_loop_steps $[[$facts:term,*]]?) => do
    let facts ← gatherLoopFactGroups (facts.map (·.getElems) |>.getD #[])
    let prepared ← normaliseStepFacts (← `(Lean.Parser.Tactic.optConfig|))
      (#[← `(CIL.truth)] ++ facts.core)
    discard <| loopSteps "cil_loop_steps" .reach facts prepared

end CIL.Safety
