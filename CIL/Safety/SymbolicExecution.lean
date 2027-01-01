import Lean.Elab.Tactic.Conv.Basic
import Lean.Elab.Tactic.RCases
import Lean.Meta.Tactic.Rewrite
import CIL.SymbolicExecution
import CIL.StepEquations
import CIL.Safety.Equations
import CIL.Safety.StepComposition
import CIL.Safety.ValueSteps
import CIL.Safety.FinallySteps
import CIL.Safety.MemorySteps
import CIL.Safety.ObjectSteps
import CIL.Safety.StringSteps
import CIL.Safety.InstructionSteps
import CIL.Safety.CallComposition
import CIL.Safety.CodeAt
import CIL.Safety.CheckedSide
import CIL.Safety.CheckedMemoryFacts
import CIL.Safety.AggregateMemorySteps
import CIL.Safety.LoopFacts
import CIL.TermAccess
import CIL.Safety.NormalNodes
import CIL.Safety.ActivationMemory
import CIL.Safety.StaticReferences

/-!
# Checked symbolic execution

The stepping tactics for the checked interpreter. `cil_checked_steps [facts]` proves an
`invoke` or `run` goal about a method by fetching each instruction, closing its lookup with
`cil_lookup`, rewriting the step with the `@[cil_step]` equations and the facts, and composing
steps through `run_next`, `run_return` and `run_call_of_invoke`, or `run_fault` toward a stated
fault. Facts are normalised once, at entry, to the form stepping leaves goals in. The contract
and loop tactics, the automation tests and downstream proofs all build on these;
`docs/PROOFS.md` describes their use.
-/

namespace CIL.Safety

attribute [cil_checked low] checkedValue_enterActivation form_enterActivation
  formValue_enterActivation
  formObject_enterActivation add_enterActivation objectFieldAddress_enterActivation
  arrayElement_enterActivation loadArraySlot_enterActivation loadSlot_enterActivation
  referenceArrayOf_enterActivation referenceArraySlot_enterActivation runtimeTypeOf_enterActivation
  ArrayView.validate_enterActivation
  SpanView.validate_enterActivation SpanView.slice_enterActivation SpanView.element_enterActivation
  access_enterActivation read_enterActivation
  loadValue_enterActivation readSnapshot_enterActivation

open Lean Elab Tactic Conv in
/-- Replaces the focused term by its full reduction; stepping applies it to the goal's fuel. -/
elab "cil_reduce_fuel" : conv => do
  changeLhs (← Meta.reduce (← getLhs))

open Lean Elab Tactic Conv in
/-- Replaces the focused closed natural number by its literal. A call's continuation resumes at
    `pc + 1`; without it the pc grows by one addition per call, and so does every lookup. -/
elab "cil_literal_nat" : conv => do
  let lhs ← instantiateMVars (← getLhs)
  if lhs.hasFVar || lhs.hasMVar then return
  let some value ← (Meta.evalNat lhs).run | return
  changeLhs (mkNatLit value)

open Lean Elab Tactic in
/-- Runs `candidate` so that a failed candidate proof fails and can backtrack, rather than be
    recovered as an admitted term. Only the candidate's own errors count, so an earlier failed
    tactic cannot reject it. -/
def strictCandidate {α : Type} (candidate : TacticM α) : TacticM α :=
  Meta.withAssignableSyntheticOpaque <| Term.withoutErrToSorry <| withoutRecover do
    let errors := fun (log : MessageLog) =>
      log.reportedPlusUnreported.foldl
        (fun count m => if m.severity matches .error then count + 1 else count) 0
    let earlier := errors (← Core.getMessageLog)
    let result ← candidate
    if errors (← Core.getMessageLog) > earlier then throwError "Checked step candidate failed"
    return result

open Lean Elab Tactic in
/-- Runs `tactic` as a `strictCandidate`, so that it fails where it would log an error. -/
elab "cil_strict " tactic:tactic : tactic => strictCandidate (evalTactic tactic)

open Lean Elab Tactic in
/-- `term` with each `by` block replaced by a named hole, and the blocks in order of
    appearance. -/
private partial def holesForByBlocks (term : Syntax) :
    StateT (Array (Name × Syntax)) TacticM Syntax := do
  if term.isOfKind ``Lean.Parser.Term.byTactic then
    -- A named hole refers to an existing hole of that name, so each block's name is fresh.
    let name := Name.mkSimple s!"cilBlock{← mkFreshId}"
    modify (·.push (name, term[1]))
    return (← `(term| ?$(mkIdent name))).raw
  match term with
  | .node info kind arguments => return .node info kind (← arguments.mapM holesForByBlocks)
  | other => return other

open Lean Elab Tactic Meta in
/-- Elaborates `term` against `expectedType?` and runs each `by` block of it as a tactic on its
    own goal after the rest elaborates. A `by` block inside a term makes Lean rebuild the whole
    local context before it runs, so its cost grows with the hypotheses in scope; a goal does
    not. Returns the proof and the goals left, which are the holes `?_` and `?name` of `term`;
    any other unassigned hole is an error, as in `refine`. -/
def elabTermRunningBlocks (term : Syntax) (expectedType? : Option Expr) :
    TacticM (Expr × List MVarId) := do
  let (replaced, blocks) ← (holesForByBlocks term).run #[]
  let holeCount := Id.run do
    let mut count := 0
    let mut pending := #[replaced]
    while let some next := pending.back? do
      pending := pending.pop
      -- A hole that refers to an existing metavariable has a hygienic name and is no new goal.
      if next.isOfKind ``Lean.Parser.Term.syntheticHole &&
          !(next[1].isIdent && next[1].getId.hasMacroScopes) then count := count + 1
      pending := pending ++ next.getArgs
    return count
  let (proof, holes) ← elabTermWithHoles replaced expectedType? `refine
    (allowNaturalHoles := true)
  for (name, tactics) in blocks do
    let some hole ← holes.findM? fun hole => return (← hole.getTag) == name
      | throwError "a `by` block was not elaborated: {name}"
    let unsolved ← Tactic.run hole (evalTactic tactics)
    unless unsolved.isEmpty do
      throwError "a `by` block left goals{goalsToMessageData unsolved}"
  let pending ← holes.filterM fun hole => return !(← hole.isAssigned)
  unless pending.length == holeCount - blocks.size do
    throwError "expected {holeCount - blocks.size} goals, found{goalsToMessageData pending}"
  return (proof, pending)

open Lean Elab Tactic Meta in
/-- `refine term`, with each `by` block of `term` run as a tactic on its own goal
    (`elabTermRunningBlocks`). -/
elab "cil_refine_by " term:term : tactic => withMainContext do
  let (proof, pending) ← elabTermRunningBlocks term.raw (← getMainTarget)
  (← getMainGoal).assign (← instantiateMVars proof)
  replaceMainGoal pending

open Lean Elab Tactic Meta in
/-- `have name := term`, with each `by` block of `term` run as a tactic on its own goal
    (`elabTermRunningBlocks`). -/
elab "cil_have_by " name:ident " := " term:term : tactic => withMainContext do
  let (proof, pending) ← elabTermRunningBlocks term.raw none
  unless pending.isEmpty do throwError "cil_have_by: the term leaves goals"
  let proof ← instantiateMVars proof
  let type ← instantiateMVars (← inferType proof)
  replaceMainGoal [(← addFact (← getMainGoal) name.getId type proof).2]

open Lean Elab Tactic Meta in
/-- `have name : type := by steps`, with the steps run as a tactic on a goal of their own. -/
elab "cil_have_proved " name:ident " : " type:term " := " "by " steps:tacticSeq : tactic =>
    withMainContext do
  let statement ← Term.withSynthesize <| Term.elabType type
  let hole ← mkFreshExprSyntheticOpaqueMVar statement
  let unsolved ← Tactic.run hole.mvarId! (evalTactic steps)
  unless unsolved.isEmpty do
    throwError "cil_have_proved: the proof left goals{goalsToMessageData unsolved}"
  replaceMainGoal [(← addFact (← getMainGoal) name.getId statement (← instantiateMVars hole)).2]

/-- The projections of a method contract that stepping unfolds in a goal: its argument and
    result encodings, precondition, footprint and postcondition. -/
def contractProjections : List Lean.Name :=
  [`CIL.Safety.MethodContract.args, `CIL.Safety.MethodContract.results,
    `CIL.Safety.MethodContract.pre, `CIL.Safety.MethodContract.footprint,
    `CIL.Safety.MethodContract.post]

open Lean Meta in
open Lean Meta in
/-- Unfold helper definitions returning a `List Value` (such as a factored `args` helper) until
    a list constructor or irreducible head is reached. -/
private partial def expandArgsWrapper (term : Expr) : MetaM Expr := do
  let term := term.consumeMData
  if let some name := term.getAppFn.constName? then
    if ![``List.cons, ``List.nil].contains name then
      let ty ← inferType term
      if ty.isAppOf ``List then
        if let some (.defnInfo _) := (← getEnv).find? name then
          if let some unfolded ← unfoldDefinition? term then
            return ← expandArgsWrapper (← whnfCore unfolded.headBeta)
  return term

open Lean Meta in
/-- `term` with each projection of a defined contract replaced by what the contract's
    definition states for its arguments. A contract that is a variable, as in a rule stated for
    every contract, is left folded, and so is `Returns`, which a proof may restate. When `onlyPre`
    is `true`, only `MethodContract.pre` (and its kernel projection) is unfolded. -/
def unfoldContractProjections (term : Expr) (onlyPre : Bool := false) : MetaM Expr := do
  let named (e : Expr) : Bool :=
    match e.consumeMData.getAppFn.consumeMData with
    | .const nm _ =>
      if onlyPre then nm == `CIL.Safety.MethodContract.pre
      else contractProjections.contains nm
    | .proj `CIL.Safety.MethodContract idx _ =>
      if onlyPre then idx == 2 else idx < 5
    | _ => false
  -- Most goals name no contract, and are returned without being rebuilt.
  if (term.find? named).isNone then return term
  Meta.transform term (pre := fun e => do
    unless named e do return .continue
    let ec := e.consumeMData
    let fn := ec.getAppFn.consumeMData
    let arguments := ec.getAppArgs
    let (contract, fieldOffset, trailingArgs, isArgsProj) ← match fn with
      | .const projection _ => do
        let some contract := arguments[2]? | return .continue
        let some info ← getProjectionFnInfo? projection | return .continue
        pure (contract, info.numParams + info.i, arguments.extract 3 arguments.size,
          projection == `CIL.Safety.MethodContract.args)
      | .proj `CIL.Safety.MethodContract idx structExpr =>
        -- `MethodContract.mk` takes 2 type parameters (`Input`, `Output`) before its 5 fields.
        pure (structExpr, 2 + idx, arguments, idx == 0)
      | _ => return .continue
    let defined := (← whnf contract).consumeMData
    unless defined.isAppOf `CIL.Safety.MethodContract.mk do return .continue
    let some field := defined.getAppArgs[fieldOffset]? | return .continue
    let applied ← whnfCore (mkAppN field trailingArgs).headBeta
    let result ← if isArgsProj then
        expandArgsWrapper applied
      else pure applied
    if (result.find? named).isNone then
      return .done result
    return .visit result)

open Lean in
/-- Whether the active execution in a contract goal calls `invoke`. -/
partial def activeInvokeGoal (target : Expr) : Bool :=
  let e := target.consumeMData
  if e.isAppOfArity ``CIL.Safety.invoke 5 then true
  else if e.isAppOfArity `CIL.Safety.WP 3 then activeInvokeGoal (e.getArg! 1)
  else if e.isAppOfArity `CIL.Safety.Execution 1 then activeInvokeGoal (e.getArg! 0)
  else if e.isAppOfArity ``Exists 2 then activeInvokeGoal (e.getArg! 1)
  else if e.isAppOfArity ``And 2 then activeInvokeGoal (e.getArg! 0)
  else if let some (_, lhs, _) := e.eq? then activeInvokeGoal lhs
  else if let .lam _ _ body _ := e then activeInvokeGoal body
  else false

open Lean Elab Tactic Meta in
/-- State the goal with the projections of each defined contract unfolded, as
    `unfoldContractProjections` gives them, and on `invoke` goals unfold `MethodContract.pre` on
    non-`let` local hypotheses so entry and step tactics see `ValidCall` and other preconditions
    directly without unfolding callee preconditions accumulated on `run` goals. -/
elab "cil_unfold_contracts" : tactic => withMainContext do
  let initGoal ← getMainGoal
  let mut goal := initGoal
  let target ← instantiateMVars (← goal.getType)
  let unfolded ← unfoldContractProjections target
  if unfolded != target then
    goal ← goal.replaceTargetDefEq unfolded
  if activeInvokeGoal target then
    let hasPre (e : Expr) : Bool :=
      match e.getAppFn with
      | .const nm _ => nm == `CIL.Safety.MethodContract.pre
      | .proj `CIL.Safety.MethodContract idx _ => idx == 2
      | _ => false
    let lctx ← goal.withContext getLCtx
    for decl in lctx do
      if decl.isImplementationDetail || decl.isLet then continue
      if !decl.type.hasExprMVar && (decl.type.find? hasPre).isNone then continue
      let (declTy, unfoldedTy) ← goal.withContext do
        let ty ← if decl.type.hasExprMVar then instantiateMVars decl.type else pure decl.type
        if (ty.find? hasPre).isNone then return (ty, ty)
        return (ty, ← unfoldContractProjections ty (onlyPre := true))
      if unfoldedTy != declTy then
        goal ← goal.replaceLocalDeclDefEq decl.fvarId unfoldedTy
  if goal != initGoal then
    replaceMainGoal [goal]

open Lean Elab Tactic Meta in
/-- State the goal with `leaveFrame frame memory` as `memory` wherever `frame` is a literal
    frame that owns no allocation; nothing else in the goal changes. -/
elab "cil_frame_exit" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let leaves (e : Expr) : Bool := e.isAppOfArity `CIL.Safety.leaveFrame 2
  if (target.find? leaves).isNone then return
  let exited ← Meta.transform target (pre := fun e => do
    unless leaves e do return .continue
    let #[frame, memory] := e.getAppArgs | return .continue
    let frame ← whnfR frame
    let some #[_, _, owned, _, _] := argumentsOf? frame `CIL.Safety.Frame.mk 5
      | return .continue
    unless (← whnfR owned).isAppOfArity ``List.nil 1 do return .continue
    return .visit memory)
  unless exited == target do replaceMainGoal [← goal.replaceTargetDefEq exited]

open Lean in
/-- Normalize trivial `List.append`/`++` and `List.map _ []` expressions inside `Frame.mk`
    `locals` and `owned` fields. -/
private partial def simplifyFrameListExpr (e : Expr) : Expr :=
  let ec := e.consumeMData
  if let some #[α, β, γ, inst, l, r] := argumentsOf? ec ``HAppend.hAppend 6 then
    let l' := simplifyFrameListExpr l
    let r' := simplifyFrameListExpr r
    if l'.isAppOfArity ``List.nil 1 then r'
    else if let some #[elemTy, hd, tl] := argumentsOf? l' ``List.cons 3 then
      let u := match l'.getAppFn with | .const _ [u0] => u0 | _ => Level.zero
      mkApp3 (mkConst ``List.cons [u]) elemTy hd
        (simplifyFrameListExpr (mkAppN ec.getAppFn #[α, β, γ, inst, tl, r']))
    else if l' == l && r' == r then e
    else mkAppN ec.getAppFn #[α, β, γ, inst, l', r']
  else if let some #[elemTy, l, r] := argumentsOf? ec ``List.append 3 then
    let l' := simplifyFrameListExpr l
    let r' := simplifyFrameListExpr r
    if l'.isAppOfArity ``List.nil 1 then r'
    else if let some #[cTy, hd, tl] := argumentsOf? l' ``List.cons 3 then
      let u := match l'.getAppFn with | .const _ [u0] => u0 | _ => Level.zero
      mkApp3 (mkConst ``List.cons [u]) cTy hd
        (simplifyFrameListExpr (mkApp3 ec.getAppFn elemTy tl r'))
    else if l' == l && r' == r then e
    else mkApp3 ec.getAppFn elemTy l' r'
  else if let some #[_, β, _, xs] := argumentsOf? ec ``List.map 4 then
    let xs' := simplifyFrameListExpr xs
    if xs'.isAppOfArity ``List.nil 1 then
      let u := match ec.getAppFn with | .const _ [_, u2] => u2 | _ => Level.zero
      mkApp (mkConst ``List.nil [u]) β
    else e
  else if let some #[elemTy, hd, tl] := argumentsOf? ec ``List.cons 3 then
    let tl' := simplifyFrameListExpr tl
    if tl' == tl then e
    else mkApp3 ec.getAppFn elemTy hd tl'
  else e

open Lean Elab Tactic Meta in
/-- Normalize trivial `List.append`/`++` and `List.map _ []` expressions inside `Frame.mk`
    `locals` and `owned` fields by definitional equality (e.g. rewriting
    `[] ++ List.map Prod.snd []` to `[]` immediately at entry). -/
elab "cil_normalize_frame" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let hasFrameListRedex (e : Expr) : Bool :=
    if let some #[_, locals, owned, _, _] := argumentsOf? e.consumeMData ``Frame.mk 5 then
      let check (x : Expr) : Bool :=
        (x.find? fun s =>
          s.isConstOf ``HAppend.hAppend || s.isConstOf ``List.append ||
          s.isConstOf ``List.map).isSome
      check locals || check owned
    else false
  if (target.find? hasFrameListRedex).isNone then return
  let normalized ← Meta.transform target (pre := fun e => do
    if let some #[act, locals, owned, sb, res] := argumentsOf? e.consumeMData ``Frame.mk 5 then
      let locals' := simplifyFrameListExpr locals
      let owned' := simplifyFrameListExpr owned
      if locals' != locals || owned' != owned then
        return .done (mkApp5 (mkConst ``Frame.mk) act locals' owned' sb res)
    return .continue)
  unless normalized == target do
    replaceMainGoal [← goal.replaceTargetDefEq normalized]

open Lean Elab Tactic Meta in
/-- Open an existential execution budget. Invocation uses the program's execution bound;
    a `run` uses the remaining code of a body identified by a lookup hypothesis. Every
    checked proof must establish that the candidate suffices. A stated fuel term stays fixed. -/
elab "cil_supply_fuel" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  unless target.isAppOfArity ``Exists 2 do return
  let some (.lam _ _ body _) := lastArgument? target | return
  let some (_, invocation, _) := body.consumeMData.eq? | return
  if let some #[program, .bvar 0, method, pc, _, _, _, _] :=
      argumentsOf? invocation `CIL.Safety.run 8 then
    if program.hasLooseBVars || method.hasLooseBVars || pc.hasLooseBVars then return
    let programTerm ← Term.exprToSyntax program
    let methodTerm ← Term.exprToSyntax method
    let lookup ← Term.elabTerm (← `(term| $programTerm[$methodTerm]?)) none
    for declaration in ← getLCtx do
      let some (_, found, result) := declaration.type.consumeMData.eq? | continue
      let some #[_, definition] := argumentsOf? result ``Option.some 2 | continue
      unless ← withNewMCtxDepth <| isDefEq lookup found do continue
      for placement in ← getLCtx do
        let placed := placement.type.consumeMData
        let some #[placedBody, start, code] := argumentsOf? placed ``CodeAt 3 | continue
        unless ← withNewMCtxDepth <| isDefEq placedBody definition do continue
        unless ← withNewMCtxDepth <| isDefEq start pc do continue
        let segment ← Term.exprToSyntax code
        evalTactic (← `(tactic| refine ⟨(List.length $segment) + 1, ?_⟩))
        return
      let methodBody ← Term.exprToSyntax definition
      let position ← Term.exprToSyntax pc
      evalTactic (← `(tactic| refine ⟨(CIL.Method.code $methodBody).length - $position + 1, ?_⟩))
      return
    return
  let some #[program, fuel, method, _, _] := argumentsOf? invocation `CIL.Safety.invoke 5
    | return
  unless fuel == .bvar 0 && !program.hasLooseBVars && !method.hasLooseBVars do return
  let bound := mkApp2 (mkConst ``CIL.executionBound) program method
  let witness ← Term.exprToSyntax bound
  evalTactic (← `(tactic| refine ⟨$witness, ?_⟩))

/-- `cil_fact_simp (config) [lemmas] [facts]` runs `simp (config) [lemmas, facts]`, adding each
    local fact normalised by the default simp set and the non-local facts. -/
syntax "cil_fact_simp" Lean.Parser.Tactic.optConfig " [" term,* "]" " [" term,* "]" : tactic

-- `trace.CIL.factNormalize` names each local fact that `normaliseStepFacts` normalises.
initialize Lean.registerTraceClass `CIL.factNormalize

open Lean in
/-- The width and value of a numeral used as the right mask of a bitwise AND. -/
private def numeralMask? (term : Expr) : Option (Expr × Nat) := do
  guard (term.isAppOfArity ``HAnd.hAnd 6)
  let mask ← lastArgument? term
  let #[_, .lit (.natVal value), inst] ← argumentsOf? mask ``OfNat.ofNat 3 | none
  let #[width, _] ← argumentsOf? inst ``BitVec.instOfNat 2 | none
  return (width, value)

open Lean in
/-- Whether `value` is a literal operand the checked state normalizer evaluates. -/
def closedLiteralOperand (value : Expr) : Bool :=
  let literal (value : Expr) := value.isRawNatLit || value.isAppOfArity ``OfNat.ofNat 3
  let numeral (value : Expr) := literal value ||
    (value.isAppOfArity ``BitVec.ofNat 2 && (lastArgument? value).any literal) ||
    (value.isAppOfArity ``BitVec.ofFin 2 && (lastArgument? value).any fun finite =>
      finite.isAppOfArity ``Fin.ofNat 3 && (lastArgument? finite).any literal)
  -- The simprocs need the new width as a literal too, and `ofInt` an integer literal.
  let integer (value : Expr) := literal value || (value.isAppOfArity ``Int.ofNat 1 &&
    (lastArgument? value).any literal) || (value.isAppOfArity ``Neg.neg 3 &&
    (lastArgument? value).any literal)
  (value.isAppOfArity ``BitVec.ofFin 2 && numeral value) ||
    (numeralMask? value).isSome ||
    ((value.isAppOfArity ``BitVec.signExtend 3 || value.isAppOfArity ``BitVec.setWidth 3 ||
      value.isAppOfArity ``BitVec.zeroExtend 3) && (argument? value 1).any literal &&
      (lastArgument? value).any numeral) ||
    (value.isAppOfArity ``BitVec.toNat 2 && (lastArgument? value).any numeral) ||
    (value.isAppOfArity ``BitVec.ofInt 2 && (argument? value 0).any literal &&
      (argument? value 1).any integer) ||
    (value.isAppOfArity ``HMod.hMod 6 && (argument? value 5).any numeral &&
      (argument? value 4).any numeral)

open Lean in
/-- Whether an expression contains a literal operand the checked state normalizer evaluates. -/
private def hasClosedLiteralOperand (expression : Expr) : Bool :=
  (expression.find? closedLiteralOperand).isSome

open Lean Meta in
/-- `type` with each closed natural-number argument of a `step` opcode evaluated to a numeral,
    such as the local index `↑(6 : Fin 10) + 1`; a fetched opcode carries numerals, which a
    fact matches only up to instances. The result is definitionally equal to `type`. -/
def evaluateOpcodeIndices (type : Expr) : MetaM Expr := do
  let natType := mkConst ``Nat
  -- Most facts state no step, and are returned without being rebuilt.
  if (type.find? (·.isConstOf ``CIL.Safety.step)).isNone then return type
  Meta.transform type (pre := fun term => do
    unless term.isAppOfArity ``CIL.Safety.step 7 do return .continue
    let some opcode := argument? term 1 | return .continue
    unless opcode.getAppFn.isConst do return .continue
    let mut arguments := opcode.getAppArgs
    for position in [:arguments.size] do
      let some argument := arguments[position]? | continue
      if argument.hasLooseBVars || argument.hasFVar || argument.hasMVar then continue
      if argument.isRawNatLit || (argument.isAppOfArity ``OfNat.ofNat 3 &&
          (argument? argument 1).any Expr.isRawNatLit) then continue
      unless ← isDefEq (← inferType argument) natType do continue
      let some value ← (Lean.Meta.evalNat (← reduce argument)).run | continue
      arguments := arguments.set! position (mkNatLit value)
    if arguments == opcode.getAppArgs then return .continue
    return .continue (mkAppN term.getAppFn
      (term.getAppArgs.set! 1 (mkAppN opcode.getAppFn arguments))))

open Lean Meta in
/-- `term` with each `localResult kind value` that its constructors decide replaced by the value
    a load of that kind pushes, so a loaded `localResult .vector128 (.v128 bits)` reads
    `.v128 bits` as the next fact states it. The result is definitionally equal to `term`, and
    the nodes `leaveAlone` selects, which name no local result, are not entered. -/
def reduceLocalResults (term : Expr) (leaveAlone : Expr → Bool := fun _ => false) :
    MetaM Expr := do
  -- Most goals and facts name no local result, and are returned without being rebuilt.
  let names (candidate : Expr) : Expr.FindStep :=
    if leaveAlone candidate then .done
    else if candidate.isConstOf ``CIL.Safety.localResult then .found else .visit
  if (term.findExt? names).isNone then return term
  Meta.transform term (pre := fun candidate => do
    if leaveAlone candidate then return .done candidate
    unless candidate.isAppOfArity ``CIL.Safety.localResult 2 do return .continue
    let some unfolded ← unfoldDefinition? candidate | return .continue
    let reduced ← whnfCore unfolded
    if lastArgument? candidate == some reduced || reduced.isAppOfArity ``CIL.Value.i32 1 then
      return .visit reduced
    return .continue)

open Lean in
/-- Whether `type` is a `MethodContract.Holds` / `HoldsWith` proposition, which is consumed only
    by contract composition and never normalized or matched as a step equation. -/
private def isContractHoldsType (type : Expr) : Bool :=
  let body := type.getForallBody.consumeMData
  body.isAppOf `CIL.Safety.MethodContract.Holds ||
    body.isAppOf `CIL.Safety.MethodContract.HoldsWith

open Lean Elab Tactic Meta in
/-- `proof` and, for a fact over `Fin n` (n <= 64) or over every `Feature`, its instance at
    each value: the profile fields and indexed lemmas are reached only through concrete
    arguments. -/
def factInstances (proof : Expr) : TermElabM (Array Expr) := do
  let mut instances := #[proof]
  let rawType ← instantiateMVars (← inferType proof)
  if isContractHoldsType rawType then return instances
  if let .forallE _ domain _ _ := ← whnf rawType then
    let domain ← whnf domain
    if let some #[limit] := argumentsOf? domain ``Fin 1 then
      if let some size ← (Lean.Meta.evalNat (← reduce limit)).run then
        if size <= 64 then
          -- Concrete instances avoid simplifying dependent finite binders a second time.
          instances := #[]
          for index in [:size] do
            let numeral : Term := ⟨Syntax.mkNumLit (toString index)⟩
            let bound : Term := ⟨Syntax.mkNumLit (toString size)⟩
            let value ← Term.elabTerm (← `(term| ($numeral : Fin $bound))) (some domain)
            instances := instances.push (mkApp proof value)
    else if domain.isConstOf ``CIL.Feature then
      for ctor in (← getConstInfoInduct ``CIL.Feature).ctors do
        instances := instances.push (mkApp proof (mkConst ctor))
  return instances

open Lean in
/-- Whether `statement`, a premise or conclusion in simp-normal form, is one that no default simp
    lemma about a quantifier or an implication rewrites. Such lemmas split a connective and
    substitute a variable of `bound` that an equation determines. -/
def plainPart (statement : Expr) (bound : Array Expr) : Bool :=
  let statement := statement.consumeMData
  match statement.eq? with
  | some (_, left, right) =>
    !bound.contains left.consumeMData && !bound.contains right.consumeMData
  | none =>
    let connectives := [``True, ``False, ``And, ``Or, ``Exists, ``Iff, ``Not, ``Ne]
    !(statement.isForall || statement.isSort ||
      connectives.any statement.getAppFn.isConstOf)

open Lean in
/-- Whether the default simp set rewrites a quantifier over `domain` as a whole, as it does one
    over pairs, or `domain` is not a named type. `quantifiedForm?` splits one over `Bool`. -/
def rewrittenDomain (domain : Expr) : Bool :=
  let split := [``Fin, ``Unit, ``PUnit, ``Prod, ``PProd, ``Sigma, ``PSigma, ``Subtype, ``Option,
    ``Empty, ``PEmpty, ``Sum]
  let head := domain.consumeMData.getAppFn
  !head.isConst || split.any head.isConstOf

open Lean Meta in
/-- The form `simp` gives a quantified fact, found by simplifying its premises and its
    conclusion alone: on the whole statement simp unifies every lemma about a quantifier with the
    rest of the statement at each binder. `none` where such a lemma may apply. -/
partial def quantifiedForm? (ctx : Simp.Context) (simprocs : Simp.SimprocsArray)
    (statement : Expr) (bound : Array Expr := #[]) : MetaM (Option Simp.Result) := do
  let .forallE name domain body info := statement
    | let (result, _) ← simp statement ctx simprocs
      return if plainPart result.expr bound then some result else none
  if ← isProp domain then
    if body.hasLooseBVars then return none
    let (premise, _) ← simp domain ctx simprocs
    unless plainPart premise.expr bound do return none
    let some conclusion ← quantifiedForm? ctx simprocs body bound | return none
    -- A premise that the rest of the statement repeats is one simp drops.
    if (conclusion.expr.find? (· == premise.expr)).isSome then return none
    return some (← Simp.mkImpCongr statement premise conclusion)
  if !body.hasLooseBVars || rewrittenDomain domain then return none
  if domain.isConstOf ``Bool then
    let atFalse := body.instantiate1 (mkConst ``Bool.false)
    let atTrue := body.instantiate1 (mkConst ``Bool.true)
    let some falseForm ← quantifiedForm? ctx simprocs atFalse bound | return none
    let some trueForm ← quantifiedForm? ctx simprocs atTrue bound | return none
    let split ← mkPropExt
      (← mkAppOptM ``Bool.forall_bool #[some (.lam name domain body info)])
    let both ← Simp.mkCongr (← Simp.mkCongr { expr := mkConst ``And } falseForm) trueForm
    let cases : Simp.Result :=
      { expr := mkApp2 (mkConst ``And) atFalse atTrue, proof? := some split }
    return some (← cases.mkEqTrans both)
  withLocalDecl name info domain fun argument => do
    let some inner ← quantifiedForm? ctx simprocs (body.instantiate1 argument)
      (bound.push argument) | return none
    -- A quantifier whose variable is gone is one simp drops.
    unless inner.expr.containsFVar argument.fvarId! do return none
    let proof? ← inner.proof?.mapM fun proof => do
      mkForallCongr (← mkLambdaFVars #[argument] proof)
    return some { expr := ← mkForallFVars #[argument] inner.expr, proof? }

open Lean Elab Tactic Meta in
/-- `facts`, followed by hypotheses in default simp and closed-literal normal forms.
    The closed-literal form retains symbolic arithmetic around evaluated literal conversions.
    The goal's subterms
    reach simp-normal form before a hypothesis can rewrite them, so a fact stated in another
    form would never fire; the originals stay in the simp set. Local facts are normalised with
    the supplied non-local facts, and a proof term, or a global theorem about `evaluate` or a
    method's profile, with the other supplied facts. -/
def normaliseStepFacts (config : TSyntax `Lean.Parser.Tactic.optConfig)
    (facts : Array Term) : TacticM (Array Term) := withMainContext do
    let isLocal (fact : Term) : TacticM Bool :=
      return fact.raw.isIdent && ((← getLCtx).findFromUserName? fact.raw.getId).isSome
    let locals ← facts.filterM isLocal
    let supplied ← facts.filterM fun fact => return !(← isLocal fact)
    let mut unfoldNames : Array Name := #[]
    let mut unfolds : Array Term := #[]
    for fact in supplied do
      unless fact.raw.isIdent do continue
      if let some name ← observing? <| realizeGlobalConstNoOverloadWithInfo fact.raw then
        if let .defnInfo _ ← getConstInfo name then
          unfoldNames := unfoldNames.push name
          unfolds := unfolds.push fact
    let mut normalised : Array Term := #[]
    -- Asserts each instance of `proof` in the normaliser's form; the unchanged original is
    -- already a fact.
    let assertInstances (proof : Expr) (base : Name) (ctx : Simp.Context)
        (simprocs : Simp.SimprocsArray) : TacticM (Array Term) := withMainContext do
      let mut names := #[]
      for instanceProof in ← factInstances proof do
        let type ← instantiateMVars (← inferType instanceProof)
        let result ← match ← (if type.isForall then quantifiedForm? ctx simprocs type
            else pure none) with
          | some result => pure result
          | none => pure (← simp type ctx simprocs).1
        let mut results := #[result]
        -- Literal conversions in operation facts must match the state without distributing
        -- symbolic arithmetic, such as the `toNat` of a sum, into the default simp form.
        if hasClosedLiteralOperand type then
          let { ctx := literalContext, simprocs := literalProcs, .. } ←
            mkSimpContext (← `(tactic| simp only [cil_literal])) (eraseLocal := false)
          let (literalResult, _) ← simp type literalContext literalProcs
          if literalResult.expr != type && literalResult.expr != result.expr then
            results := results.push literalResult
        -- Explicit value definitions can expose an operation's symbolic payload without
        -- applying unrelated arithmetic simp lemmas to that payload.
        if (type.find? fun term => term.constName?.any unfoldNames.contains).isSome then
          let { ctx := explicitContext, simprocs := explicitProcs, .. } ←
            mkSimpContext (← `(tactic| simp only [cil_literal, $[$unfolds:term],*]))
              (eraseLocal := false)
          let (explicitResult, _) ← simp type explicitContext explicitProcs
          if explicitResult.expr != type && !results.any (·.expr == explicitResult.expr) then
            results := results.push explicitResult
        -- A step fact is also stated at the numeral of a closed opcode index and at the value
        -- of a decided local result, the forms a stepped goal has.
        for result in results do
          let indexed ← reduceLocalResults (← evaluateOpcodeIndices result.expr)
          if indexed != result.expr && !results.any (·.expr == indexed) then
            let restated ← result.proof?.mapM fun equation => do
              mkExpectedTypeHint equation (← mkEq type indexed)
            results := results.push { expr := indexed, proof? := restated }
        for result in results do
          if result.expr.consumeMData.isConstOf ``True then continue
          if result.expr == type && instanceProof == proof then continue
          let normalisedProof ← match result.proof? with
            | some eq => mkEqMP eq instanceProof
            | none => mkExpectedTypeHint instanceProof result.expr
          let name ← mkFreshUserName base
          replaceMainGoal [(← addFact (← getMainGoal) name result.expr normalisedProof).2]
          names := names.push (mkIdent name)
      return names
    let isContractHoldsTerm (fact : Term) : TacticM Bool := do
      if fact.raw.isIdent then
        if let some decl := (← getLCtx).findFromUserName? fact.raw.getId then
          return isContractHoldsType (← instantiateMVars decl.type)
        if let some name ← observing? <| realizeGlobalConstNoOverloadWithInfo fact.raw then
          if let some info := (← getEnv).find? name then
            return isContractHoldsType info.type
      return false
    let mut suppliedForSimp : Array Term := #[]
    for fact in supplied do
      unless ← isContractHoldsTerm fact do
        suppliedForSimp := suppliedForSimp.push fact
    if !locals.isEmpty then
      -- `cil_step` reduces a pushed `evaluate` and a method's profile projection, so facts
      -- must land there too.
      let normaliser ← `(tactic| simp $config:optConfig [cil_guard, CIL.fin_val_three,
        CIL.fin_mk_ofNat, cil_feature, CIL.Safety.reduceMethodProfile, $[$suppliedForSimp:term],*])
      let { ctx, simprocs, .. } ← mkSimpContext normaliser (eraseLocal := false)
      for fact in locals do
        let some decl := (← getLCtx).findFromUserName? fact.raw.getId | continue
        let declType ← instantiateMVars decl.type
        if isContractHoldsType declType then continue
        unless ← isProp declType do continue
        trace[CIL.factNormalize] "{decl.userName}"
        normalised := normalised ++ (← assertInstances decl.toExpr decl.userName ctx simprocs)
    -- A proof term such as `(show p from h)` is normalised like a local fact, without itself
    -- as a lemma, which would rewrite its own statement to `True`. Global names stay as given
    -- (most are unfolds), except theorems about `evaluate` or a method's profile, which
    -- `cil_step` rewrites past.
    for fact in supplied do
      if fact.raw.isIdent then
        let some name ← observing? <| realizeGlobalConstNoOverloadWithInfo fact.raw | continue
        let info ← getConstInfo name
        if isContractHoldsType info.type then continue
        let mentions := (info.type.find? fun e =>
          e.isConstOf ``CIL.FeatureProfile.evaluate || e.isConstOf ``CIL.Method.profile).isSome
        unless mentions && (← isProp info.type) do continue
      let saved ← saveState
      let some proof ← (try
          let proof ← Term.withoutErrToSorry <| Term.elabTerm fact none
          Term.synthesizeSyntheticMVarsNoPostponing
          let proof ← instantiateMVars proof
          pure (if proof.hasMVar then none else some proof)
        catch _ => pure none) | saved.restore; continue
      let proofType ← instantiateMVars (← inferType proof)
      if isContractHoldsType proofType then saved.restore; continue
      unless ← isProp proofType do saved.restore; continue
      let others := suppliedForSimp.filter (· != fact)
      let normaliser ← `(tactic| simp $config:optConfig [cil_guard, CIL.fin_val_three,
        CIL.fin_mk_ofNat, cil_feature, CIL.Safety.reduceMethodProfile, $[$others:term],*])
      let { ctx, simprocs, .. } ← mkSimpContext normaliser (eraseLocal := false)
      let names ← assertInstances proof `supplied ctx simprocs
      if names.isEmpty then saved.restore; continue
      normalised := normalised ++ names
    return facts ++ normalised

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_fact_simp $config:optConfig [$lemmas:term,*] [$facts:term,*]) => do
    let prepared ← normaliseStepFacts config facts.getElems
    let all := lemmas.getElems ++ #[← `(term| cil_guard), ← `(term| CIL.fin_val_three),
      ← `(term| CIL.fin_mk_ofNat)] ++ prepared
    withMainContext <| evalTactic (← `(tactic| simp $config:optConfig [$[$all:term],*]))

/-- Run `tactic` once, failing with `message` when it does not apply, then repeat it. -/
macro "cil_steps_from " message:str tactic:tacticSeq : tactic =>
  `(tactic| ((first | $tactic | fail $message); repeat $tactic))

/-- Close a method or instruction lookup by evaluation for an extraction, else from a lookup
    hypothesis, else by rewriting feature tests in a profile-dependent body with the supplied
    facts. -/
syntax "cil_lookup" "[" term,* "]" : tactic

open Lean in
/-- The collection and position of the indexed lookup `collection[position]?`; `none` when
    `lookup` is no `GetElem?.getElem?` application with both. -/
private def indexedLookup? (lookup : Expr) : Option (Expr × Expr) :=
  if lookup.isAppOf ``GetElem?.getElem? then
    let arguments := lookup.getAppArgs
    match arguments[arguments.size - 2]?, arguments.back? with
    | some collection, some position => some (collection, position)
    | _, _ => none
  else none

open Lean Elab Tactic Meta in
/-- The lookup rules retain caller-supplied facts while keeping a supplied program named. -/
private def methodLookupContext (program : Name) (facts : Array Term) (registered : SimpTheorems) :
    TacticM (Simp.Context × Simp.SimprocsArray) := do
  -- Even preparing a simp entry for the program definition costs work in its list length.
  let lookupFacts ← facts.filterM fun (fact : Term) => do
    if !fact.raw.isIdent then return true
    return !(← Term.resolveId? fact).any (·.isConstOf program)
  let (ctx, simprocs) ← if lookupFacts.isEmpty then do
      let some procs ← Simp.getSimprocExtension? `cil_code | throwError "Missing cil_code simprocs"
      let ctx ← Simp.mkContext (simpTheorems := #[registered])
        (congrTheorems := ← getSimpCongrTheorems)
      pure (ctx, #[← procs.getSimprocs])
    else do
      let tactic ← `(tactic| simp only [cil_code, Nat.reduceAdd, Nat.reduceMul,
        $[$lookupFacts:term],*])
      let { ctx, simprocs, .. } ← mkSimpContext tactic (eraseLocal := false)
      pure (ctx, simprocs)
  if lookupFacts.size == facts.size then return (ctx, simprocs)
  return (ctx.setSimpTheorems (ctx.simpTheorems.eraseTheorem (.decl program)), simprocs)

open Lean Elab Tactic Meta in
/-- Close a named lookup using its registered equations and the caller's method facts. -/
private def closeLookupEquation (facts : Array Term) : TacticM Unit := withMainContext do
  let some (_, lookup, expected) := (← instantiateMVars (← getMainTarget)).consumeMData.eq?
    | throwError "Expected an instruction lookup"
  let some (code, index) := indexedLookup? lookup | throwError "Expected an indexed lookup"
  let some position ← getNatValue? index | throwError "Expected a closed position"
  unless code.isAppOfArity ``CIL.Method.code 1 do
    let some name := code.getAppFn.constName? | throwError "Expected a named program"
    let equation := name.appendAfter s!"_method{position}"
    unless (← getEnv).contains equation do throwError "No generated method equation"
    let some rules ← getSimpExtension? `cil_code | throwError "Missing cil_code rules"
    let registered ← rules.getTheorems
    let (context, simprocs) ← methodLookupContext name facts registered
    let (result, _) ← simp lookup context simprocs steppingDischarge?
    let goal ← getMainGoal
    if result.expr != lookup && (← withReducible (isDefEq expected result.expr)) then
      goal.assign (← result.getProof)
    else
      -- A cil_code unfold can erase the program name before its lookup equation fires.
      unless registered.isLemma (.decl equation) || registered.isLemma (.decl equation false) do
        throwError "No registered method equation"
      let proof := mkAppN (← mkConstWithFreshMVarLevels equation) code.getAppArgs
      unless ← withReducible (isDefEq (← goal.getType) (← inferType proof)) do
        throwError "The method equation does not prove this lookup"
      goal.assign proof
    replaceMainGoal []
    return
  let body ← lastArgument "cil_lookup_equation" code
  let some name := body.getAppFn.constName? | throwError "Expected a named method body"
  let equation := name.appendAfter s!"_instruction{position}"
  unless (← getEnv).contains equation do throwError "No generated equation at this position"
  let proof := mkAppN (← mkConstWithFreshMVarLevels equation) body.getAppArgs
  let type ← inferType proof
  let some (_, _, found) := type.eq? | throwError "Expected an instruction equation"
  unless found.isAppOfArity ``Option.some 2 do throwError "Expected a successful lookup"
  let operation ← whnfD (← lastArgument "cil_lookup_equation" found)
  let some (.ctorInfo constructor) := operation.getAppFn.constName?.bind (← getEnv).find?
    | throwError "Instruction needs profile facts"
  unless constructor.induct == instructionTypeName do
    throwError "Expected an instruction constructor"
  let some (_, _, pending) := (← instantiateMVars (← getMainTarget)).consumeMData.eq?
    | throwError "Expected an instruction lookup"
  unless ← isDefEq pending (← mkAppM ``Option.some #[operation]) do
    throwError "The instruction equation finds another opcode"
  let goals ← (← getMainGoal).apply proof
  unless goals.isEmpty do throwError "The instruction equation left premises"
  replaceMainGoal []

open Lean Elab Tactic in
/-- Fetch a named method by simplifying its lookup, or an instruction by its equation. -/
elab "cil_lookup_equation" : tactic => closeLookupEquation #[]

/-- Close a lookup goal `lookup = result`, possibly quantified, with a hypothesis, up to reducible
    unfolding, trying only equation hypotheses whose left side may unify with `lookup`; fails
    otherwise. -/
syntax "cil_lookup_assumption" : tactic

open Lean Elab Tactic Meta in
/-- The equation hypotheses that may state the goal `goal`, in context order. Inside a step of a
    stepping driver they come from the index the driver keeps, which the step's start brought up
    to date; any other call scans the context for hypotheses whose head `headsMayMeet` the
    goal's, which costs less than building an index for one lookup. -/
private def equationCandidates (goal : Expr) : TacticM (Array FVarId) := do
  let record ← getNormalNodes
  let context ← getLCtx
  if record.driven && cil.stepping.record.get (← getOptions) then
    if let some locals := record.equationLocals then
      if ← contextKeeps locals context then
        let index ← record.equations.extend context
        -- The index may still name a hypothesis that a store cleared.
        return (← index.candidates goal).filter context.contains
  let some wanted := equationHead? goal | return #[]
  let wantedUnfolds ← headUnfolds wanted
  let mut found := #[]
  -- Hypotheses in a row often share a head, so the last head's verdict is kept.
  let mut seen := wanted
  let mut seenMeets := true
  for declaration in context do
    if declaration.isImplementationDetail then continue
    let some head ← instantiatedEquationHead? declaration.type | continue
    unless head == seen do
      seen := head
      seenMeets ← headsMayMeet wanted wantedUnfolds head
    if seenMeets then found := found.push declaration.fvarId
  return found

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_lookup_assumption) => withMainContext do
    let goal ← getMainGoal
    let statement ← instantiateMVars (← goal.getType)
    unless (equationHead? statement).isSome do
      throwError "cil_lookup_assumption: the goal is not an equation"
    for hypothesis in ← equationCandidates statement do
      let declaration ← hypothesis.getDecl
      let saved ← saveState
      if declaration.type.isForall then
        try
          let remaining ← withReducible <| goal.apply declaration.toExpr
          if remaining.isEmpty then replaceMainGoal []; return
        catch _ => pure ()
        saved.restore
        continue
      if ← withReducible (isDefEq (← goal.getType) declaration.type) then
        goal.assign declaration.toExpr
        replaceMainGoal []
        return
      saved.restore
    throwError "cil_lookup_assumption: no hypothesis states this lookup"

/-- A lookup that finds `a` finds every `b` equal to it. -/
theorem lookup_eq_some_of_eq {α : Type u} {lookup : Option α} {a b : α}
    (found : lookup = some a) (reduced : a = b) : lookup = some b := by subst reduced; exact found

#print axioms lookup_eq_some_of_eq

/-- Close `l[i]? = some x`, or a lookup a `@[cil_code]` equation already rewrote to
    `some op = some x`, by `rfl`, deciding a fetched feature `if` with `facts` first so the
    op is a constructor and its step equation applies. -/
syntax "cil_lookup_rfl" "[" term,* "]" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_lookup_rfl [$facts:term,*]) => withMainContext do
    let goal ← getMainGoal
    let saved ← saveState
    evalTactic (← `(tactic| rfl))
    let some (_, lookup, found) := (← instantiateMVars (← goal.getType)).eq? | return
    let some #[_, instruction] := argumentsOf? found ``Option.some 2 | return
    let op ← whnfR instruction
    let isFeatureTest (e : Expr) := e.isAppOf ``ite || e.isAppOf ``dite || e.isAppOf ``cond
    unless isFeatureTest op do return
    let fetched ← saveState
    saved.restore
    -- Built as a term: `refine` cannot assign the caller's op metavariable inside a term-mode
    -- `by`.
    try
      let decide ← `(tactic| simp only [Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true,
        ite_true, ite_false, dite_true, dite_false, Bool.cond_true, Bool.cond_false, ↓reduceIte,
        ↓reduceDIte, $[$facts:term],*])
      let { ctx, simprocs, .. } ← mkSimpContext decide (eraseLocal := false)
      let (reduced, _) ← simp op ctx simprocs
      if isFeatureTest (← whnfR reduced.expr) then throwError "The feature test was not decided"
      let some (_, _, pending) := (← instantiateMVars (← goal.getType)).eq?
        | throwError "Unexpected lookup"
      unless ← isDefEq pending (← mkAppM ``Option.some #[reduced.expr]) do
        throwError "Unexpected lookup"
      let fetchedOp ← mkExpectedTypeHint (← mkEqRefl lookup)
        (← mkEq lookup (← mkAppM ``Option.some #[op]))
      goal.assign (← mkAppM ``CIL.Safety.lookup_eq_some_of_eq #[fetchedOp, ← reduced.getProof])
      replaceMainGoal []
    catch _ => fetched.restore

/-- Close an instruction lookup from a placed segment, without unfolding the abstract body. -/
syntax "cil_lookup_placed" "[" term,* "]" : tactic

open Lean Meta in
/-- Recognize a natural-number position as a literal offset after a segment's start. -/
private partial def placementOffset (start position : Expr) : MetaM Nat := do
  if ← isDefEq position start then return 0
  if let some positionValue ← getNatValue? position then
    if let some startValue ← getNatValue? start then
      if startValue ≤ positionValue then return positionValue - startValue
  if position.isAppOf ``HAdd.hAdd || position.isAppOfArity ``Nat.add 2 then
    let arguments := position.getAppArgs
    if let (some base, some offset) := (arguments[arguments.size - 2]?, arguments.back?) then
      if let some amount ← getNatValue? offset then
        return (← placementOffset start base) + amount
  throwError "The position is not a literal offset from this placement"

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_lookup_placed [$facts:term,*]) => withMainContext do
    let original ← saveState
    let mut placements : Array Expr := #[]
    for declaration in ← getLCtx do
      if declaration.type.isAppOfArity ``CodeAt 3 then
        placements := placements.push declaration.toExpr
    for fact in facts.getElems do
      let saved ← saveState
      try
        let proof ← Term.withoutErrToSorry <| Term.elabTerm fact none
        let type ← instantiateMVars (← inferType proof)
        if type.isAppOfArity ``CodeAt 3 then placements := placements.push proof
        else saved.restore
      catch _ => saved.restore
    for placement in placements do
      let saved ← saveState
      try
        -- A fact from an untyped `have` states its type through an assigned metavariable.
        let type ← instantiateMVars (← inferType placement)
        let start ← argumentAt "cil_lookup_placed" type 1
        let some (_, lookup, _) := (← getMainTarget).consumeMData.eq?
          | throwError "Expected an instruction lookup"
        let position ← lastArgument "cil_lookup_placed" lookup
        let index ← placementOffset start position
        let placedTerm ← Term.exprToSyntax placement
        let indexTerm : Term := ⟨Syntax.mkNumLit (toString index)⟩
        evalTactic (← `(tactic| cil_strict
          (simpa only [Nat.add_assoc, Nat.add_zero, Nat.reduceAdd] using
            (CodeAt.lookup $placedTerm $indexTerm rfl))))
        return
      catch _ => saved.restore
    original.restore
    throwError "No placed segment contains this instruction"

/-- Resolve a computed lookup by checking each value of a bounded finite index. -/
syntax "cil_lookup_finite" "[" term,* "]" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_lookup_finite [$facts:term,*]) => withMainContext do
    let some (_, lookup, _) := (← instantiateMVars (← getMainTarget)).consumeMData.eq?
      | throwError "Expected a lookup equation"
    let some (_, position) := indexedLookup? lookup | throwError "Expected an indexed lookup"
    for declaration in ← getLCtx do
      unless (position.find? (· == declaration.toExpr)).isSome do continue
      let type ← whnf declaration.type
      let some #[limit] := argumentsOf? type ``Fin 1 | continue
      let some size ← (Lean.Meta.evalNat (← reduce limit)).run | continue
      unless size > 0 && size <= 64 do continue
      let index ← Term.exprToSyntax declaration.toExpr
      let value ← `(term| ($index).val)
      let rec splitAt (offset : Nat) (remaining : Nat) : TacticM (TSyntax `tactic) := do
        let numeral : Term := ⟨Syntax.mkNumLit (toString offset)⟩
        let equal := mkIdent (← mkFreshUserName `positionCase)
        let close ← `(tactic| (
          simp only [$equal:term, Nat.reduceMul, Nat.reduceAdd]
          all_goals cil_lookup [$[$facts:term],*]))
        match remaining with
        | 0 => `(tactic| (
            have $equal : $value = $numeral := by omega
            $close:tactic))
        | rest + 1 =>
          let tail ← splitAt (offset + 1) rest
          `(tactic| (by_cases $equal : $value = $numeral
                     · ($close:tactic)
                     · ($tail:tactic)))
      evalTactic (← splitAt 0 (size - 1))
      return
    throwError "No computed position with a finite bound of at most 64"

open Lean Elab Tactic Meta in
/-- Report a closed position outside a concrete instruction list without hiding its bounds. -/
elab "cil_lookup_failure" : tactic => do
  if (← getGoals).isEmpty then return
  withMainContext do
  if let some (_, lookup, _) := (← instantiateMVars (← getMainTarget)).consumeMData.eq? then
    if let some (collection, index) := indexedLookup? lookup then
      if let some position ← (Lean.Meta.evalNat (← reduce index)).run then
        let length ← mkAppM ``List.length #[collection]
        if let some count ← (Lean.Meta.evalNat (← reduce length)).run then
          if count <= position then
            throwError "cil_lookup: position {position} is outside body length {count}"
  evalTactic (← `(tactic| rfl))

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_lookup [$facts:term,*]) => withMainContext do
    let attempt (tactic : TSyntax `tactic) : TacticM Bool := do
      let saved ← saveState
      try evalTactic tactic; return true
      catch _ => saved.restore; return false
    if ← attempt (← `(tactic| cil_lookup_assumption)) then return
    if (← observing? (closeLookupEquation facts.getElems)).isSome then return
    let some (_, lookup, _) := (← instantiateMVars (← getMainTarget)).consumeMData.eq?
      | throwError "Expected a lookup equation"
    if !lookup.hasFVar && !lookup.hasMVar then
      evalTactic (← `(tactic| cil_try_simp_only [cil_code, Nat.reduceAdd, Nat.reduceMul,
        $[$facts:term],*]))
      pruneSolvedGoals
      if (← getGoals).isEmpty then return
      if ← attempt (← `(tactic| cil_lookup_rfl [$facts:term,*])) then return
      evalTactic (← `(tactic| cil_lookup_failure))
      return
    if let some (_, position) := indexedLookup? lookup then
      let mut finite := false
      let mut placed := false
      for declaration in ← getLCtx do
        placed := placed || (declaration.type.find? (·.isAppOfArity ``CodeAt 3)).isSome
        if (position.find? (· == declaration.toExpr)).isSome then
          finite := finite || (← whnf declaration.type).isAppOfArity ``Fin 1
      if placed then
        if ← attempt (← `(tactic| cil_lookup_placed [$facts:term,*])) then return
      if finite then
        if ← attempt (← `(tactic| cil_lookup_finite [$facts:term,*])) then return
    let targetNow ← instantiateMVars (← getMainTarget)
    let hasBitVecBranch := (targetNow.find? fun e =>
      e.isConstOf ``BitVec || e.isConstOf ``ite || e.isConstOf ``dite).isSome
    if hasBitVecBranch then
      evalTactic (← `(tactic| cil_try_simp_only [cil_code, Nat.reduceAdd, Nat.reduceMul,
        bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true, Bool.false_eq_true,
        Bool.not_true, Bool.not_false,
        BitVec.reduceEq, BitVec.reduceLT, BitVec.reduceULT, BitVec.reduceSLT,
        BitVec.reduceLE, BitVec.reduceULE, BitVec.reduceSLE, ite_true, ite_false,
        ↓reduceIte, $[$facts:term],*]))
    else
      evalTactic (← `(tactic| cil_try_simp_only [cil_code, Nat.reduceAdd, Nat.reduceMul,
        bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true, Bool.false_eq_true,
        ite_true, ite_false, ↓reduceIte, $[$facts:term],*]))
    pruneSolvedGoals
    if (← getGoals).isEmpty then return
    -- No instruction is fetched at a branch the facts left undecided; evaluating the lookup
    -- there would unfold the condition's decision procedure on symbolic operands.
    if let some (_, pending, _) := (← instantiateMVars (← getMainTarget)).consumeMData.eq? then
      if let some (_, position) := indexedLookup? pending then
        let position := position.consumeMData
        if (position.isAppOfArity ``ite 5 || position.isAppOfArity ``dite 5) &&
            (argument? position 1).any Expr.hasFVar then
          throwError "cil_lookup: undecided branch {position}; split on its condition"
    if ← attempt (← `(tactic| cil_lookup_rfl [$facts:term,*])) then return
    evalTactic (← `(tactic| cil_lookup_failure))

-- The closed literal operands every stepping tactic evaluates, so a state reads the same
-- whichever tactic produced it. Each is a simproc that fires on numerals only.
open Lean Meta in
/-- Restore a closed bit-vector constructor to the numeral form used by Lean's simprocs. -/
dsimproc_decl closedBitVecConstructor (BitVec.ofFin _) := fun expression => do
  let some widthTerm := argument? expression 0 | return .continue
  let some width ← getNatValue? widthTerm | return .continue
  let some finite := lastArgument? expression | return .continue
  let some #[_, _, valueTerm] := argumentsOf? finite ``Fin.ofNat 3 | return .continue
  let some value ← getNatValue? valueTerm | return .continue
  return .done (mkApp2 (mkConst ``BitVec.ofNat) (toExpr width) (toExpr value))

attribute [cil_literal_proc] closedBitVecConstructor

open Lean Meta in
/-- State a literal bit mask as a width-qualified bit vector in the stepped expression. -/
dsimproc_decl bitVecNumeralMask ((_ &&& _ : BitVec _)) := fun expression => do
  let .app operation _ := expression | return .continue
  let some (width, value) := numeralMask? expression | return .continue
  return .done (mkApp operation (mkApp2 (mkConst ``BitVec.ofNat) width (toExpr value)))

attribute [cil_literal_proc] bitVecNumeralMask
attribute [cil_literal_proc] BitVec.reduceSignExtend BitVec.reduceSetWidth
  BitVec.reduceZeroExtend BitVec.reduceToNat BitVec.reduceOfInt Nat.reduceMod

open Lean Elab Tactic Meta in
/-- Evaluate the closed literal operands of the goal with the `cil_literal` set: a width
    conversion, sign extension or `toNat` of a bit-vector numeral, and a remainder of numerals,
    as a masked shift count is. A goal with none is left untouched, so a step pays for the
    normalisation only when its state has such an operand; never fails. -/
elab "cil_literal_operands" : tactic => do
  -- A step that closed its goal leaves nothing to normalise.
  if (← getGoals).isEmpty then return
  withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if ← foundBelow "cil_literal_operands" closedLiteralOperand target then
    evalTactic (← `(tactic| cil_try_simp_only [cil_literal]))

open Lean Elab Tactic Meta in
/-- State the goal with each decided `localResult` as the value it loads as
    (`reduceLocalResults`); a goal with none is left untouched. Never fails. -/
elab "cil_local_results" : tactic => do
  if (← getGoals).isEmpty then return
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let name := "cil_local_results"
    let known ← normalNodesFor name
    if ← foundBelow name (·.isConstOf ``CIL.Safety.localResult) target then
      let reduced ← reduceLocalResults target known.contains
      unless reduced == target do replaceMainGoal [← goal.replaceTargetDefEq reduced]

open Lean Elab Tactic Meta in
/-- Simplify known `snapshotValue` and `NarrowKind.extend` conditionals when present in the goal,
    skipping simp altogether when neither constant appears. -/
elab "cil_stack_cleanup_extra" : tactic => do
  if (← getGoals).isEmpty then return
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    if ← foundBelow "cil_stack_cleanup_extra" (fun term =>
        term.isConstOf ``CIL.Safety.snapshotValue || term.isConstOf ``CIL.NarrowKind.extend)
        target then
      evalTactic (← `(tactic| cil_try_simp_only [
        CIL.Safety.snapshotValue_known_aggregate, CIL.Safety.snapshotValue_known_vector128,
        CIL.Safety.snapshotValue_known_vector256, CIL.Safety.snapshotValue_known_vector512,
        CIL.NarrowKind.extend_ite_one_zero, CIL.NarrowKind.extend_ite_ofNat_one_zero,
        CIL.NarrowKind.extend_one, CIL.NarrowKind.extend_zero]))

/-- Normalises the literal `take`, `drop`, `reverse` and `++` a step leaves on the stack,
    evaluates its closed literal operands (`cil_literal_operands`) and states each decided local
    result as its value (`cil_local_results`); never fails. -/
macro "cil_stack_cleanup" : tactic =>
  `(tactic| (
    cil_try_simp_only [List.drop_succ_cons, List.drop_zero, List.drop_nil,
      List.take_succ_cons, List.take_zero, List.take_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_nil]
    cil_stack_cleanup_extra
    cil_literal_operands
    cil_local_results))

/-- Closes a checked `step` goal by rewriting with the `@[cil_step]` and
    `@[cil_instruction_step]` equations, failing if nothing rewrites, then by the checked-value
    definitions and `facts`, constructors and `rfl`. -/
macro "cil_checked_step_by_equations " "[" facts:term,* "]" : tactic =>
  `(tactic| (
       cil_simp_only [cil_instruction_step, cil_step, cil_guard, CIL.Safety.instructionStep]
       cil_try_simp_only [cil_guard, cil_checked, cil_side, $[$facts:term],*]
       all_goals ((repeat constructor) <;> rfl)))

/-- `cil_checked_step_by_equations` for a call-family step, whose equation reads the link at
    its pc: `links`, the link facts, rewrite with the step equations, so only the linked arm is
    simplified; `facts` apply after them as they do for any step. -/
macro "cil_checked_linked_step_by_equations " "[" links:term,* "]" "[" facts:term,* "]" :
    tactic =>
  `(tactic| (
       cil_simp_only [cil_instruction_step, cil_step, cil_guard, CIL.Safety.instructionStep,
         $[$links:term],*]
       cil_try_simp_only [cil_guard, cil_checked, cil_side, $[$facts:term],*]
       all_goals ((repeat constructor) <;> rfl)))

/-- A matching instruction fact closes a step through its generic `@[cil_step]` equation.
    Keeping the step at `instruction` lets the supplied fact apply before a per-shape equation
    rewrites past it; the opcode need not have a per-shape `@[cil_instruction_step]` equation. -/
macro "cil_checked_instruction_from_fact " "[" facts:term,* "]" : tactic =>
  `(tactic| (
       cil_simp_only [cil_step, cil_guard, CIL.Safety.instructionStep]
       cil_try_simp_only [cil_guard, cil_checked, cil_side, $[$facts:term],*]
       all_goals ((repeat constructor) <;> rfl)))

/-- `cil_checked_step_by_equations` for a `.memory` step, also rewriting `referenceAt` on
    `.null` and `.address`. Only memory equations expose `referenceAt`; its equations in the
    generic list would slow every other step. -/
macro "cil_checked_memory_by_equations " "[" facts:term,* "]" : tactic =>
  `(tactic| (
       cil_simp_only [cil_step, cil_guard, CIL.Safety.instructionStep]
       cil_try_simp_only [cil_guard, cil_checked, cil_side, $[$facts:term],*]
       all_goals ((repeat constructor) <;> rfl)))

/-- Normalize checked conditions with the shared closed rules, retaining unresolved goals. -/
macro "cil_checked_normalize " "[" facts:term,* "]" : tactic =>
  `(tactic| cil_try_simp_only [cil_checked, cil_guard, cil_side, $[$facts:term],*])

/-- Closes frame-entry and return premises with the closed checked-value rules and supplied
    facts. Returned objects retain formation when the exiting frame does not own them. -/
macro "cil_checked_side " "[" facts:term,* "]" : tactic =>
  `(tactic| (
       try rfl
       all_goals cil_frame_exit
       all_goals cil_checked_normalize [$[$facts:term],*]
       all_goals ((repeat constructor) <;> rfl)))

/-- Closes a checked step through the opcode equations without recovering failed subproofs. -/
macro "cil_checked_step_equations " "[" facts:term,* "]" : tactic =>
  `(tactic| cil_strict (cil_checked_step_by_equations [$[$facts:term],*]))

/-- Closes a memory step with a matching supplied operation fact. Memory-dispatch facts
    select the static dispatch equation explicitly before this tactic runs. A home among the
    operands is read from its frame slot first, so the fact meets the view it stands for. -/
macro "cil_checked_memory_from_fact " "[" facts:term,* "]" : tactic =>
  `(tactic| (
       rw [CIL.Safety.modelStep_memory]
       cil_try_simp_only [cil_guard, CIL.Safety.viewOperands, CIL.Safety.spanView,
         List.getElem?_cons_zero, List.getElem?_cons_succ, pure_bind]
       cil_try_simp_only [cil_guard, cil_checked, cil_side, pure_bind, $[$facts:term],*]
       all_goals ((repeat constructor) <;> rfl)))

open Lean Elab Tactic Meta in
/-- Whether a supplied fact's type satisfies `test`: a hypothesis, a constant, or an applied
    term that is elaborated, tested and then discarded, since `test` may meet its fresh
    metavariables. -/
def suppliedFactSatisfies (fact : Term) (test : Expr → MetaM Bool) : TacticM Bool := do
  if fact.raw.isIdent then
    match (← getLCtx).findFromUserName? fact.raw.getId with
    | some decl => test (← instantiateMVars decl.type)
    | none =>
      try test (← getConstInfo (← resolveGlobalConstNoOverload fact.raw)).type
      catch _ => return false
  else
    let saved ← saveState
    try test (← instantiateMVars (← inferType (← Term.withoutErrToSorry (Term.elabTerm fact none))))
    catch _ => return false
    finally saved.restore

open Lean Elab Tactic Meta in
/-- Equations selected inside quantified conjunctions retain their original binders. -/
private partial def equationConjuncts (select : Expr → Bool) (proof : Expr) :
    MetaM (Array Expr) := do
  -- A hypothesis from `have name := term` states its type through an assigned metavariable.
  forallTelescope (← instantiateMVars (← inferType proof)) fun variables conclusion => do
    if conclusion.isAppOfArity ``And 2 then
      let applied := mkAppN proof variables
      let left ← equationConjuncts select (← mkAppM ``And.left #[applied])
      let right ← equationConjuncts select (← mkAppM ``And.right #[applied])
      (left ++ right).mapM (mkLambdaFVars variables)
    else
      let some (_, lhs, _) := conclusion.consumeMData.eq? | return #[]
      return if select lhs then #[proof] else #[]

/-- The value an evaluation gives is the checked result when every operand bit is specified. -/
theorem checkedIntrinsic_of_eval {operation : CIL.Intrinsic} {operands : List CIL.Value}
    {value : CIL.Value} (evaluated : CIL.evalIntrinsic operation operands = some value)
    (specified : operands.any CIL.Value.hasUnspecified = false) :
    checkedIntrinsic operation operands = .ok value := by
  have converts {α ε φ : Type} {result : Except ε α} {value : α} (convert : ε → φ)
      (found : result.toOption = some value) : result.mapError convert = .ok value := by
    cases result with
    | error => cases found
    | ok => cases found; rfl
  unfold checkedIntrinsic
  rw [specified, ite_eq_right Bool.false_ne_true]
  split
  · exact converts _ evaluated
  · exact converts _ evaluated
  · exact converts _ evaluated
  · rw [evaluated]

#print axioms checkedIntrinsic_of_eval

/-- Whether `term` evaluates an intrinsic, with or without the check of its operands. -/
private def evaluatesIntrinsic (term : Lean.Expr) : Bool :=
  term.isAppOfArity ``CIL.evalIntrinsic 2 || term.isAppOfArity ``CIL.Safety.checkedIntrinsic 2

open Lean Elab Tactic Meta in
/-- The equations `fact` states about an intrinsic's evaluation, each about the checked result. -/
private def evaluationEquations (fact : Term) : TacticM (Array Expr) := do
  let states (type : Expr) : MetaM Bool := return (type.find? evaluatesIntrinsic).isSome
  unless ← suppliedFactSatisfies fact states do return #[]
  let proof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm fact none
  (← equationConjuncts evaluatesIntrinsic proof).filterMapM fun equation => do
    forallTelescope (← inferType equation) fun variables conclusion => do
      let some (_, evaluation, _) := conclusion.consumeMData.eq? | return none
      if evaluation.isAppOf ``CIL.Safety.checkedIntrinsic then return equation
      -- A conjunct that states a fault has no value, and must not discard the others.
      observing? do
        mkLambdaFVars variables (← mkAppM ``checkedIntrinsic_of_eval #[mkAppN equation variables])

open Lean Elab Tactic Meta in
/-- Rewrite the intrinsic evaluation the goal waits for with a supplied fact that states it, so
    that no `cil_eval` rule evaluates it first. The fact and the goal may spell a literal operand
    in different ways. A fact with an open premise does not apply. A goal that no fact rewrites is
    left untouched. -/
elab "cil_supplied_evaluation " "[" facts:term,* "]" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  for fact in facts.getElems do
    for equation in ← (try evaluationEquations fact catch _ => pure #[]) do
      let saved ← saveState
      try
        let goal ← getMainGoal
        let rewritten ← goal.rewrite target equation (config := { transparency := .instances })
        for premise in rewritten.mvarIds do
          unless ← isProp (← premise.getType) do
            throwError "The operands do not determine a variable of the evaluation fact"
          let side ← `(tactic| cil_checked_side [$facts,*])
          -- Error recovery would admit an open premise, and the fact would apply without it.
          unless (← Tactic.run premise <| Term.withoutErrToSorry <| withoutRecover <|
              evalTactic side).isEmpty do
            throwError "A premise of the evaluation fact is open"
        replaceMainGoal [← goal.replaceTargetEq rewritten.eNew rewritten.eqProof]
        return
      catch _ => saved.restore

/-- Closes a checked intrinsic step: decides availability and the operand count, evaluates with
    the supplied evaluation fact or else the `@[cil_eval]` lemmas and `facts`, then closes the
    residue by `rfl` or the step equations. -/
macro "cil_checked_intrinsic " "[" facts:term,* "]" : tactic =>
  `(tactic| (
    cil_simp_only [CIL.Safety.intrinsicCall, cil_step, cil_guard, CIL.Intrinsic.available, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceLT, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_false, ite_true, List.take_succ_cons, List.take_zero, List.take_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.append_nil,
      List.drop_succ_cons, List.drop_zero, List.drop_nil, CIL.Safety.scalars,
      CIL.Safety.numericValue, Bind.bind, Except.bind, Pure.pure, Except.pure,
      BitVec.ofInt_ofNat, cil_eval, $[$facts:term],*]
    all_goals cil_supplied_evaluation [$[$facts:term],*]
    -- A fact that makes the intrinsic fault leaves no result for this pass to check.
    all_goals cil_try_simp_only [CIL.Safety.checkedIntrinsic, cil_guard, cil_eval,
      List.any_cons, List.any_nil, Bool.false_or, Bool.true_or, Bool.or_false,
      Bool.false_eq_true, ite_false, CIL.Safety.checkedValue, CIL.Safety.numericValue, ite_true,
      Bind.bind, Except.bind, Pure.pure, Except.pure, $[$facts:term],*]
    -- `rfl` would evaluate a residue definitionally and push a value no later fact matches.
    all_goals cil_checked_side [$[$facts:term],*]))

open Lean Meta in
/-- The opcode constructor `op` denotes, when its head reduces to one: a body that picks an
    opcode with a decided `if` would otherwise match no step equation and unfold the whole
    dispatcher. -/
def cilReducedOp? (op : Expr) : MetaM (Option Expr) := do
  let reduced ← whnfD (← instantiateMVars op)
  let some name := reduced.getAppFn.constName? | return none
  let some (.ctorInfo info) := (← getEnv).find? name | return none
  return if info.induct == instructionTypeName then some reduced else none

/-- One checked `step` goal, with facts already normalised: a supplied step fact for the
    fetched op, as given or with its `@[cil_code]` bodies unfolded, or else a strategy chosen
    by opcode and the kind of its supplied operation facts. -/
syntax "cil_checked_step_normalized" "[" term,* "]" : tactic

open Lean Elab Tactic Meta in
/-- The supplied facts that state a `step` result for the goal's op, or for any op. -/
def stepFacts (target : Expr) (facts : Array Term) : TacticM (Array Term) := do
  -- A tactic `have` leaves the target under `mdata`, which `Expr.eq?` does not see through.
  let target := (← instantiateMVars target).consumeMData
  let some (_, lhs, _) := target.eq? | return #[]
  let (action, arity, bodyIndex, opcodeIndex) :=
    if lhs.isAppOfArity ``CIL.Safety.modelStep 6 then (``CIL.Safety.modelStep, 6, 1, 0)
    else (``CIL.Safety.step, 7, 0, 1)
  let some arguments := argumentsOf? lhs action arity | return #[]
  let body := arguments[bodyIndex]!
  let head := (← whnfR arguments[opcodeIndex]!).getAppFn.constName?
  let states (type : Expr) : MetaM Bool := withNewMCtxDepth do
    if isContractHoldsType type then return false
    let openParameters := type.hasMVar
    let (_, _, conclusion) ← forallMetaTelescopeReducing type
    let some (_, factLhs, _) := conclusion.eq? | return false
    let some factArguments := argumentsOf? factLhs action arity | return false
    match (← whnfR factArguments[opcodeIndex]!).getAppFn.constName?, head with
    | some factHead, some goalHead => unless factHead == goalHead do return false
    | _, _ => pure ()
    if openParameters then return true
    -- A named body may need its generated equation unfolded before application.
    let arguments := factArguments.set! bodyIndex body
    withTransparency .instances <| isDefEq (mkAppN factLhs.getAppFn arguments) lhs
  let mut matching := #[]
  for fact in facts do
    if ← suppliedFactSatisfies fact states then
      matching := matching.push fact
    else if ← suppliedFactSatisfies fact (fun type => forallTelescope type fun _ conclusion =>
        pure (conclusion.isAppOfArity ``And 2)) then
      let proof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm fact none
      for part in ← equationConjuncts (·.isAppOfArity action arity) proof do
        if ← states (← inferType part) then
          matching := matching.push (← Term.exprToSyntax part)
  return matching

open Lean Elab Tactic Meta in
/-- The checked shape of a named type operand proves its byte width at a typed step. -/
elab "cil_step_value_size" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let some (_, lhs, _) := target.eq? | throwError "Expected an object size equation"
  let some shape := lhs.app1? ``CIL.ValueShape.size? | throwError "Expected a value shape size"
  let some (.done resolved) ← ResolutionFacts.sharedShape? ``CIL.Method.valueShape shape
    | throwError "No checked shape for the step operand"
  let some proof := resolved.proof? | throwError "Missing value shape proof"
  let sized ← mkCongrArg (mkConst ``CIL.ValueShape.size?) proof
  unless ← withDefault (isDefEq (← inferType sized) target) do
    throwError "The checked shape has a different size"
  (← getMainGoal).assign sized
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- A field or size premise of an operation fact follows from the fetched method's checked shape. -/
elab "cil_step_shape" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some (_, lhs, _) := target.consumeMData.eq? | throwError "Expected a checked shape equation"
  if let some #[body, field] := argumentsOf? lhs ``CIL.Method.fieldShape 2 then
    let some (_, proof) ← fieldShapeKnown? body field | throwError "No checked shape for the field"
    unless ← withDefault (isDefEq (← inferType proof) target) do
      throwError "The field has a different checked shape"
    (← getMainGoal).assign proof
    replaceMainGoal []
  else evalTactic (← `(tactic| cil_step_value_size))

open Lean Elab Tactic Meta in
/-- Close the goal with `fact` after unfolding the named bodies in its type.
    Fails when the supplied normalization does not change the type. -/
def applyUnfoldedStepFact (unfold : Simp.Context) (simprocs : Simp.SimprocsArray) (fact : Term) :
    TacticM Unit := withMainContext do
  let proof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm fact none
  let type ← instantiateMVars (← inferType proof)
  let (result, _) ← simp type unfold simprocs
  if result.expr == type then throwError "The step fact names no body to unfold"
  let proof ← match result.proof? with
    | some eq => mkEqMP eq proof
    | none => mkExpectedTypeHint proof result.expr
  -- Lookup may also unfold a supplied definition inside the body, such as a local initializer.
  let goals ← withDefault <| (← getMainGoal).apply proof
  for goal in goals do
    let remaining ← Tactic.run goal <| evalTactic (← `(tactic| cil_step_shape))
    unless remaining.isEmpty do throwError "The step fact left a premise"
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- Match one dispatch equation, retaining quantified facts and conjunction-wrapped facts. -/
private partial def dispatchFactMatches (wanted : Expr) (function : Name) (type : Expr) :
    MetaM Bool := withNewMCtxDepth do
  if isContractHoldsType type then return false
  let (_, _, conclusion) ← forallMetaTelescopeReducing type
  if let some #[left, right] := argumentsOf? conclusion ``And 2 then
    return (← dispatchFactMatches wanted function left) ||
      (← dispatchFactMatches wanted function right)
  let some (_, lhs, _) := conclusion.consumeMData.eq? | return false
  unless lhs.isAppOf function do return false
  withTransparency .instances <| isDefEq lhs wanted

open Lean Meta in
/-- `stack` with each home among its top `count` entries replaced by the view its slot in
    `locals` holds, as `viewOperands` reads it. A home whose slot is no literal view stays. -/
private partial def viewedOperands (locals : Array (Nat × Expr)) (count : Nat) (stack : Expr) :
    MetaM Expr := do
  if count == 0 then return stack
  let cell ← whnfR stack
  let some #[type, head, tail] := argumentsOf? cell ``List.cons 3 | return stack
  let rest ← viewedOperands locals (count - 1) tail
  let viewed ← do
    let some #[slot] := argumentsOf? (← whnfR head) ``CIL.Safety.Value.spanHome 1 | pure head
    let some index ← evalNat slot | pure head
    let some (_, home) := locals.find? (·.1 == index) | pure head
    let some #[_, _, held] := argumentsOf? (← whnfR home) ``CIL.Safety.LocalSlot.span 3
      | pure head
    let some #[_, view] := argumentsOf? (← whnfR held) ``Option.some 2 | pure head
    pure (mkApp (mkConst ``CIL.Safety.Value.bufferSpan) view)
  return mkApp3 cell.getAppFn type viewed rest

open Lean Meta in
/-- The operands a memory step on `stack` hands `operation`: each home `viewOperands` reads
    stands for the view its slot of the literal `frame` holds. A stack without a home is
    returned unchanged. -/
def viewedStack (frame operation stack : Expr) : MetaM Expr := do
  if (stack.find? (·.isConstOf ``CIL.Safety.Value.spanHome)).isNone then return stack
  let count := mkApp (mkConst ``CIL.Safety.viewOperandCount) operation
  let some count ← evalNat (← whnfD count) | return stack
  let some #[_, locals, _, _, _] := argumentsOf? (← whnfR frame) ``CIL.Safety.Frame.mk 5
    | return stack
  viewedOperands (← listEntries locals) count stack

open Lean Elab Tactic Meta in
/-- Supplied dispatch facts for this operation, stack and memory, including facts inside a
    conjunction. Matching fresh quantified variables never instantiates the caller's goal. -/
def dispatchFacts (step : Expr) (function : Name) (facts : Array Term) :
    TacticM (Array Term) := do
  if facts.isEmpty then return #[]
  let wanted ← if function == ``CIL.Safety.instruction then do
      let some #[_, opcode, _, _, _, stack, memory] := argumentsOf? step ``CIL.Safety.step 7
        | return #[]
      mkAppM function #[← whnfR opcode, stack, memory]
    else do
      let some #[model, body, pc, frame, stack, memory] :=
        argumentsOf? step ``CIL.Safety.modelStep 6 | return #[]
      let some #[_, value] := argumentsOf? model ``Option.some 2 | return #[]
      let some #[operand] := argumentsOf? value ``CIL.RuntimeModel.memory 1 | return #[]
      let operands ← viewedStack frame operand stack
      if function == ``CIL.Safety.staticInstruction then
        mkAppM function #[body, pc, operand, operands, memory]
      else mkAppM function #[operand, operands, memory]
  facts.filterM (suppliedFactSatisfies · (dispatchFactMatches wanted function))

open Lean Elab Tactic Meta in
/-- Resolve `body.staticAt pc = some descriptor` without traversing large static byte literals,
    falling back to `@[cil_code]` simplification or direct reduction when needed. -/
def resolveStaticSite? (body pc : Expr) : TacticM (Option (Expr × Expr)) := withMainContext do
  let read := mkApp2 (mkConst ``CIL.Method.staticAt) body pc
  if let some pcNat ← getNatValue? (← whnf pc) then
    -- Check `cil_resolution_facts`'s pre-proved `body_staticAt{pc}` first so the kernel does not
    -- linearly scan `body.staticSites` on large tables, while never unfolding byte literals.
    let env ← getEnv
    let bodyC := body.consumeMData
    let bodyHead := bodyC.getAppFn
    let bodyArgs := bodyC.getAppArgs
    let rec tryStaticThm (thmName : Name) (lvls : List Level) (appArgs : Array Expr) :
        MetaM (Option (Expr × Expr)) := do
      if !env.contains thmName then return none
      let candidate := mkAppN (mkConst thmName lvls) appArgs
      let cType ← try inferType candidate catch _ => return none
      let some (_, fl, fr) := (← instantiateMVars cType).consumeMData.eq? | return none
      let some #[_, descExpr] := argumentsOf? (← whnfR fr) ``Option.some 2 | return none
      if ← withNewMCtxDepth (isDefEq fl read) then
        return some (descExpr, candidate)
      return none
    if let .const bName bLvls := bodyHead then
      if let some found ← tryStaticThm (bName.appendAfter s!"_staticAt{pcNat}") bLvls bodyArgs then
        return some found
      if bodyArgs.isEmpty then
        if let some (.defnInfo info) := env.find? bName then
          if let .const aName aLvls := info.value.consumeMData then
            if let some found ← tryStaticThm (aName.appendAfter s!"_staticAt{pcNat}") aLvls #[] then
              return some found
    -- Head-only lookup on `body.staticSites` avoids descending into 512-byte `bytes` literals.
    let sitesExpr? : Option Expr ← do
      let mut b := body.consumeMData
      for _ in [:4] do
        if b.isAppOf ``CIL.Method.mk then break
        if let some u ← unfoldDefinition? b then b := u.consumeMData else break
      let raw := mkApp (mkConst ``CIL.Method.staticSites) b
      match ← reduceProj? raw with
      | some v => pure (some v)
      | none =>
        if b.isAppOf ``CIL.Method.mk then pure (some (← whnf raw)) else pure none
    if let some sitesExpr := sitesExpr? then
      for (_, entry) in ← (try listEntries sitesExpr catch _ => pure #[]) do
        let entryW ← whnfR entry
        if let some #[_, _, sitePc, descExpr] := argumentsOf? entryW ``Prod.mk 4 then
          if (← getNatValue? (← whnf sitePc)) == some pcNat then
            let rhs := mkApp2 (mkConst ``Option.some [Level.zero])
              (mkConst ``CIL.StaticDescriptor) descExpr
            let eqType ← mkEq read rhs
            let savedR ← saveState
            try
              if ← withDefault (withNewMCtxDepth (isDefEq read rhs)) then
                let proof ← mkExpectedTypeHint (← mkEqRefl read) eqType
                return some (descExpr, proof)
            catch _ => pure ()
            savedR.restore
  let normalize ← `(tactic| simp only [cil_code])
  let { ctx, simprocs, .. } ← mkSimpContext normalize (eraseLocal := false)
  let (result, _) ← simp read ctx simprocs
  if result.expr.isAppOfArity ``Option.some 2 then
    return some (result.expr.getArg! 1, ← result.getProof)
  let bodyI ← instantiateMVars body
  let pcI ← instantiateMVars pc
  if bodyI.hasFVar || pcI.hasFVar then return none
  let evaluated ← withDefault <| whnf read
  if evaluated.isAppOfArity ``Option.some 2 then
    let proof ← mkExpectedTypeHint (← mkEqRefl read) (← mkEq read evaluated)
    return some (evaluated.getArg! 1, proof)
  return none

open Lean Elab Tactic Meta in
/-- The result of a static read at `pc` of a named or closed body, from the body's static site
    table: an initialized load's value, or an address's storage reference. Nothing for a pc
    without a site entry or an opaque value, which a caller's fact must give. -/
def stepStaticFact? (body pc memory : Expr) (load : Bool) : TacticM (Option Expr) :=
    withMainContext do
  let some (_, siteProof) ← resolveStaticSite? body pc | return none
  let site ← Term.exprToSyntax siteProof
  let memory ← Term.exprToSyntax memory
  let fact ← if load then
      `(CIL.Safety.staticLoad_initialized (memory := $memory) $site rfl rfl rfl)
    else `(CIL.Safety.staticAddress_site (memory := $memory) $site)
  let saved ← saveState
  try
    let proof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm fact none
    let proof ← instantiateMVars proof
    if proof.hasMVar then saved.restore; return none
    return some proof
  catch _ => saved.restore; return none

open Lean Meta in
/-- Expose a concrete stack spine without reducing the values carried by its cells. -/
private partial def exposeStackSpine (stack : Expr) : MetaM Expr := withIncRecDepth do
  let reduced ← whnfD stack
  if reduced.isAppOfArity ``List.nil 1 then return reduced
  unless reduced.isAppOfArity ``List.cons 3 do return stack
  let .app withHead tail := reduced | return stack
  return mkApp withHead (← exposeStackSpine tail)

open Lean Elab Tactic Meta in
/-- A caller's equation (in `facts` or local context) for the exact link or model lookup of the
    current instruction. -/
private def suppliedReadFact? (read : Expr) (facts : Array Term) : TacticM (Option Expr) := do
  for fact in facts do
    if ← suppliedFactSatisfies fact fun type => do
      let some (_, lhs, _) := type.consumeMData.eq? | return false
      unless lhs.getAppFn == read.getAppFn do return false
      withNewMCtxDepth <| withDefault <| isDefEq lhs read
    then
      return some (← Term.withoutErrToSorry (Term.elabTerm fact none))
  let readHead := read.getAppFn
  let readArity := read.getAppNumArgs
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let rawType := declaration.type.consumeMData
    let type ← if rawType.hasMVar then
        pure (← instantiateMVars rawType).consumeMData
      else pure rawType
    let some (_, lhs, _) := type.eq? | continue
    unless lhs.getAppFn == readHead && lhs.getAppNumArgs == readArity do continue
    if ← withNewMCtxDepth <| withDefault <| isDefEq lhs read then
      return some declaration.toExpr
  return none

open Lean Elab Tactic Meta in
/-- A proof of `body.linkAt pc = link`, the link a call-family step reads, with `link` a
    constructor: a literal body's by evaluation, a named body's by its `@[cil_code]` fact and link
    definition (including through a `bind_method` alias), and a named body without one by
    evaluating its table or reading a matching local/supplied fact. -/
def stepLinkFact? (body pc : Expr) (facts : Array Term := #[]) : TacticM (Option Expr) :=
    withMainContext do
  let read := mkApp2 (mkConst ``CIL.Method.linkAt) body pc
  let byEvaluation (link : Expr) : TacticM Expr := do
    mkExpectedTypeHint (← mkEqRefl read) (← mkEq read link)
  if let some link ← literalLink? read then return some (← byEvaluation link)
  if (← instantiateMVars body).isAppOf ``CIL.Method.mk then return ← suppliedReadFact? read facts
  let normalize ← `(tactic| simp only [cil_code])
  let { ctx, simprocs, .. } ← mkSimpContext normalize (eraseLocal := false)
  let (result, _) ← simp read ctx simprocs
  let link ← whnfR result.expr
  if link.isAppOfArity ``Option.some 2 || link.isAppOfArity ``Option.none 1 then
    -- A fact proved by `rfl` rewrites without a proof term; the hint restores the read it states.
    return some (← mkExpectedTypeHint (← result.getProof) (← mkEq read result.expr))
  -- Unfold a single `bind_method` alias (`def alias := Extracted.methodN`) to reach its `cil_code`
  -- link facts without depending on the method index in user code.
  if let some bodyName := (← instantiateMVars body).constName? then
    if let some (.defnInfo info) := (← getEnv).find? bodyName then
      if info.value.isConst then
        let aliased := mkApp2 (mkConst ``CIL.Method.linkAt) info.value pc
        let (aliasResult, _) ← simp aliased ctx simprocs
        let aliasLink ← whnfR aliasResult.expr
        if aliasLink.isAppOfArity ``Option.some 2 || aliasLink.isAppOfArity ``Option.none 1 then
          return some (← mkExpectedTypeHint (← aliasResult.getProof)
            (← mkEq read aliasResult.expr))
  -- Facts cover every extracted call site, so only a hand-written table is evaluated here.
  let link ← withDefault <| whnf read
  match_expr link with
  | Option.none _ => return some (← byEvaluation link)
  | Option.some _ value =>
    let value ← withDefault <| whnf value
    unless value.getAppFn.isConst do return ← suppliedReadFact? read facts
    return some (← byEvaluation (mkApp2 (mkConst ``Option.some [Level.zero])
      (mkConst ``CIL.Link) value))
  | _ => suppliedReadFact? read facts

open Lean Meta in
/-- Whether `fact` is an equation whose right side is `none`: a link fact for a pc with no link,
    or a model fact for a method with no runtime model. -/
def statesNone (fact : Expr) : MetaM Bool :=
  return ((← inferType fact).eq?.map (·.2.2.isAppOf ``Option.none)).getD false

open Lean Elab Tactic Meta in
/-- The runtime model of a call of `method` in `body` as a fact: the `cil_runtime_models` fact
    of a named body, a matching local/supplied fact, or direct evaluation of `runtimeModel` when
    no pre-generated `methodN_modelK` theorem is in scope. -/
def stepModelFact? (body method : Expr) (opcode := ``CIL.CallOpcode.call)
    (facts : Array Term := #[]) : TacticM (Option Expr) := withMainContext do
  let read := mkApp3 (mkConst ``CIL.Extraction.runtimeModel)
    (mkApp (mkConst ``CIL.Method.environment) body) (mkConst opcode) method
  if let some supplied ← suppliedReadFact? read facts then return some supplied
  let normalize ← `(tactic| simp only [cil_code, CIL.Safety.reduceRuntimeModel])
  let { ctx, simprocs, .. } ← mkSimpContext normalize (eraseLocal := false)
  let (result, _) ← simp read ctx simprocs
  let model ← whnfR result.expr
  if model.isAppOfArity ``Option.some 2 || model.isAppOfArity ``Option.none 1 then
    return some (← mkExpectedTypeHint (← result.getProof) (← mkEq read result.expr))
  -- Only evaluate `runtimeModel` directly when both the body and callee reference are closed;
  -- an abstract body variable cannot reduce and would unfold the model tables uselessly.
  if (← instantiateMVars body).hasFVar || (← instantiateMVars method).hasFVar then
    return none
  let evaluated ← withDefault <| whnf read
  match_expr evaluated with
  | Option.none _ =>
    return some (← mkExpectedTypeHint (← mkEqRefl read) (← mkEq read evaluated))
  | Option.some _ value =>
    let value ← withDefault <| whnf value
    unless value.getAppFn.isConst do return none
    let rhs := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``CIL.RuntimeModel) value
    return some (← mkExpectedTypeHint (← mkEqRefl read) (← mkEq read rhs))
  | _ => return none

/-- Opcodes whose step reads the body's link at the step's pc. -/
def linkedOpcodes : List Lean.Name :=
  [``CIL.Instruction.call, ``CIL.Instruction.callvirt,
    ``CIL.Instruction.newobj, ``CIL.Instruction.calli]

open Lean Meta in
/-- The method a call's link fact names and the one the call's stated `result` enters, when both
    are numerals and differ. No such step exists, because a call enters the method it links. -/
private def calleeMismatch? (linked result : Expr) : MetaM (Option (Nat × Nat)) := do
  let some #[_, _, action] := argumentsOf? result ``Except.ok 3 | return none
  let some #[entered, _, _, _] := argumentsOf? action ``FrameAction.call 4 | return none
  let some entered ← getNatValue? entered | return none
  let some (_, _, stated) := (← inferType linked).consumeMData.eq? | return none
  let some #[_, link] := argumentsOf? stated ``Option.some 2 | return none
  let some #[callee] := argumentsOf? link ``CIL.Link.direct 1 | return none
  let some callee ← getNatValue? callee | return none
  return if callee == entered then none else some (callee, entered)

open Lean Elab Tactic in
/-- The targets of the open goals. -/
private def openTargets : TacticM (Array Expr) := do
  (← getGoals).toArray.mapM fun goal => do instantiateMVars (← goal.getType)

/-- Whether `target` reads the link of a pc, which a link fact can then rewrite. -/
private def readsLink (target : Lean.Expr) : Bool :=
  (target.find? (·.isConstOf ``CIL.Method.linkAt)).isSome

open Lean Elab Tactic Meta in
/-- Whether the statement of `fact` reads a link, so that a link fact can discharge a premise of
    it. A fact that states the link itself does not count, and one that does not elaborate on its
    own does. -/
private def factReadsLink (fact : Term) : TacticM Bool := do
  let saved ← saveState
  try
    let proof ← Term.withoutErrToSorry (Term.elabTerm fact none)
    let type := (← instantiateMVars (← inferType proof)).consumeMData
    if let some (_, link, value) := type.eq? then
      if link.isAppOf ``CIL.Method.linkAt then return readsLink value
    return readsLink type
  catch _ => return true
  finally saved.restore

open Lean Elab Tactic Meta in
/-- Apply a supplied step fact at the current instruction, unfolding named bodies as needed. -/
private def applyCheckedStepFact (facts : Array Term) : TacticM Bool := do
  -- A lookup can expose either a named body or its literal. A fact about the named body
  -- matches the literal after unfolding its cil_code definitions.
  let candidates ← stepFacts (← getMainTarget) facts
  for fact in candidates do
    let saved ← saveState
    try
      evalTactic (← `(tactic| cil_strict
        ((with_reducible_and_instances apply $fact) <;> cil_step_shape)))
      return true
    catch _ => saved.restore
  if !candidates.isEmpty then
    let normalize ← `(tactic| simp only [cil_code])
    let { ctx, simprocs, .. } ← mkSimpContext normalize (eraseLocal := false)
    for fact in candidates do
      let saved ← saveState
      try
        applyUnfoldedStepFact ctx simprocs fact
        return true
      catch _ => saved.restore
  return false

open Lean Elab Tactic Meta in
/-- Whether `val` is a `.scalar` whose constructor has no unspecified vector bits, so
    `Value.hasUnspecified val = false` and `callArgument frame memory val = .ok val` hold by `rfl`
    without inspecting the payload expression. -/
private def isKnownScalarValue (val : Expr) : Bool :=
  match argumentsOf? val.consumeMData ``Value.scalar 1 with
  | some #[sv] =>
    let head := sv.consumeMData.getAppFn.constName?.getD .anonymous
    head == ``CIL.Value.i8 || head == ``CIL.Value.i32 || head == ``CIL.Value.i64 ||
      head == ``CIL.Value.v128 || head == ``CIL.Value.v256 || head == ``CIL.Value.v512
  | _ => false

open Lean Meta in
/-- Evaluate a literal `Nat` or small sum of literal `Nat`s (such as `1 + 1`) without `whnf`. -/
private partial def evalSmallNat? (e : Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData
  if let some n ← getNatValue? e then return some n
  if let some #[_, _, _, _, a, b] := argumentsOf? e ``HAdd.hAdd 6 then
    if let (some na, some nb) := (← evalSmallNat? a, ← evalSmallNat? b) then
      return some (na + nb)
  if let some #[a, b] := argumentsOf? e ``Nat.add 2 then
    if let (some na, some nb) := (← evalSmallNat? a, ← evalSmallNat? b) then
      return some (na + nb)
  return none

open Lean Meta in
/-- Evaluate a literal `String` or small concatenation of string/nat literals without `whnf`. -/
private partial def evalSimpleString? (e : Expr) : MetaM (Option String) := do
  let e := e.consumeMData
  if let .lit (.strVal s) := e then return some s
  if let some #[inner] := argumentsOf? e ``CIL.Extraction.ClassName.ofText 1 then
    return ← evalSimpleString? inner
  if let some #[ty, _, val] := argumentsOf? e ``ToString.toString 3 then
    if ty.consumeMData.isConstOf ``String then
      return ← evalSimpleString? val
    if ty.consumeMData.isConstOf ``Nat then
      return (← evalSmallNat? val).map toString
  if let some #[_, _, _, _, a, b] := argumentsOf? e ``HAppend.hAppend 6 then
    if let (some sa, some sb) := (← evalSimpleString? a, ← evalSimpleString? b) then
      return some (sa ++ sb)
  if let some #[a, b] := argumentsOf? e ``String.append 2 then
    if let (some sa, some sb) := (← evalSimpleString? a, ← evalSimpleString? b) then
      return some (sa ++ sb)
  return none

open Lean Elab Tactic Meta in
/-- Direct step fast path for scalar `ldarg` and all-scalar direct `call` that avoids traversing
    deep stack expressions with `simp` when the step equations hold by reflexivity or a supplied
    link/access fact. -/
private def tryDirectScalarStep (step targetRhs : Expr) (facts : Array Term) :
    TacticM Bool := do
  let some #[body, op, pc, args, frame, stack, memory] :=
      argumentsOf? step ``CIL.Safety.step 7 | return false
  let opC := op.consumeMData
  if let some #[idxExpr] := argumentsOf? opC ``CIL.Instruction.ldarg 1 then
    let some idx ← evalSmallNat? idxExpr | return false
    let some pcNat ← evalSmallNat? pc | return false
    let mut cur := args.consumeMData
    let mut i := 0
    while i < idx do
      let some #[_, _, tl] := argumentsOf? cur ``List.cons 3 | return false
      cur := tl.consumeMData
      i := i + 1
    let some #[_, argVal, _] := argumentsOf? cur ``List.cons 3 | return false
    let refl (ty val : Expr) : Expr :=
      mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty val
    let pcNext := mkNatLit (pcNat + 1)
    let plainAccess := mkApp (mkConst ``CIL.ArgumentAccess.value)
      (mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``CIL.NarrowKind))
    -- By reflexivity the kernel walks the declared parameters up to the index at each load.
    let plainAccessProof? : TacticM (Option Expr) := do
      if let some fact ← ResolutionFacts.argumentFact? body idxExpr then
        let some (_, _, access) := (← inferType fact).eq? | return none
        return if ← isDefEq access plainAccess then some fact else none
      let access := mkApp2 (mkConst ``CIL.Method.argumentAccess) body idxExpr
      return if ← isDefEq access plainAccess then
        some (refl (mkConst ``CIL.ArgumentAccess) plainAccess) else none
    let atArgRhs := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Value) argVal
    let optValTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Value)
    let outAction := mkApp4 (mkConst ``FrameAction.next)
      pcNext (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Value) argVal stack)
      frame memory
    let outOk := mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
      (mkConst ``ExecutionFault) (mkConst ``FrameAction) outAction
    if isKnownScalarValue argVal then
      let some #[sv] := argumentsOf? argVal.consumeMData ``Value.scalar 1 | return false
      let saved ← saveState
      try
        let some access ← plainAccessProof? | saved.restore; return false
        let proof := mkAppN (mkConst ``CIL.Safety.step_ldarg_scalar)
          #[body, pc, args, frame, memory, idxExpr, stack, sv, pcNext,
            access,
            refl optValTy atArgRhs,
            refl (mkConst ``Bool) (mkConst ``Bool.true),
            refl (mkConst ``Nat) pcNext]
        if ← isDefEq targetRhs outOk then
          (← getMainGoal).assign proof
          return true
        saved.restore
        return false
      catch _ =>
        saved.restore
        return false
    let refSpec? : Option (Name × Expr) :=
      match argumentsOf? argVal.consumeMData ``Value.reference 1 with
      | some #[mr] =>
        (argumentsOf? mr.consumeMData ``ManagedReference.address 1).map fun a =>
          (``CIL.Safety.step_ldarg_reference, a[0]!)
      | _ =>
        match argumentsOf? argVal.consumeMData ``Value.readOnlyReference 1 with
        | some #[mr] =>
          (argumentsOf? mr.consumeMData ``ManagedReference.address 1).map fun a =>
            (``CIL.Safety.step_ldarg_readOnlyReference, a[0]!)
        | _ => none
    if let some (lemmaName, refExpr) := refSpec? then
      let lctx ← getLCtx
      let mut formProof? : Option Expr := none
      for fact in facts do
        let declTypeAndExpr? : Option (Expr × Expr) ←
          if fact.raw.isIdent then
            pure ((lctx.findFromUserName? fact.raw.getId).map fun d => (d.type, d.toExpr))
          else if fact.raw.isOfKind ``Lean.Parser.Term.syntheticHole then
            let savedFact ← saveState
            try
              let e ← instantiateMVars (← Term.withoutErrToSorry (Term.elabTerm fact none))
              let t ← inferType e
              pure (some (t, e))
            catch _ =>
              savedFact.restore
              pure none
          else
            pure none
        let some (rawType, factExpr) := declTypeAndExpr? | continue
        if let some (_, fl, fr) := (← instantiateMVars rawType).consumeMData.eq? then
          if let some #[fm, frRef] := argumentsOf? fl.consumeMData ``CIL.Safety.form 2 then
            if let some #[_, _, okRef] := argumentsOf? fr.consumeMData ``Except.ok 3 then
              let memOk ← do
                if ← exprMemEq fm memory then pure true
                else exprMemEq (peelActivations fm).1 (peelActivations memory).1
              if memOk && (← withNewMCtxDepth (isDefEq frRef refExpr)) &&
                  (← withNewMCtxDepth (isDefEq okRef refExpr)) then
                formProof? := some factExpr
                break
      let some formProof := formProof? | return false
      let saved ← saveState
      try
        let some access ← plainAccessProof? | saved.restore; return false
        let proof := mkAppN (mkConst lemmaName)
          #[body, pc, args, frame, memory, idxExpr, stack, refExpr, pcNext,
            access,
            refl optValTy atArgRhs,
            formProof,
            refl (mkConst ``Nat) pcNext]
        if ← isDefEq targetRhs outOk then
          (← getMainGoal).assign proof
          return true
        saved.restore
        return false
      catch _ =>
        saved.restore
        return false
    return false
  if let some #[methodRef, prefixes] := argumentsOf? opC ``CIL.Instruction.call 2 then
    -- Preserve priority of an explicit `instruction (.call ..)` equation in `facts`.
    if !facts.isEmpty && !(← dispatchFacts step ``CIL.Safety.instruction facts).isEmpty then
      return false
    let saved ← saveState
    try
      let plainLhs := mkApp (mkConst ``CIL.CallPrefixes.tail) prefixes
      unless ← isDefEq plainLhs (mkConst ``Bool.false) do
        saved.restore
        return false
      let arityVal ← whnf (mkApp (mkConst ``CIL.Extraction.MethodRef.argumentCount) methodRef)
      let some arity ← getNatValue? arityVal | saved.restore; return false
      let mut cur := (← exposeStackSpine stack).consumeMData
      let mut revArgs : Array Expr := #[]
      for _ in [:arity] do
        let some #[_, hd, tl] := argumentsOf? cur ``List.cons 3
          | saved.restore; return false
        unless isKnownScalarValue hd do
          saved.restore
          return false
        revArgs := revArgs.push hd
        cur := tl.consumeMData
      let rest := cur
      let mut rawList := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Value)
      for item in revArgs do
        rawList := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Value) item rawList
      let linkLhs := mkApp2 (mkConst ``CIL.Method.linkAt) body pc
      let refl (ty val : Expr) : Expr :=
        mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ty val
      let mut calleeAndProof? : Option (Expr × Expr) := none
      let lctx ← getLCtx
      for fact in facts do
        if !fact.raw.isIdent then continue
        let some d := lctx.findFromUserName? fact.raw.getId | continue
        if let some (_, fl, fr) := (← instantiateMVars d.type).consumeMData.eq? then
          if fl.isAppOfArity ``CIL.Method.linkAt 2 then
            if let some #[_, linkInner] := argumentsOf? fr.consumeMData ``Option.some 2 then
              if let some #[calleeExpr] :=
                  argumentsOf? (← whnf linkInner).consumeMData ``CIL.Link.direct 1 then
                if ← withNewMCtxDepth (isDefEq fl linkLhs) then
                  calleeAndProof? := some (calleeExpr, d.toExpr)
                  break
      if calleeAndProof?.isNone then
        if let some pcNat ← evalSmallNat? pc then
          let bodyC := body.consumeMData
          let env ← getEnv
          let bodyHead := bodyC.getAppFn
          let bodyArgs := bodyC.getAppArgs
          let rec tryLinkThm (thmName : Name) (lvls : List Level) (appArgs : Array Expr) :
              MetaM (Option (Expr × Expr)) := do
            if !env.contains thmName then return none
            let candidate := mkAppN (mkConst thmName lvls) appArgs
            let cType ← try inferType candidate catch _ => return none
            let some (_, fl, fr) := (← instantiateMVars cType).consumeMData.eq? | return none
            let some #[_, linkInner] := argumentsOf? (← whnfR fr) ``Option.some 2 | return none
            let some #[calleeExpr] :=
                argumentsOf? (← whnf linkInner).consumeMData ``CIL.Link.direct 1 | return none
            if ← withNewMCtxDepth (isDefEq fl linkLhs) then
              return some (calleeExpr, candidate)
            return none
          if let .const bName bLvls := bodyHead then
            calleeAndProof? ← tryLinkThm (bName.appendAfter s!"_link{pcNat}") bLvls bodyArgs
            if calleeAndProof?.isNone && bodyArgs.isEmpty then
              if let some (.defnInfo info) := env.find? bName then
                if let .const aName aLvls := info.value.consumeMData then
                  calleeAndProof? ← tryLinkThm (aName.appendAfter s!"_link{pcNat}") aLvls #[]
      if calleeAndProof?.isNone then
        let optLinkTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``CIL.Link)
        let linkVal ← whnf linkLhs
        if let some #[_, linkInner] := argumentsOf? linkVal ``Option.some 2 then
          if let some #[calleeExpr] :=
              argumentsOf? (← whnf linkInner).consumeMData ``CIL.Link.direct 1 then
            let calleeClean := match ← getNatValue? (← whnf calleeExpr) with
              | some n => mkNatLit n
              | none => calleeExpr
            let linkRhs := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``CIL.Link)
              (mkApp (mkConst ``CIL.Link.direct) calleeClean)
            calleeAndProof? := some (calleeClean, refl optLinkTy linkRhs)
      let some (calleeExpr, linkProof) := calleeAndProof? | saved.restore; return false
      let listValTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Value)
      let checkedResTy := mkApp2 (mkConst ``Except [Level.zero, Level.zero])
        (mkConst ``ExecutionFault) listValTy
      let checkedOk := mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
        (mkConst ``ExecutionFault) listValTy rawList
      let proof := mkAppN (mkConst ``CIL.Safety.step_call_direct_of_checked)
        #[body, pc, args, frame, memory, methodRef, prefixes, calleeExpr, rawList, rawList, rest,
          refl (mkConst ``Bool) (mkConst ``Bool.false),
          refl (mkConst ``Nat) (mkNatLit arity),
          linkProof,
          refl checkedResTy checkedOk,
          refl (mkConst ``Bool) (mkConst ``Bool.false)]
      let outAction := mkApp4 (mkConst ``FrameAction.call) calleeExpr rawList rest memory
      let outOk := mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
        (mkConst ``ExecutionFault) (mkConst ``FrameAction) outAction
      if ← isDefEq targetRhs outOk then
        (← getMainGoal).assign proof
        return true
      saved.restore
      return false
    catch _ =>
      saved.restore
      return false
  return false

open Lean Elab Tactic Meta in
/-- Direct local-slot resolution for `ldloc`, `ldloca`, `stloc` (and homed `ldarg`/`ldarga`/
    `starg`) when `frame` is folded (such as `opEntry.frame ...`). Resolves `frame.locals[idx]?`
    via `whnf` while keeping `frame` folded in the continuation. -/
private def tryFoldedFrameLocalStep (step : Expr) (facts : Array Term) : TacticM Bool := do
  let some #[body, op, pc, args, frame, stack, memory] :=
      argumentsOf? step ``CIL.Safety.step 7 | return false
  if frame.consumeMData.isAppOf ``Frame.mk then return false
  let opC := op.consumeMData
  let resolved? : Option (Nat × Expr × Option Expr) ← do
    if let some #[idx] := argumentsOf? opC ``CIL.Instruction.ldloc 1 then
      pure (some (0, idx, none))
    else if let some #[idx] := argumentsOf? opC ``CIL.Instruction.ldloca 1 then
      pure (some (1, idx, none))
    else if let some #[idx] := argumentsOf? opC ``CIL.Instruction.stloc 1 then
      pure (some (2, idx, none))
    else
      let argKind? : Option (Nat × Expr × Name) :=
        if let some #[idx] := argumentsOf? opC ``CIL.Instruction.ldarg 1 then
          some (0, idx, ``CIL.Safety.step_ldarg_home_ldloc)
        else if let some #[idx] := argumentsOf? opC ``CIL.Instruction.ldarga 1 then
          some (1, idx, ``CIL.Safety.step_ldarga_home_ldloca)
        else if let some #[idx] := argumentsOf? opC ``CIL.Instruction.starg 1 then
          some (2, idx, ``CIL.Safety.step_starg_home_stloc)
        else none
      match argKind? with
      | none => pure none
      | some (k, argIdx, bridgeName) =>
        let accW ← whnf (mkApp2 (mkConst ``CIL.Method.argumentAccess) body argIdx)
        match argumentsOf? accW.consumeMData ``CIL.ArgumentAccess.home 1 with
        | some #[slotIdx] =>
          let reflAcc := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero])
            (mkConst ``CIL.ArgumentAccess) (mkApp (mkConst ``CIL.ArgumentAccess.home) slotIdx)
          if k == 2 then
            let stackW ← exposeStackSpine stack
            match argumentsOf? stackW.consumeMData ``List.cons 3 with
            | some #[_, val, rest] =>
              let bridge := mkAppN (mkConst bridgeName)
                #[body, pc, args, frame, memory, argIdx, val, rest, slotIdx, reflAcc]
              pure (some (k, slotIdx, some bridge))
            | _ => pure none
          else
            let bridge := mkAppN (mkConst bridgeName)
              #[body, pc, args, frame, memory, argIdx, stack, slotIdx, reflAcc]
            pure (some (k, slotIdx, some bridge))
        | _ => pure none
  let some (kind, idxExpr, homeBridge?) := resolved? | return false
  let some idx ← evalSmallNat? idxExpr | return false
  let frameW ← whnf frame
  let some #[_, localsExpr, _, _, _] := argumentsOf? frameW.consumeMData ``Frame.mk 5
    | return false
  let mut curLocals := localsExpr
  let mut slot? : Option Expr := none
  for i in [:idx + 1] do
    let curW ← whnf curLocals
    let some #[_, hd, tl] := argumentsOf? curW.consumeMData ``List.cons 3 | break
    if i == idx then slot? := some hd
    curLocals := tl
  let some slot := slot? | return false
  let isBytesSlot := slot.consumeMData.isAppOfArity ``LocalSlot.bytes 2
  if isBytesSlot && (kind == 0 || kind == 2) then
    let heads := if kind == 0 then #[``CIL.Safety.loadLocal, ``CIL.Safety.read]
      else #[``CIL.Safety.storeLocal, ``CIL.Safety.write]
    let lctx ← getLCtx
    let mut hasRelevantFact := false
    for f in facts do
      if f.raw.isIdent then
        let some d := lctx.findFromUserName? f.raw.getId | continue
        let dt := (← instantiateMVars d.type).consumeMData
        if let some (_, lhs, _) := dt.eq? then
          if let some h := lhs.consumeMData.getAppFn.constName? then
            if heads.contains h then
              hasRelevantFact := true
              break
      else
        hasRelevantFact := true
        break
    unless hasRelevantFact do return false
  let optSlotTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``LocalSlot)
  let someSlot := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``LocalSlot) slot
  let reflAtSlot := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) optSlotTy someSlot
  let rec finishWith (stepEq : Expr) : TacticM Bool := do
    let combined ← match homeBridge? with
      | some bridge => mkEqTrans bridge stepEq
      | none => pure stepEq
    let saved ← saveState
    try
      let eqTerm ← Term.exprToSyntax combined
      Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
        refine Eq.trans $eqTerm ?_
        cil_try_simp_only [cil_guard, cil_checked, cil_side, $[$facts:term],*]
        all_goals ((repeat constructor) <;> rfl))))
      return true
    catch _ =>
      saved.restore
      return false
  if kind == 0 then
    let stepEq := mkAppN (mkConst ``CIL.Safety.step_ldloc_slot_eq)
      #[body, pc, args, frame, memory, idxExpr, stack, slot, reflAtSlot]
    return ← finishWith stepEq
  if kind == 1 then
    let stepEq := mkAppN (mkConst ``CIL.Safety.step_ldloca_slot_eq)
      #[body, pc, args, frame, memory, idxExpr, stack, slot, reflAtSlot]
    return ← finishWith stepEq
  let stackW ← exposeStackSpine stack
  let some #[_, val, rest] := argumentsOf? stackW.consumeMData ``List.cons 3 | return false
  -- First try `step_stloc_slot_same_eq` so byte-homed stores keep `frame` folded.
  let savedSame ← saveState
  try
    let afterMVar ← mkFreshExprMVar (some (mkConst ``Memory))
    let storeGoalTy ← mkEq
      (mkApp3 (mkConst ``CIL.Safety.storeLocal) memory slot val)
      (mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
        (mkConst ``ExecutionFault)
        (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``LocalSlot) (mkConst ``Memory))
        (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
          (mkConst ``LocalSlot) (mkConst ``Memory) slot afterMVar))
    let storeMVar ← mkFreshExprMVar (some storeGoalTy)
    let rem ← Tactic.run storeMVar.mvarId! do
      Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
        cil_try_simp_only [cil_guard, cil_checked, cil_side, $[$facts:term],*]
        all_goals ((repeat constructor) <;> rfl))))
    if rem.isEmpty then
      let afterVal ← instantiateMVars afterMVar
      let storeProof ← instantiateMVars storeMVar
      if !afterVal.hasMVar && !storeProof.hasMVar then
        let stepEq := mkAppN (mkConst ``CIL.Safety.step_stloc_slot_same_eq)
          #[body, pc, args, frame, memory, idxExpr, val, rest, slot, afterVal,
            reflAtSlot, storeProof]
        if ← finishWith stepEq then return true
    savedSame.restore
  catch _ =>
    savedSame.restore
  if isBytesSlot then return false
  let stepEq := mkAppN (mkConst ``CIL.Safety.step_stloc_slot_eq)
    #[body, pc, args, frame, memory, idxExpr, val, rest, slot, reflAtSlot]
  finishWith stepEq

open Lean Elab Tactic Meta in
/-- Discharge `body.valueShape ty = expected` without running linear `.default` `assumption`
    over unrelated hypotheses: try `ResolutionFacts.sharedShape?` first, then only local
    hypotheses whose LHS is `CIL.Method.valueShape`, then `rfl`. -/
elab "cil_value_shape" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let target ← Lean.instantiateMVars (← goal.getType)
  if let some (_, lhs, rhs) := target.consumeMData.eq? then
    if lhs.consumeMData.isAppOfArity ``CIL.Method.valueShape 2 then
      if let some (.done shared) ←
          ResolutionFacts.sharedShape? ``CIL.Method.valueShape lhs.consumeMData then
        if let some prf := shared.proof? then
          let prfTy ← Lean.instantiateMVars (← Lean.Meta.inferType prf)
          if ← Lean.Meta.isDefEq prfTy target then
            goal.assign prf
            Lean.Elab.Tactic.replaceMainGoal []
            return
      for decl in ← Lean.getLCtx do
        if decl.isImplementationDetail then continue
        let dt := (← Lean.instantiateMVars decl.type).consumeMData
        if dt.eq?.any (·.2.1.consumeMData.isAppOf ``CIL.Method.valueShape) then
          if ← Lean.Meta.isDefEq dt target then
            goal.assign decl.toExpr
            Lean.Elab.Tactic.replaceMainGoal []
            return
      if ← Lean.Meta.isDefEq lhs rhs then
        goal.assign (← Lean.Meta.mkEqRefl lhs)
        Lean.Elab.Tactic.replaceMainGoal []
        return
  Lean.Elab.Tactic.evalTactic (← `(tactic| first | rfl | assumption))

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_checked_step_normalized [$facts:term,*]) => withMainContext do
    let initial := (← instantiateMVars (← getMainTarget)).consumeMData
    if let some (_, step, _) := initial.eq? then
      if step.isAppOfArity ``CIL.Safety.step 7 then
        let op := step.getArg! 1
        if op.isConstOf ``CIL.Instruction.nop then
          evalTactic (← `(tactic| exact step_nop_eq ..))
          return
    if !facts.getElems.isEmpty && (← applyCheckedStepFact facts.getElems) then return
    if let some (_, step, rhs) := initial.eq? then
      if step.isAppOfArity ``CIL.Safety.step 7 then
        let op := step.getArg! 1
        if op.isAppOfArity ``CIL.Instruction.ldarg 1 ||
            op.isAppOfArity ``CIL.Instruction.call 2 then
          if ← tryDirectScalarStep step rhs facts.getElems then return
        let frame := step.getArg! 4
        if !frame.consumeMData.isAppOf ``Frame.mk &&
            (op.isAppOfArity ``CIL.Instruction.ldloc 1 ||
             op.isAppOfArity ``CIL.Instruction.ldloca 1 ||
             op.isAppOfArity ``CIL.Instruction.stloc 1 ||
             op.isAppOfArity ``CIL.Instruction.ldarg 1 ||
             op.isAppOfArity ``CIL.Instruction.ldarga 1 ||
             op.isAppOfArity ``CIL.Instruction.starg 1) then
          if ← tryFoldedFrameLocalStep step facts.getElems then return
    if let some (_, action, _) := initial.eq? then
      if let some #[model, _, _, _, _, _] := argumentsOf? action ``CIL.Safety.modelStep 6 then
        if let some #[_, value] := argumentsOf? model ``Option.some 2 then
          if value.isAppOf ``CIL.RuntimeModel.memory then
            let tactic ← if !(← dispatchFacts action ``staticInstruction facts.getElems).isEmpty then
                `(tactic| cil_checked_memory_from_fact [$facts:term,*])
              else if !(← dispatchFacts action ``memoryInstruction facts.getElems).isEmpty then
                `(tactic| cil_checked_memory_from_fact [CIL.Safety.staticInstruction, $facts:term,*])
              else `(tactic| cil_checked_memory_by_equations [$facts:term,*])
            evalTactic tactic
            return
    if let some (_, step, result) := initial.eq? then
      if let some #[body, op, pc, args, frame, stack, memory] :=
          argumentsOf? step ``CIL.Safety.step 7 then
        -- Use the named body's field equation for an address after the caller's step facts.
        -- A scalar aggregate can retain a symbolic value from its layout's encode equation.
        if op.isAppOf ``CIL.Instruction.ldfld || op.isAppOf ``CIL.Instruction.stfld then
          let receiver := (argumentsOf? stack ``List.cons 3).bind fun entries =>
            if op.isAppOf ``CIL.Instruction.ldfld then entries[1]?
            else ((argumentsOf? entries[2]! ``List.cons 3).bind (·[1]?))
          if receiver.any (fun value => value.isAppOf ``Value.reference || value.isAppOf ``Value.readOnlyReference) then
            let saved ← saveState
            try
              evalTactic (← `(tactic| cil_checked_step_equations [$facts,*]))
              return
            catch _ => saved.restore
        if let some equation ← typedObjectStep? body op pc args frame stack memory then
          let some (_, _, resolved) := (← inferType equation).eq? | throwError "expected a step equation"
          let stated ← withLocalDeclD `stepped (← inferType step) fun stepped => do
            mkLambdaFVars #[stepped] (← mkEq stepped result)
          let rewritten ← mkCongrArg stated equation
          let target ← mkEq resolved result
          replaceMainGoal [← (← getMainGoal).replaceTargetEq target rewritten]
          evalTactic (← `(tactic| cil_checked_step_normalized [$facts:term,*]))
          return
        if op.isAppOfArity ``CIL.Instruction.ldobj 1 then
          let ldType := op.getArg! 0
          let tryVectorArm (lemmaName : Name) : TacticM Unit := do
            let lemmaId := mkCIdent lemmaName
            evalTactic (← `(tactic| (
              refine Eq.trans ($lemmaId _ _ _ _ _ ?_ _) ?_
              rotate_left 1
              focus (cil_checked_memory_by_equations [$[$facts:term],*])
              cil_value_shape)))
          -- Concrete vector types dispatch directly to their matching width before trying
          -- primitive or aggregate lemmas, while aggregate tokens and abstract `TypeExpr`
          -- variables skip straight to the aggregate fast path.
          let concreteVecWidth? : Option Nat ←
            if ldType.isFVar || ldType.isAppOf ``CIL.Extraction.TypeExpr.aggregate ||
                ldType.isAppOf ``CIL.Extraction.TypeExpr.primitive then
              pure none
            else do
              let savedVecCheck ← saveState
              try
                let mut cur := ldType.consumeMData
                for _ in [:4] do
                  if cur.isAppOfArity ``CIL.Extraction.TypeExpr.apply 2 then break
                  if let some unfolded ← unfoldDefinition? cur then
                    cur := unfolded.consumeMData
                  else
                    break
                let width? ←
                  if let some #[ctor, arg] :=
                      argumentsOf? cur ``CIL.Extraction.TypeExpr.apply 2 then
                    if arg.consumeMData.isAppOfArity ``CIL.Extraction.TypeExpr.primitive 1 then
                      if let some #[_, nameExpr] := argumentsOf? ctor.consumeMData
                          ``CIL.Extraction.TypeExpr.constructor 2 then
                        if let some nameStr ← evalSimpleString? nameExpr then
                          match nameStr with
                          | "System.Runtime.Intrinsics.Vector128`1" => pure (some 16)
                          | "System.Runtime.Intrinsics.Vector256`1" => pure (some 32)
                          | "System.Runtime.Intrinsics.Vector512`1" => pure (some 64)
                          | _ => pure none
                        else
                          let vecOpt ←
                            whnf (mkApp (mkConst ``CIL.Extraction.integerVectorWidth) ldType)
                          match vecOpt.getAppFnArgs with
                          | (``Option.some, #[_, w]) => getNatValue? (← whnf w)
                          | _ => pure none
                      else
                        pure none
                    else
                      pure none
                  else
                    let vecOpt ← whnf (mkApp (mkConst ``CIL.Extraction.integerVectorWidth) ldType)
                    match vecOpt.getAppFnArgs with
                    | (``Option.some, #[_, w]) => getNatValue? (← whnf w)
                    | _ => pure none
                savedVecCheck.restore
                pure width?
              catch _ =>
                savedVecCheck.restore
                pure none
          if let some vecWidth := concreteVecWidth? then
            let savedVec ← saveState
            try
              match vecWidth with
              | 16 => tryVectorArm ``step_ldobj_vector16
              | 32 => tryVectorArm ``step_ldobj_vector32
              | 64 => tryVectorArm ``step_ldobj_vector64
              | _ => throwError "Unsupported vector width"
              return
            catch _ => savedVec.restore
          else
            let saved ← saveState
            try
              evalTactic (← `(tactic| (
                first
                | (refine Eq.trans (step_ldobj_primitive _ _ _ _ _
                     (by cil_value_shape) _) ?_
                   simp [transfer_scalar_reference_eq, transfer_scalar_readOnlyReference_eq,
                     cil_guard, cil_checked, $[$facts:term],*] <;> rfl)
                | exact step_ldobj_aggregate_of_snapshot _ _ _ _ _ false _
                    (by cil_value_shape) (by solve_by_elim only [$[$facts:term],*])
                | exact step_ldobj_aggregate_of_snapshot _ _ _ _ _ true _
                    (by cil_value_shape) (by solve_by_elim only [$[$facts:term],*])
                | refine Eq.trans (step_ldobj_aggregate_address_eq _ _ _ _ _ _
                    (by cil_value_shape) _ _) ?_
                | refine Eq.trans (step_ldobj_aggregate_readOnlyAddress_eq _ _ _ _ _ _
                    (by cil_value_shape) _ _) ?_
                | exact step_ldobj_aggregate_null_eq _ _ _ _ _ _ (by cil_value_shape) _
                | exact step_ldobj_aggregate_readOnlyNull_eq _ _ _ _ _ _
                    (by cil_value_shape) _
                all_goals simp [cil_guard, cil_checked, $[$facts:term],*] <;> rfl)))
              return
            catch _ =>
              saved.restore
              let hasVecHyp := (← getLCtx).any fun decl =>
                !decl.isImplementationDetail &&
                  (decl.type.find? (·.isConstOf ``CIL.ValueShape.vector)).isSome
              if hasVecHyp then
                let savedVec ← saveState
                try
                  evalTactic (← `(tactic| (
                    first
                    | (refine Eq.trans (step_ldobj_vector16 _ _ _ _ _
                         (by cil_value_shape) _) ?_
                       cil_checked_memory_by_equations [$[$facts:term],*])
                    | (refine Eq.trans (step_ldobj_vector32 _ _ _ _ _
                         (by cil_value_shape) _) ?_
                       cil_checked_memory_by_equations [$[$facts:term],*])
                    | (refine Eq.trans (step_ldobj_vector64 _ _ _ _ _
                         (by cil_value_shape) _) ?_
                       cil_checked_memory_by_equations [$[$facts:term],*]))))
                  return
                catch _ => savedVec.restore
        if op.isAppOfArity ``CIL.Instruction.stobj 1 then
          let topScalar? : Option Expr :=
            (argumentsOf? stack.consumeMData ``List.cons 3).bind fun entries =>
              (argumentsOf? entries[1]!.consumeMData ``Value.scalar 1).map (·[0]!.consumeMData)
          let vecLemma? : Option Name := topScalar?.bind fun sv =>
            match sv.getAppFn.constName? with
            | some ``CIL.Value.v128 => some ``step_stobj_vector16
            | some ``CIL.Value.v256 => some ``step_stobj_vector32
            | some ``CIL.Value.v512 => some ``step_stobj_vector64
            | _ => none
          if let some vecLemma := vecLemma? then
            let savedVec ← saveState
            let curTarget? : Option Expr :=
              (argumentsOf? stack.consumeMData ``List.cons 3).bind fun entries =>
                (argumentsOf? entries[2]!.consumeMData ``List.cons 3).bind fun restEntries =>
                  (argumentsOf? restEntries[1]!.consumeMData ``Value.reference 1).bind fun rArgs =>
                    (argumentsOf? rArgs[0]!.consumeMData ``ManagedReference.address 1).map (·[0]!)
            -- Scan `facts` newest-first, matching `memory` and `target` before unifying `bits`
            -- so an earlier half-store never unifies distinct large SIMD payloads at `.default`.
            let mut picked? : Option Term := none
            let mut hasMemWriteOrStep := false
            for step in [:facts.getElems.size] do
              let fact := facts.getElems[facts.getElems.size - 1 - step]!
              let savedOne ← saveState
              try
                let fExpr ← Term.withoutErrToSorry <| Term.elabTerm fact none
                let fTy := (← instantiateMVars (← inferType fExpr)).consumeMData
                let (_, _, bodyTy) ← forallMetaTelescopeReducing fTy
                if let some (_, flhs, _) := bodyTy.consumeMData.eq? then
                  if let some #[_, _, _, _, fStack, fMem] :=
                      argumentsOf? flhs ``CIL.Safety.modelStep 6 then
                    if ← exprMemEq fMem memory then
                      hasMemWriteOrStep := true
                      let targetOk ← match curTarget? with
                        | none => pure true
                        | some ct =>
                          match (argumentsOf? fStack.consumeMData ``List.cons 3).bind fun e =>
                              (argumentsOf? e[2]!.consumeMData ``List.cons 3).bind fun r =>
                                (argumentsOf? r[1]!.consumeMData ``Value.reference 1).bind
                                  fun ra =>
                                    (argumentsOf? ra[0]!.consumeMData ``ManagedReference.address 1)
                                      |>.map (·[0]!) with
                          | some ft =>
                            if ft == ct then pure true
                            else withNewMCtxDepth (withReducible (isDefEq ft ct))
                          | none => pure false
                      if targetOk then
                        picked? := some fact
                        savedOne.restore
                        break
                  else if flhs.consumeMData.isAppOf ``CIL.Safety.storeValue then
                    hasMemWriteOrStep := true
              catch _ => pure ()
              savedOne.restore
            let lemmaId := mkCIdent vecLemma
            if let some picked := picked? then
              try
                evalTactic (← `(tactic| (
                  refine Eq.trans ($lemmaId _ _ _ _ _ ?_ _) ?_
                  rotate_left 1
                  focus exact $picked _ _ _ _
                  cil_value_shape)))
                return
              catch _ => savedVec.restore
            if hasMemWriteOrStep || !memory.consumeMData.isFVar then
              try
                evalTactic (← `(tactic| (
                  refine Eq.trans ($lemmaId _ _ _ _ _ ?_ _) ?_
                  rotate_left 1
                  focus (solve_by_elim only [$[$facts:term],*])
                  cil_value_shape)))
                return
              catch _ => savedVec.restore
            else
              -- Symbolic memory with no `modelStep`/`storeValue` fact at `memory` cannot reduce
              -- via `rfl`; fail fast so `cilPrepareOutputStobj` materializes the checked write.
              throwError "No checked vector store fact at current symbolic memory"
          else
            let isPrimScalar : Bool := match topScalar?.bind (·.getAppFn.constName?) with
              | some ``CIL.Value.i8 | some ``CIL.Value.i32 | some ``CIL.Value.i64 => true
              | _ => false
            let isAggScalar : Bool := !isPrimScalar
            let env ← getEnv
            let mut lengthSimps : Array Term := #[
              mkCIdent ``CIL.Safety.numberBytes_length,
              mkCIdent ``List.length_append,
              mkCIdent ``List.length_replicate,
              mkCIdent ``List.length_cons,
              mkCIdent ``List.length_nil,
              mkCIdent ``Nat.reduceAdd,
              mkCIdent ``Nat.reduceMul]
            if env.contains `CIL.Safety.ArgumentView.bytes_length then
              lengthSimps := lengthSimps.push (mkCIdent `CIL.Safety.ArgumentView.bytes_length)
            if env.contains `CIL.Safety.sequentialWordBytes_length then
              lengthSimps := lengthSimps.push (mkCIdent `CIL.Safety.sequentialWordBytes_length)
            -- A rule for the other form of the stored value fails only after unification has
            -- unfolded the step, so a value stated by its constructor selects its own rules.
            let storedName? := topScalar?.bind (·.getAppFn.constName?)
            let rec storeAggregate (shape : Term) : TacticM Unit := do
              let fromBytes ← `(tactic| first
                | (refine step_stobj_of_write _ _ _ _ _ $shape
                     (by
                       try simp only [$[$lengthSimps:term],*, $[$facts:term],*]
                       try dsimp only
                       all_goals (first | rfl | assumption | decide | omega))
                     (by solve_by_elim only [$[$facts:term],*]))
                | refine Eq.trans (step_stobj_initialized_eq _ _ _ _ _ _ $shape _ _ _) ?_)
              let fromSnapshot ← `(tactic|
                refine Eq.trans (step_stobj_snapshot_eq _ _ _ _ _ _ _ $shape _ _ _) ?_)
              let store ← if storedName? == some ``CIL.Value.snapshot then pure fromSnapshot
                else if storedName? == some ``CIL.Value.aggregate then pure fromBytes
                else `(tactic| first | $fromBytes:tactic | $fromSnapshot:tactic)
              evalTactic (← `(tactic| (
                $store:tactic
                all_goals
                  simp [cil_guard, cil_checked, referenceAt, checkedAt,
                    $[$lengthSimps:term],*, $[$facts:term],*] <;> rfl)))
            -- Resolve `body.valueShape type = .aggregate width` via `ResolutionFacts.sharedShape?`
            -- (O(1) for extracted types) before falling back to local hypotheses or `rfl`.
            if isAggScalar then
              let aggShapeProof? : Option Expr ← do
                let typeExpr := op.getArg! 0
                let shapeLhs := mkApp2 (mkConst ``CIL.Method.valueShape) body typeExpr
                match ← ResolutionFacts.sharedShape? ``CIL.Method.valueShape shapeLhs with
                | some (.done shared) =>
                  if shared.expr.consumeMData.isAppOfArity ``CIL.ValueShape.aggregate 1 then
                    pure shared.proof?
                  else pure none
                | _ => pure none
              if let some shapeProof := aggShapeProof? then
                let savedAgg ← saveState
                try
                  let shapeTerm ← Term.exprToSyntax shapeProof
                  storeAggregate shapeTerm
                  return
                catch _ => savedAgg.restore
            let saved ← saveState
            try
              if isAggScalar then
                storeAggregate (← `(by cil_value_shape))
              else
                evalTactic (← `(tactic| (
                  refine Eq.trans
                    (step_stobj_primitive _ _ _ _ _ (by cil_value_shape) _) ?_
                  solve_by_elim only [$[$facts:term],*]
                  all_goals
                    simp [cil_guard, cil_checked, referenceAt, checkedAt,
                      $[$lengthSimps:term],*, $[$facts:term],*] <;> rfl)))
              return
            catch _ => saved.restore
    if let some (_, pending, _) := (← instantiateMVars (← getMainTarget)).consumeMData.eq? then
      let opcodeHead := (argument? pending 1).bind (·.getAppFn.constName?)
      if pending.isAppOfArity ``CIL.Safety.step 7 &&
          opcodeHead.any
            ([``CIL.Instruction.brfalse, ``CIL.Instruction.brtrue, ``CIL.Instruction.beq,
              ``CIL.Instruction.bne_un, ``CIL.Instruction.blt, ``CIL.Instruction.blt_un,
              ``CIL.Instruction.ble, ``CIL.Instruction.ble_un, ``CIL.Instruction.bgt,
              ``CIL.Instruction.bgt_un, ``CIL.Instruction.bge,
              ``CIL.Instruction.bge_un].contains ·) then
        -- A matching truth equation must rewrite before its definition can erase that head.
        let mut truthDefinitions : Array Term := #[← `(term| CIL.truth)]
        if opcodeHead.any ([``CIL.Instruction.brfalse, ``CIL.Instruction.brtrue].contains ·) then
          let stackTerm ← argumentAt "cil_checked_step_normalized" pending 5
          let stack ← whnfD stackTerm
          if let some #[_, value, _] := argumentsOf? stack ``List.cons 3 then
            if let some #[scalar] := argumentsOf? value ``Value.scalar 1 then
              let wanted ← mkAppM ``CIL.truth #[scalar]
              for fact in facts.getElems do
                if ← suppliedFactSatisfies fact (dispatchFactMatches wanted ``CIL.truth) then
                  truthDefinitions := #[]
                  break
        let branchFacts := truthDefinitions ++ facts.getElems
        -- Decide a branch before reflexivity can assign its unknown next pc a conditional.
        -- Numerals use the same spelling as the normalized branch facts, and a comparison of
        -- two numerals is decided, so a literal operand leaves a numeral pc.
        evalTactic (← `(tactic| cil_strict (
          cil_simp_only [cil_code, Nat.reduceAdd, cil_step, cil_guard, cil_checked, cil_side,
            BitVec.ofNat_eq_ofNat, BitVec.setWidth_ofNat_of_le, Nat.reduceLeDiff,
            BitVec.reduceEq, BitVec.reduceLT, BitVec.reduceULT, BitVec.reduceSLT,
            BitVec.reduceLE, BitVec.reduceULE, BitVec.reduceSLE,
            Bool.not_true, Bool.not_false, ↓reduceIte, $[$branchFacts:term],*]
          all_goals ((repeat constructor) <;> rfl))))
        return
    -- Avoid unfolding a `@[cil_code]` method body into `step {...}` (which would traverse large
    -- `staticSites` byte lists at every instruction); still simplify `op`, `pc`, and operands.
    let mut hidBody := false
    let preTarget := (← instantiateMVars (← getMainTarget)).consumeMData
    if let some (_, preLhs, _) := preTarget.eq? then
      if let some #[bodyArg, _, _, _, _, _, _] := argumentsOf? preLhs ``CIL.Safety.step 7 then
        if let .const bodyName _ := bodyArg.consumeMData then
          if let some ext := (← Meta.simpExtensionMapRef.get)[`cil_code]? then
            if (← ext.getTheorems).isLemma (.decl bodyName) then
              let bodyIdent := mkIdent bodyName
              evalTactic (← `(tactic| cil_try_simp_only [cil_code, -$bodyIdent, Nat.reduceAdd]))
              hidBody := true
    if !hidBody then
      evalTactic (← `(tactic| cil_try_simp_only [cil_code, Nat.reduceAdd]))
    if (← getGoals).isEmpty then return
    -- A tactic `have` leaves the target under `mdata`, which `Expr.eq?` does not see through.
    let mut target := (← instantiateMVars (← getMainTarget)).consumeMData
    let some (_, lhs, rhs) := target.eq? | throwError "Expected a checked step equality"
    let mut args := lhs.getAppArgs
    let mut operation := Name.anonymous
    if let some #[_, opcode, _, _, _, stack, _] := argumentsOf? lhs ``CIL.Safety.step 7 then
      -- Contract result projections may hide the stack constructor needed by a step equation.
      args := args.set! 5 (← exposeStackSpine stack)
      if let some op ← cilReducedOp? opcode then
        let .const name _ := op.getAppFn
          | throwError "cil_checked_step_normalized: expected an opcode constructor, but \
              found{indentExpr op}"
        operation := name
        args := args.set! 1 op
      unless args == lhs.getAppArgs do
        target ← mkEq (mkAppN lhs.getAppFn args) rhs
        replaceMainGoal [← (← getMainGoal).replaceTargetDefEq target]
    let checkedArithmetic := [``CIL.Instruction.add_ovf, ``CIL.Instruction.add_ovf_un,
      ``CIL.Instruction.sub_ovf, ``CIL.Instruction.sub_ovf_un, ``CIL.Instruction.mul_ovf,
      ``CIL.Instruction.mul_ovf_un].contains operation
    let checkedOperation := if checkedArithmetic then
        some (``CIL.checkedValues, ``CIL.Safety.step_checked_result)
      else if operation == ``CIL.Instruction.conv_ovf then
        some (``CIL.convertInteger, ``CIL.Safety.step_conv_ovf_result)
      else if operation == ``CIL.Instruction.conv_ovf_un then
        some (``CIL.convertInteger, ``CIL.Safety.step_conv_ovf_un_result)
      else none
    if let some (function, bridge) := checkedOperation then
      for fact in facts.getElems do
        unless ← suppliedFactSatisfies fact (fun type => forallTelescope type fun _ conclusion => do
            let some (_, left, _) := conclusion.eq? | return false
            return left.isAppOf function) do continue
        let saved ← saveState
        try
          let lemma := mkIdent bridge
          -- The goal fixes the constructor, so its flags are decided once `apply` unifies. A
          -- conversion's fact is checked once `apply` fixes the target, so its width reduces.
          let bridged ← if checkedArithmetic then
              `(tactic| (apply $lemma (calculated := $fact); case selected => rfl))
            else `(tactic| (apply $lemma; case calculated => exact $fact))
          evalTactic (← `(tactic| cil_strict (
            $bridged:tactic
            all_goals cil_checked_side [])))
          return
        catch _ => saved.restore
    let scalar := #[``CIL.Instruction.neg, ``CIL.Instruction.cgt, ``CIL.Instruction.conv_i1,
      ``CIL.Instruction.conv_i2, ``CIL.Instruction.conv_u2, ``CIL.Instruction.conv_i8,
      ``CIL.Instruction.conv_i4, ``CIL.Instruction.conv_u1, ``CIL.Instruction.conv_u4,
      ``CIL.Instruction.conv_u8, ``CIL.Instruction.conv_u, ``CIL.Instruction.conv_i,
      ``CIL.Instruction.not,
      ``CIL.Instruction.add, ``CIL.Instruction.sub, ``CIL.Instruction.mul,
      ``CIL.Instruction.and, ``CIL.Instruction.or, ``CIL.Instruction.xor,
      ``CIL.Instruction.shl, ``CIL.Instruction.shr, ``CIL.Instruction.shr_un,
      ``CIL.Instruction.clt, ``CIL.Instruction.clt_un, ``CIL.Instruction.cgt_un,
      ``CIL.Instruction.ceq].contains operation
    if scalar && lhs.isAppOfArity ``CIL.Safety.step 7 then
      -- Reuse the selected value equation without rewriting its symbolic arithmetic result.
      let mut widths := #[]
      let stackTerm ← entryAt "cil_checked_step_normalized" args 5
      let mut stack ← whnfR stackTerm
      for _ in [:2] do
        let some #[_, value, rest] := argumentsOf? stack ``List.cons 3 | break
        let some #[scalar] := argumentsOf? value ``Value.scalar 1 | break
        if scalar.isAppOfArity ``CIL.Value.i32 1 then widths := widths.push "_i32"
        else if scalar.isAppOfArity ``CIL.Value.i64 1 then widths := widths.push "_i64"
        else break
        stack ← whnfR rest
      let .str _ opcodeName := operation
        | throwError "cil_checked_step_normalized: expected an opcode name, but found {operation}"
      for count in [0, 1, 2] do
        if count > widths.size then continue
        let suffix := String.join (widths.toList.take count)
        let name := `CIL.Safety ++ Name.mkSimple s!"step_{opcodeName}{suffix}_eq"
        unless (← getEnv).contains name do continue
        let saved ← saveState
        try
          let remaining ← withTransparency .instances <|
            (← getMainGoal).apply (← mkConstWithFreshMVarLevels name)
          if remaining.isEmpty then replaceMainGoal []; return
        catch _ => pure ()
        saved.restore
      if rhs.isAppOfArity ``Except.error 3 then
        let saved ← saveState
        try
          evalTactic (← `(tactic| cil_strict (
            apply step_unspecified
            cil_simp_only [observerCount, cil_guard, cil_side, $[$facts:term],*]
            done)))
          return
        catch _ => saved.restore
    -- A static read rewrites by a fact built from the site fact; evaluating the read instead walks
    -- the site table at every load. A hypothesis keeps the run's record, keyed by fact text, out.
    let staticRead := if operation == ``CIL.Instruction.ldsfld then some ``CIL.Safety.staticLoad
      else if operation == ``CIL.Instruction.ldsflda || operation == ``CIL.Instruction.ldtoken then
        some ``CIL.Safety.staticAddress
      else none
    let facts : Syntax.TSepArray `term "," ← match staticRead with
      | none => pure facts
      | some read =>
        let supplied ← facts.getElems.anyM (suppliedFactSatisfies · fun type =>
          forallTelescope type fun _ conclusion => do
            let some (_, left, _) := conclusion.consumeMData.eq? | return false
            return left.isAppOf read)
        let body ← entryAt "cil_checked_step_normalized" args 0
        let pc ← entryAt "cil_checked_step_normalized" args 2
        let memory ← entryAt "cil_checked_step_normalized" args 6
        let found ← if supplied then pure none
          else stepStaticFact? body pc memory (read == ``CIL.Safety.staticLoad)
        match found with
        | none => pure facts
        | some proof =>
          let (fact, goal) ← (← (← getMainGoal).assert (← mkFreshUserName `static)
            (← inferType proof) proof).intro1P
          replaceMainGoal [goal]
          let factTerm ← goal.withContext (Term.exprToSyntax (mkFVar fact))
          pure (.ofElems (facts.getElems.push factTerm))
    let linkProof ← if linkedOpcodes.contains operation then
        stepLinkFact? (← entryAt "cil_checked_step_normalized" args 0)
          (← entryAt "cil_checked_step_normalized" args 2) facts.getElems
      else pure none
    -- Field reads and writes have their own fact selection. Other instructions prefer a supplied
    -- instruction equation to reducing the operation to its shape.
    let instructionFacts ← if operation == ``CIL.Instruction.ldfld ||
        operation == ``CIL.Instruction.stfld then pure #[]
      else dispatchFacts lhs ``CIL.Safety.instruction facts.getElems
    if let (true, some proof) := (operation == ``CIL.Instruction.call &&
        instructionFacts.isEmpty, linkProof) then
      unless ← statesNone proof do
        if let some (callee, entered) ← calleeMismatch? proof rhs then
          throwError "The call enters method {callee} by its link, not method {entered}"
        -- Prefer the compositional direct-call rule when an argument carries a conditional or
        -- width extension (such as `clt.un` + `conv.i8`), so the kernel never unfolds `callStep`
        -- or `List.mapM` over complex argument expressions.
        let hasComplexArg := (args[5]!.find? fun e =>
          e.isConstOf ``ite || e.isConstOf ``dite || e.isConstOf ``BitVec.signExtend ||
          e.isConstOf ``BitVec.zeroExtend || e.isConstOf `CIL.Safety.ArgumentView.word ||
          e.isConstOf `CIL.Safety.ArgumentView.bytes || e.isConstOf ``CIL.Safety.byteNumber ||
          e.isConstOf `CIL.Vector.zip128 || e.isConstOf `CIL.Vector.pack128 ||
          e.isConstOf `CIL.Vector.advExtract64 || e.isConstOf `CIL.Vector.ssseAlignBytes ||
          e.isConstOf `CIL.Vector.sseShiftLeftBytes || e.isConstOf `CIL.Vector.zip256).isSome
        if hasComplexArg then
          if let some #[methodExpr, prefixesExpr] :=
              argumentsOf? args[1]! ``CIL.Instruction.call 2 then
            let savedDirect ← saveState
            try
              let countExpr ← reduce (mkApp (mkConst ``CIL.Extraction.MethodRef.argumentCount)
                methodExpr)
              let tailExpr ← whnf (mkApp (mkConst ``CIL.CallPrefixes.tail) prefixesExpr)
              if tailExpr.isConstOf ``Bool.false then
                if let some count ← getNatValue? countExpr then
                  let mut cursor := args[5]!
                  let mut revArgs : Array Expr := #[]
                  let mut splitOk := true
                  for _ in [:count] do
                    if let some #[_, head, tail] := argumentsOf? cursor ``List.cons 3 then
                      revArgs := revArgs.push head
                      cursor := tail
                    else
                      splitOk := false
                      break
                  if splitOk then
                    let emptyVals := mkApp (mkConst ``List.nil [Level.zero])
                      (mkConst ``CIL.Safety.Value)
                    let rawList ← revArgs.foldlM (init := emptyVals) fun acc item =>
                      mkAppM ``List.cons #[item, acc]
                    let rawTerm ← Term.exprToSyntax rawList
                    let restTerm ← Term.exprToSyntax cursor
                    let link ← Term.exprToSyntax proof
                    evalTactic (← `(tactic| cil_strict (
                      apply CIL.Safety.step_call_direct_of_checked _ _ _ _ _
                        (raw := $rawTerm) (rest := $restTerm) rfl rfl $link
                      · repeat (first
                          | exact CIL.Safety.callArguments_nil _ _
                          | (apply CIL.Safety.callArguments_cons
                             · first
                               | exact CIL.Safety.callArgument_i64 _ _ _
                               | exact CIL.Safety.callArgument_i32 _ _ _
                               | exact CIL.Safety.callArgument_aggregate _ _ _
                               | exact CIL.Safety.callArgument_v128 _ _ _
                               | exact CIL.Safety.callArgument_v256 _ _ _
                               | exact CIL.Safety.callArgument_v512 _ _ _
                               | (cil_try_simp_only [cil_step, cil_guard, cil_checked, cil_side,
                                    $[$facts:term],*]; rfl)))
                      · repeat (first
                          | exact CIL.Safety.arguments_known_nil
                          | (apply CIL.Safety.arguments_known_cons
                             · first
                               | exact CIL.Safety.value_known_i64 _
                               | exact CIL.Safety.value_known_i32 _
                               | exact CIL.Safety.value_known_aggregate _
                               | exact CIL.Safety.value_known_v128 _
                               | exact CIL.Safety.value_known_v256 _
                               | exact CIL.Safety.value_known_v512 _
                               | (cil_try_simp_only [cil_guard, $[$facts:term],*]; rfl))))))
                    return
            catch _ => savedDirect.restore
        -- The direct equation consumes the site proof. Reuse the caller's simplification
        -- context unless an operand also needs this site's link rewritten.
        let saved ← saveState
        -- The passes of `cil_checked_linked_step_by_equations`, and the goals each one leaves.
        let reached? ← try
            some <$> strictCandidate do
              let link ← Term.exprToSyntax proof
              evalTactic (← `(tactic|
                refine Eq.trans (CIL.Safety.step_call_direct _ _ _ _ _ $link _) ?_))
              evalTactic (← `(tactic| cil_simp_only [cil_instruction_step, cil_step, cil_guard,
                CIL.Safety.instructionStep]))
              let stepped ← openTargets
              evalTactic (← `(tactic|
                cil_try_simp_only [cil_guard, cil_checked, cil_side, $[$facts:term],*]))
              return stepped ++ (← openTargets)
          catch _ => saved.restore; pure none
        if let some reached := reached? then
          try
            evalTactic (← `(tactic| cil_strict all_goals ((repeat constructor) <;> rfl)))
            return
          catch error =>
            saved.restore
            -- The attempts below add only this pc's link. They would stop at the same goal if
            -- neither the goals nor the premises of the facts read a link.
            unless reached.any readsLink || (← facts.getElems.anyM factReadsLink) do throw error
          try
            let link ← Term.exprToSyntax proof
            evalTactic (← `(tactic| cil_strict (
              refine Eq.trans (CIL.Safety.step_call_direct _ _ _ _ _ $link _) ?_
              have atSite := $link
              cil_checked_linked_step_by_equations [] [$[$facts:term],*, atSite])))
            return
          catch _ => saved.restore
    -- A link or model used as a simp rule belongs to this pc's local context.
    let linkFacts : Array Term ←
        match linkProof with
        | some proof =>
          let (link, goal) ← (← (← getMainGoal).assert (← mkFreshUserName `link)
            (← inferType proof) proof).intro1P
          replaceMainGoal [goal]
          let linkFact ← goal.withContext (Term.exprToSyntax (mkFVar link))
          -- A call whose pc states no link runs its method's model, which a fact states.
          let unlinked ← statesNone proof
          let body ← entryAt "cil_checked_step_normalized" args 0
          let model ← if !unlinked then pure none else
            match argumentsOf? args[1]! ``CIL.Instruction.call 2,
                argumentsOf? args[1]! ``CIL.Instruction.callvirt 1,
                argumentsOf? args[1]! ``CIL.Instruction.newobj 1 with
            | some #[method, _], _, _ => stepModelFact? body method (facts := facts.getElems)
            | _, some #[method], _ =>
              stepModelFact? body method ``CIL.CallOpcode.callvirt facts.getElems
            | _, _, some #[method] =>
              stepModelFact? body method ``CIL.CallOpcode.newobj facts.getElems
            | _, _, _ => pure none
          match model with
          | none => pure #[linkFact]
          | some model =>
            let (fact, goal) ← (← (← getMainGoal).assert (← mkFreshUserName `model)
              (← inferType model) model).intro1P
            replaceMainGoal [goal]
            pure #[linkFact, ← goal.withContext (Term.exprToSyntax (mkFVar fact))]
        | none => pure #[]
    let stepFacts := facts.getElems ++ linkFacts
    -- A checked field can also step from the byte-level read selected by its shape.
    let strategy ← if operation == ``CIL.Instruction.ldfld then
        let hasRead ← facts.getElems.anyM fun fact => suppliedFactSatisfies fact fun type => do
          let some (_, lhs, _) := type.getForallBody.consumeMData.eq? | return false
          return lhs.isAppOf ``CIL.Safety.loadValueField
        let equation ← `(tactic| cil_checked_step_equations [$[$stepFacts:term],*])
        let byRead ← `(tactic| (
          refine Eq.trans (step_ldfld_value_eq _ _ _ _ _ _ _ _ _
            (by first | cil_step_shape | assumption | rfl) _) ?_
          simp only [$[$stepFacts:term],*] <;> rfl))
        if !hasRead then `(tactic| first | $equation:tactic | $byRead:tactic)
        else `(tactic| first | $byRead:tactic | $equation:tactic)
      else if operation == ``CIL.Instruction.stfld then
        `(tactic| first
          | cil_checked_step_equations [$[$stepFacts:term],*]
          | (refine Eq.trans (step_stfld_value_eq _ _ _ _ _ _ _ _ _
               (by first | assumption | cil_step_shape) _) ?_
             simp only [storeValueField, cil_guard, cil_checked, checkedAt, ordinaryAccessAlignment,
               Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, $[$stepFacts:term],*] <;> rfl))
      else if !instructionFacts.isEmpty then
        `(tactic| cil_strict (cil_checked_instruction_from_fact [$facts:term,*]))
      else if let #[link, model] := linkFacts then
        let modelValue? ← (← getMainGoal).withContext do
          let type ← inferType (← Term.elabTerm model none)
          let some (_, _, result) := type.consumeMData.eq? | return none
          let some #[_, value] := argumentsOf? result ``Option.some 2 | return none
          return some value
        -- A known memory call can use its operation equation with the caller's memory facts.
        let result ← if operation == ``CIL.Instruction.call &&
            modelValue?.any (·.isAppOf ``CIL.RuntimeModel.memory) then
            `(tactic| first | cil_checked_step_normalized [$facts:term,*] | rfl)
          else `(tactic| rfl)
        let evaluate ← `(tactic| (
          refine Eq.trans (CIL.Safety.step_call_model _ _ _ _ _ $link $model rfl _) ?_
          $result:tactic))
        let intrinsic ← `(tactic| (
          refine Eq.trans (CIL.Safety.step_call_intrinsic _ _ _ _ _ $link $model rfl) ?_
          cil_checked_intrinsic [$facts:term,*]))
        let feature ← `(tactic| (
          refine Eq.trans (CIL.Safety.step_call_feature _ _ _ _ _ $link $model rfl) ?_
          cil_try_simp_only [cil_step, cil_guard, cil_checked, cil_side, $[$facts:term],*,
            ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true]
          all_goals rfl))
        -- Scalar results can reduce directly. Vector steps normalize lanes, and supplied
        -- evaluation facts must rewrite before reduction unfolds their symbolic operands.
        let preferIntrinsic := modelValue?.any fun value =>
          match argumentsOf? value ``CIL.RuntimeModel.intrinsic 2 with
          | some #[op, _] => !op.isAppOf ``CIL.Intrinsic.scalar || !facts.getElems.isEmpty
          | _ => false
        let featureCall := operation == ``CIL.Instruction.call &&
          modelValue?.any (·.isAppOf ``CIL.RuntimeModel.feature)
        -- A rule stated for another opcode or model fails only after unification has unfolded both
        -- sides, so a model stated by its constructor selects the rules that can apply.
        let modelName? ← do
          let some name := modelValue?.bind (·.consumeMData.getAppFn.constName?) | pure none
          pure (if (← getEnv).find? name matches some (.ctorInfo _) then some name else none)
        let called := operation == ``CIL.Instruction.call
        let models (name : Name) : Bool := called && modelName?.all (· == name)
        let evaluated := (called, evaluate)
        let intrinsic := (models ``CIL.RuntimeModel.intrinsic, intrinsic)
        let feature := (models ``CIL.RuntimeModel.feature, feature)
        let (firstStep, secondStep, thirdStep) :=
          if featureCall then (feature, intrinsic, evaluated)
          else if preferIntrinsic then (intrinsic, evaluated, feature)
          else (evaluated, intrinsic, feature)
        let virtualStep ← if operation == ``CIL.Instruction.callvirt then
            `(tactic| (
              refine Eq.trans (CIL.Safety.step_callvirt_model _ _ _ _ _ $link $model _) ?_
              cil_try_simp_only [cil_step, cil_guard, cil_checked, $[$stepFacts:term],*]
              all_goals rfl))
          else `(tactic| fail)
        let skipInit ← `(tactic| (
          apply CIL.Safety.step_call_skipInit_address _ _ _ _ _ $link $model rfl
          assumption))
        let transfer ← `(tactic| (
          refine Eq.trans (CIL.Safety.step_call_typedTransfer _ _ _ _ _ $link $model rfl _) ?_
          cil_simp_only [CIL.Safety.typedTransferCall, CIL.Safety.observedTransfer,
            CIL.Safety.transferValues, cil_guard, cil_checked, $[$facts:term],*]
          all_goals cil_checked_side [$facts:term,*]))
        let memoryStep ← `(tactic| first
          | cil_checked_memory_from_fact [$facts:term,*]
          | cil_checked_step_normalized [$facts:term,*]
          | cil_checked_memory_by_equations [$facts:term,*])
        let construct ← `(tactic| (
          refine Eq.trans (CIL.Safety.step_newobj_memory _ _ _ _ _ $link $model rfl _) ?_
          $memoryStep:tactic))
        let modelled ← `(tactic| (
          refine Eq.trans (CIL.Safety.step_call_model _ _ _ _ _ $link $model rfl _) ?_
          $memoryStep:tactic))
        let constructs := operation == ``CIL.Instruction.newobj &&
          modelName?.all (· == ``CIL.RuntimeModel.memory)
        let rules := #[firstStep, secondStep, (models ``CIL.RuntimeModel.skipInit, skipInit),
          thirdStep, (operation == ``CIL.Instruction.callvirt, virtualStep),
          (models ``CIL.RuntimeModel.typedTransfer, transfer), (constructs, construct),
          (called, modelled)].filterMap fun (applies, rule) => if applies then some rule else none
        let byEquations ← `(tactic|
          cil_checked_linked_step_by_equations [$link, $model] [$[$stepFacts:term],*])
        let strategy ← rules.foldrM (init := byEquations) fun rule others =>
          `(tactic| first | $rule:tactic | $others:tactic)
        `(tactic| cil_strict $strategy)
      else if linkedOpcodes.contains operation then
        `(tactic| cil_strict
          (cil_checked_linked_step_by_equations [$[$linkFacts:term],*] [$[$stepFacts:term],*]))
      else
        `(tactic| cil_checked_step_equations [$[$stepFacts:term],*])
    evalTactic strategy

/-- One checked `step` goal: normalises `facts`, then runs `cil_checked_step_normalized`. -/
syntax "cil_checked_step" "[" term,* "]" : tactic

open Lean Meta in
/-- The `numericValue value` a fact's conclusion tests, when `value` is no constructor. -/
private def opaqueNumericTest? (conclusion : Expr) : MetaM (Option Expr) := do
  let some (_, tested, _) := conclusion.consumeMData.eq? | return none
  let some #[value] := argumentsOf? tested ``CIL.Safety.numericValue 1 | return none
  if ← isConstructorApp (← whnfR value) then return none
  return some tested

open Lean Elab Tactic Meta in
/-- Each fact `numericValue value = result` about a value that is no constructor, restated over
    the unfolded definition: stepping unfolds `numericValue` before a fact can rewrite it, so
    only this form meets the checked value test. Quantified facts retain their binders. -/
def numericValueFacts (facts : Array Term) : TacticM (Array Term) := withMainContext do
  let mut restated := #[]
  for fact in facts do
    unless ← suppliedFactSatisfies fact (fun type => forallTelescope type fun _ conclusion =>
        return (← opaqueNumericTest? conclusion).isSome) do continue
    let saved ← saveState
    try
      let proof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm fact none
      let unfolded ← forallTelescope (← instantiateMVars (← inferType proof))
        fun variables conclusion => do
          let some tested ← opaqueNumericTest? conclusion
            | throwError "Not a numeric value test"
          let some definition ← unfoldDefinition? tested
            | throwError "The numeric value test does not unfold"
          let statement := conclusion.consumeMData.replace fun term =>
            if term == tested then some definition.headBeta else none
          mkLambdaFVars variables (← mkExpectedTypeHint (mkAppN proof variables) statement)
      let unfolded ← instantiateMVars unfolded
      if unfolded.hasMVar then saved.restore
      else restated := restated.push (← Term.exprToSyntax unfolded)
    catch _ => saved.restore
  return restated

open Lean Meta in
/-- Whether a body the goal or its hypotheses reach may hold `stind.i`: some `stind` there names
    `.i` or a kind that is not a literal, or a body is a variable or has no definition to read.
    Reads each reached body once, so the cost is linear in the code it reaches. -/
def mayStoreNativeInt (roots : Array Expr) : MetaM Bool := do
  let bodyType (type : Expr) : MetaM Bool := forallTelescopeReducing type fun _ result => do
    let result ← whnfR result
    let element := if result.isAppOfArity ``List 1 then result.appArg! else result
    return element.isConstOf ``CIL.Method || element.isConstOf ``CIL.Instruction
  let narrowKinds := [``CIL.NumericKind.i1, ``CIL.NumericKind.u1, ``CIL.NumericKind.i2,
    ``CIL.NumericKind.u2, ``CIL.NumericKind.i4, ``CIL.NumericKind.u4, ``CIL.NumericKind.i8]
  let mut pending := roots
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let term ← instantiateMVars pending.back!
    pending := pending.pop
    if term.hasMVar then return true
    let masked := term.replace fun part =>
      if part.isAppOfArity ``CIL.Instruction.stind 1 &&
          narrowKinds.any part.appArg!.isConstOf then some (mkConst ``Unit.unit) else none
    if (masked.find? (·.isConstOf ``CIL.Instruction.stind)).isSome then return true
    for free in (Lean.collectFVars {} term).fvarIds do
      if ← bodyType (← free.getType) then return true
    for name in term.getUsedConstants do
      if seen.contains name then continue
      seen := seen.insert name
      let info ← getConstInfo name
      unless ← bodyType info.type do continue
      match info with
      | .ctorInfo _ | .recInfo _ | .inductInfo _ | .quotInfo _ => continue
      | .defnInfo definition => pending := pending.push definition.value
      | _ => return true
  return false

open Lean Elab Tactic Meta in
/-- Derive checked load and store facts from byte operations once, before stepping. The
    byte width selects the existing bridge; quantified facts retain their binders. An eight-byte
    write gives a `stind.i` step only when a reached body may hold one (`mayStoreNativeInt`). A
    numeric value test of an opaque value is also stated in its unfolded form
    (`numericValueFacts`). -/
def prepareOperationFacts (facts : Array Term) : TacticM (Array Term) := withMainContext do
  let roots := (← getLCtx).foldl (init := #[← getMainTarget]) fun roots declaration =>
    if declaration.isImplementationDetail then roots else roots.push declaration.type
  -- Only an eight-byte write needs the opcode scan. Its answer is shared by all such facts.
  let nativeStoreCache ← IO.mkRef (none : Option Bool)
  let nativeStores : MetaM Bool := do
    if let some answer ← nativeStoreCache.get then return answer
    let answer ← mayStoreNativeInt roots
    nativeStoreCache.set (some answer)
    return answer
  -- `mkAppM` leaves an auto-parameter as a premise of the derived fact, so each width side
  -- condition is decided here; a premise left in place blocks the step the fact states.
  let rec narrowStores (width : Nat) (kind : Name) (written : Expr) :
      MetaM (Array (Name × Array Expr)) := do
    let byteWidth := mkNatLit width
    let scalarWidth ← mkDecideProof (mkOr (← mkEq byteWidth (mkNatLit 1))
      (mkOr (← mkEq byteWidth (mkNatLit 2)) (← mkEq byteWidth (mkNatLit 4))))
    let kindWidth := mkApp (mkConst ``CIL.NumericKind.width) (mkConst kind)
    let narrowKind ← mkDecideProof (mkNot (← mkEq kindWidth (mkNatLit 8)))
    return #[(``transfer_i32_of_write, #[written, scalarWidth]),
      (``step_stind_narrow_of_write, #[mkConst kind, written, narrowKind])]
  let operationEquation (operation : Expr) :=
    operation.isAppOfArity ``CIL.Safety.read 4 ||
      operation.isAppOfArity ``CIL.Safety.readSnapshot 4 ||
      operation.isAppOfArity ``CIL.Safety.write 4
  let mut prepared := facts
  for fact in facts do
    unless ← suppliedFactSatisfies fact (fun type => forallTelescope type fun _ conclusion => do
        if conclusion.isAppOfArity ``And 2 then return true
        let some (_, operation, _) := conclusion.consumeMData.eq? | return false
        return operationEquation operation) do continue
    let saved ← saveState
    try
      let proof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm fact none
      for part in ← equationConjuncts operationEquation proof do
        let stated ← instantiateMVars (← inferType part)
        let derived ← forallTelescope stated fun variables conclusion => do
          let some (_, operation, _) := conclusion.consumeMData.eq? | return #[]
          let reading := operation.isAppOfArity ``CIL.Safety.read 4
          let snapshot := operation.isAppOfArity ``CIL.Safety.readSnapshot 4
          let mut applied := mkAppN part variables
          -- A read stated at a closed width such as `localWidth (.aggregate 32)` derives its
          -- load at the numeral an opcode carries.
          if reading || snapshot then
            let width ← argumentAt "prepareOperationFacts" operation 2
            unless width.hasFVar || width.hasMVar || (← getNatValue? width).isSome do
              if let some value ← (Lean.Meta.evalNat (← reduce width)).run then
                let stated := mkAppN operation.getAppFn
                  (operation.getAppArgs.set! 2 (mkNatLit value))
                applied ← mkExpectedTypeHint applied
                  (conclusion.consumeMData.replace fun term =>
                    if term == operation then some stated else none)
          let mut candidates : Array (Name × Array Expr) := #[]
          if reading then
            candidates := candidates.push (``loadSnapshot_aggregate_of_read, #[applied])
          if snapshot then
            candidates := candidates.push (``loadSnapshot_aggregate_of_readSnapshot, #[applied])
          if !snapshot then
            let arguments := operation.getAppArgs
            let width := if reading then arguments[2]? else
              arguments[2]?.bind fun bytes =>
                if bytes.isAppOfArity ``numberBytes 2 then lastArgument? bytes else none
            if let some width := width then
              if let some width ← (Lean.Meta.evalNat (← reduce width)).run then
                if reading && [1, 2, 4].contains width then
                  let scalar ← mkDecideProof (mkApp (mkConst ``ScalarWidth) (mkNatLit width))
                  candidates := candidates ++ #[(``load_scalar_of_read, #[scalar, applied]),
                    (``load_scalar_signed_of_read, #[scalar, applied])]
                else
                  -- A narrow write steps a runtime-model store or the one `stind` of its width.
                  let narrowKind? := match width with
                    | 1 => some ``CIL.NumericKind.i1
                    | 2 => some ``CIL.NumericKind.i2
                    | 4 => some ``CIL.NumericKind.i4
                    | _ => none
                  let narrow ← match reading, narrowKind? with
                    | false, some kind => narrowStores width kind applied
                    | _, _ => pure #[]
                  let includeNative ← if !reading && width == 8 then nativeStores else pure false
                  let bridges : Array (Name × Array Expr) := match reading, width with
                    | true, 8 => #[(``load_word64_of_read, #[applied])]
                    | true, 16 => #[(``load_vector128_of_read, #[applied])]
                    | true, 32 => #[(``load_vector256_of_read, #[applied])]
                    | true, 64 => #[(``load_vector512_of_read, #[applied])]
                    | false, 8 =>
                      let mulBridges :=
                        match arguments[2]?.bind fun b => b.getAppArgs[0]? with
                        | some numExpr =>
                          if numExpr.consumeMData.isAppOf ``BitVec.toNat &&
                              (numExpr.consumeMData.appArg!.consumeMData.isAppOf ``HMul.hMul) then
                            #[(``step_model_bigMul64_of_write, #[applied]),
                              (``step_model_bigMul64_signed_of_write, #[applied])]
                          else #[]
                        | none => #[]
                      #[(``transfer_i64_of_write, #[applied]),
                        (``step_stind_i8_of_write, #[applied])] ++
                        (if includeNative then #[(``step_stind_i_of_write, #[applied])] else #[]) ++
                        mulBridges
                    | false, 16 => #[(``step_store128_of_write, #[applied])]
                    | false, 32 => #[(``step_store256_of_write, #[applied])]
                    | false, 64 => #[(``step_store512_of_write, #[applied])]
                    | _, _ => #[]
                  candidates := candidates ++ narrow ++ bridges
          let mut results := #[]
          for (bridge, arguments) in candidates do
            let before ← getMCtx
            try
              let result ← mkAppM bridge arguments
              let result ← instantiateMVars (← mkLambdaFVars variables result)
              if result.hasMVar then setMCtx before
              else
                -- Unification can match bytes of another width through a structure projection;
                -- such a fact is ill-typed and the kernel rejects a proof that binds it.
                check result
                results := results.push result
            catch _ => setMCtx before
          return results
        for result in derived do
          prepared := prepared.push (← Term.exprToSyntax result)
    catch _ => saved.restore
  return prepared ++ (← numericValueFacts facts)

open Lean Elab Tactic in
/-- `CIL.truth` and `facts` normalised once for a stepping loop; per-step normalisation would
    re-simp every local fact on every instruction. -/
def cilNormalisedFacts (facts : Array Term) : TacticM (Array Term) :=
  withMainContext do
    normaliseStepFacts (← `(Lean.Parser.Tactic.optConfig|))
      (← prepareOperationFacts (#[← `(CIL.truth)] ++ facts))

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cil_checked_step [$facts:term,*]) => do
    let config ← `(Lean.Parser.Tactic.optConfig|)
    let prepared ← normaliseStepFacts config (← prepareOperationFacts facts.getElems)
    withMainContext <| evalTactic (← `(tactic| cil_checked_step_normalized [$[$prepared:term],*]))

open Lean Elab Tactic Meta in
/-- Assert any compound (non-identifier) evidence term passed in `facts` (such as
    `valid.after_enterFrame enter.setup` or a `StaticWorldValid`/`WritableHomes`/`read` term) as a
    named hypothesis in the local context so `ValidCall`, slice-load, output-store, and snapshot
    lookups see it. Identifier-only fact lists return immediately with zero elaboration work. -/
private def assertInlineEvidenceFacts (facts : Array Term) : TacticM (Array Term) :=
    withMainContext do
  if facts.all (·.raw.isIdent) then return facts
  let isInlineEvidence (type : Expr) : Bool :=
    let t := type.consumeMData
    t.isAppOfArity `CIL.Safety.ValidCall 3 ||
    t.isAppOfArity `CIL.Safety.StaticWorldValid 2 ||
    t.isAppOfArity `CIL.Safety.WritableHomes 4 ||
    t.isAppOfArity `CIL.Safety.CompleteWritableHomes 4 ||
    t.isAppOfArity `CIL.Safety.NumericHomes 4 ||
    t.isAppOfArity `CIL.Safety.LoopFrame 6 ||
    t.isAppOfArity `CIL.Safety.EntryMemory 2 ||
    t.isAppOfArity ``Memory.WellFormed 1 ||
    match t.eq? with
    | some (_, lhs, _) =>
      let l := lhs.consumeMData
      l.isAppOfArity ``CIL.Safety.read 4 ||
      l.isAppOfArity ``CIL.Safety.form 2 ||
      l.isAppOfArity ``CIL.Safety.access 5 ||
      l.isAppOfArity `CIL.Safety.SpanView.validate 2
    | none => false
  let mut updated : Array Term := #[]
  for fact in facts do
    if fact.raw.isIdent then
      updated := updated.push fact
      continue
    let saved ← saveState
    let asserted? : Option Term ← try
        let proof ← Term.withoutErrToSorry <| Term.elabTerm fact none
        Term.synthesizeSyntheticMVarsNoPostponing
        let proof ← instantiateMVars proof
        let type ← instantiateMVars (← inferType proof)
        if proof.hasMVar || !isInlineEvidence type then
          saved.restore
          pure none
        else
          let present? := (← getLCtx).findDeclRev? fun d =>
            if !d.isImplementationDetail && d.type == type then some d else none
          match present? with
          | some existing => pure (some (mkIdent existing.userName))
          | none =>
            let name ← mkFreshUserName `inlineEvidence
            replaceMainGoal [(← addFact (← getMainGoal) name type proof).2]
            pure (some (mkIdent name))
      catch _ =>
        saved.restore
        pure none
    updated := updated.push (asserted?.getD fact)
  return updated

open Lean Elab Tactic in
/-- What a stepping tactic outside a loop steps with: `facts` and the object evidence facts its
    context gives (`gatherEvidenceFacts`), each normalised once. -/
def prepareStepFacts (facts : Array Term) : TacticM (Array Term) := do
  let facts ← assertInlineEvidenceFacts facts
  normaliseStepFacts (← `(Lean.Parser.Tactic.optConfig|))
    (← prepareOperationFacts (← gatherEvidenceFacts facts))

open Lean Elab Tactic in
/-- Snapshot-mode step fact preparation: gathers caller and object evidence without enumerating
    every `LoopFrame` slot on every store, keeping multi-local walks linear. -/
def prepareSnapshotStepFacts (facts : Array Term) : TacticM (Array Term) := do
  let facts ← assertInlineEvidenceFacts facts
  normaliseStepFacts (← `(Lean.Parser.Tactic.optConfig|))
    (← prepareOperationFacts (← gatherStraightLineEvidenceFacts facts))

/-- Enters an invocation and steps with normalised facts until the goal closes or a step fails.
    A child invocation uses its caller's simplification record while the facts and context match.
    Fails if it takes no step. -/
syntax "cil_checked_steps_normalized" (&"child")? "[" term,* "]" : tactic

/-- Takes a fetched `ret` through `run_return`, given the method and instruction lookups, and
    leaves the equation between the returned state and the stated result unless frame cleanup,
    `rfl` or simp with `facts` closes it. -/
macro "cil_checked_return_at " methodFound:term:max instructionFound:term:max
    "[" facts:term,* "]" : tactic =>
  `(tactic| (
    cil_strict cil_refine_by Eq.trans (CIL.Safety.run_return $methodFound $instructionFound
      (by cil_checked_step_normalized [$[$facts:term],*])
      (by cil_checked_side [$[$facts:term],*])) ?_
    try simp only [CIL.Safety.leaveFrame, List.foldl_nil, List.nil_append, List.append_nil,
      CIL.NarrowKind.extend_ite_one_zero, CIL.NarrowKind.extend_ite_ofNat_one_zero,
      List.reverse_cons, List.reverse_nil, cil_literal, BitVec.isValue,
      Bool.false_eq_true, ite_true, ite_false]
    try with_reducible rfl
    try (with_reducible simp [$[$facts:term],*]; done)))

/-- Takes a fetched step that continues in the same method through `run_next`, given the
    lookups, leaving the `run` goal at the next state. The step proof is elaborated before the
    continuation goal exists, so step facts can still assign reference and frame metavariables. -/
macro "cil_checked_next_at " methodFound:term:max instructionFound:term:max
    "[" facts:term,* "]" : tactic =>
  `(tactic| (
    cil_strict cil_refine_by Eq.trans (CIL.Safety.run_next $methodFound $instructionFound
      (by cil_checked_step_normalized [$[$facts:term],*])) ?_
    cil_stack_cleanup))

/-- Takes a fetched step that faults through `run_fault`, given the lookups; the goal's
    located fault fixes the fault the step must raise. -/
macro "cil_checked_fault_at " methodFound:term:max instructionFound:term:max
    "[" facts:term,* "]" : tactic =>
  `(tactic| cil_strict cil_refine_by CIL.Safety.run_fault $methodFound $instructionFound
    (by cil_checked_step_normalized [$[$facts:term],*]))

open Lean Elab Tactic Meta in
/-- The hypotheses `facts` name. A tactic that tries its supplied facts and then the local
    context leaves these out of the second pass, so it tries each hypothesis once. -/
def suppliedHypotheses (facts : Array Term) : TacticM (Array FVarId) := do
  let context ← getLCtx
  return facts.filterMap fun fact =>
    if fact.raw.isIdent then (context.findFromUserName? fact.raw.getId).map (·.fvarId) else none

/-- Close a child invocation with supplied exact-run or invocation-certificate evidence. -/
syntax "cil_checked_child" "[" term,* "]" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_checked_child [$facts:term,*]) => withMainContext do
    let mut candidates := facts.getElems
    let supplied ← suppliedHypotheses facts
    for declaration in ← getLCtx do
      unless declaration.isImplementationDetail || supplied.contains declaration.fvarId do
        let type := declaration.type.consumeMData
        if type.isAppOf `CIL.Safety.InvocationCertificate ||
            (type.eq?.any fun (_, left, _) => left.isAppOf ``CIL.Safety.invoke) then
          candidates := candidates.push (← Term.exprToSyntax declaration.toExpr)
    let target ← instantiateMVars (← getMainTarget)
    for candidate in candidates do
      let saved ← saveState
      try
        let proof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm candidate none
        let type := (← instantiateMVars (← inferType proof)).consumeMData
        let invocationType ← if type.isAppOf `CIL.Safety.InvocationCertificate then
          inferType (← mkAppM ``And.left #[proof])
        else pure type
        if let some (_, provided, _) := invocationType.eq? then
          if let some (_, requested, _) := target.eq? then
            if provided.isAppOf ``CIL.Safety.invoke && requested.isAppOf ``CIL.Safety.invoke then
              let providedBudget ← argumentAt "cil_checked_child" provided 1
              let requestedBudget ← argumentAt "cil_checked_child" requested 1
              let providedFuel ← getNatValue? providedBudget
              let requestedFuel ← getNatValue? requestedBudget
              -- An abstract program cannot reduce to reconcile different concrete budgets.
              let program ← argumentAt "cil_checked_child" requested 0
              -- Only a local program has a declaration; a nested `←` would also run on a constant.
              let abstract ← match program with
                | .fvar programVariable => pure (← programVariable.getDecl).value?.isNone
                | _ => pure false
              if abstract && argument? provided 0 == some program then
                if let some supplied := providedFuel then
                  if let some needed := requestedFuel then
                    if supplied != needed then
                      throwError "Child invocation has a different concrete fuel budget"
        if type.isAppOf `CIL.Safety.InvocationCertificate then
          evalTactic (← `(tactic| cil_strict exact ($candidate).1))
        else if type.eq?.any (fun (_, left, _) => left.isAppOf ``CIL.Safety.invoke) then
          evalTactic (← `(tactic| cil_strict exact $candidate))
        else throwError "Not an invocation fact"
        return
      catch _ => saved.restore
    throwError "No child invocation evidence matches the requested fuel and state"

/-- Takes a fetched call through `run_call_of_invoke`, given the lookups: the callee runs to its
    return, and the caller's continuation, on the returned values, stays open as the goal. -/
macro "cil_checked_call_open_at " methodFound:term:max instructionFound:term:max
    "[" facts:term,* "]" : tactic =>
  `(tactic| (
    cil_strict cil_refine_by CIL.Safety.run_call_of_invoke $methodFound $instructionFound
      (by cil_checked_step_normalized [$[$facts:term],*])
      (by first | cil_checked_child [$[$facts:term],*]
                | (cil_checked_steps_normalized child [$[$facts:term],*]; done)) ?_
    try (conv => lhs; arg 4; cil_literal_nat)
    cil_stack_cleanup))

open Lean Elab Tactic Meta in
/-- Instantiate `lemma` against the goal through `select`, close its method and instruction
    lookups (the premises `lookups` places from the end) with `cil_lookup`, and return both
    proofs as syntax with the fetched opcode's constructor. -/
def cilFetchedOp (lemma : Lean.Name) (select : Lean.Expr → Option Lean.Expr) (lookups : Nat)
    (facts : Array Lean.Term) : Lean.Elab.Tactic.TacticM (Lean.Term × Lean.Term × Lean.Name) := do
  -- A tactic `have` leaves the target under `mdata`, which `select` (`Expr.eq?`) does not see
  -- through.
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let (premises, _, conclusion) ←
    forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels lemma))
  let some goalPart := select target | throwError "The goal does not have the shape of {lemma}"
  let some lemmaPart := select conclusion | throwError "Unexpected statement of {lemma}"
  unless ← isDefEq lemmaPart goalPart do throwError "The goal does not have the shape of {lemma}"
  let methodFound ← entryAt "cilFetchedOp" premises (premises.size - lookups)
  let instructionFound ← entryAt "cilFetchedOp" premises (premises.size - lookups + 1)
  for proof in [methodFound, instructionFound] do
    let .mvar lookupGoal := proof
      | throwError "cilFetchedOp: expected a lookup premise, but found{indentExpr proof}"
    if ← closeKnownLookup lookupGoal then continue
    let remaining ← Tactic.run lookupGoal (evalTactic (← `(tactic| cil_lookup [$facts,*])))
    unless remaining.isEmpty do throwError "The method or instruction lookup did not close"
    rememberLookup lookupGoal
  let fetched ← instantiateMVars (← inferType instructionFound)
  let some (_, _, found) := fetched.eq? | throwError "Unexpected instruction lookup"
  let fetchedOp ← lastArgument "cilFetchedOp" found
  let operation :=
    ((← cilReducedOp? fetchedOp).bind (·.getAppFn.constName?)).getD Name.anonymous
  let lookupSyntax (proof : Expr) : TacticM Term := do
    let expected ← instantiateMVars (← inferType proof)
    let proof ← instantiateMVars proof
    let actual ← instantiateMVars (← inferType proof)
    -- Reflexivity may infer `code[pc]? = code[pc]?`; consumers need the fetched `some op`.
    Term.exprToSyntax (if actual == expected then proof else mkExpectedPropHint proof expected)
  return (← lookupSyntax methodFound, ← lookupSyntax instructionFound, operation)

open Lean Elab Tactic Meta in
/-- Derive current argument facts once for a write or empty-footprint call continuation, retaining
    old snapshots only at their original memory. When `callBelow` connects a prior `ValidCall` at
    `prevMem` to `curMem`, also derives `input_word_step_after_below` so field loads keep the
    earlier memory's `.word` expression. -/
private def cilRememberOutputFacts (call : Term) : TacticM Unit := withMainContext do
  let proof ← Term.elabTerm call none
  let proofTy := (← instantiateMVars (← inferType proof)).consumeMData
  let mut extraWordFacts : Array Term := #[]
  let env ← getEnv
  if env.contains `CIL.Safety.ValidCall.input_word_step_after_below then
    if let some #[curMem, inputs, _] := argumentsOf? proofTy `CIL.Safety.ValidCall 3 then
      let inputEntries ← try listEntries inputs catch _ => pure #[]
      unless inputEntries.isEmpty do
        let mut belowEdges : Array (Expr × Expr × Expr × Expr) := #[]
        let mut earlierValids : Array (Expr × Expr) := #[]
        let mut formedCur? : Option Expr := none
        for d in ← getLCtx do
          if d.isImplementationDetail || isWalkTailAlias d then continue
          let dt := (← instantiateMVars d.type).consumeMData
          if let some #[w, src, dst] := argumentsOf? dt `CIL.Safety.MemoryBelow 3 then
            belowEdges := belowEdges.push (w, src, dst, d.toExpr)
          else if let some #[src, dst] := argumentsOf? dt `CIL.Safety.EntryMemory 2 then
            if env.contains `CIL.Safety.EntryMemory.kept then
              belowEdges := belowEdges.push (mkApp (mkConst ``Memory.nextIdentity) src, src, dst,
                mkApp3 (mkConst `CIL.Safety.EntryMemory.kept) src dst d.toExpr)
          else if let some (_, lhs, rhs) := dt.eq? then
            if let some #[body, args, src] := argumentsOf? lhs `CIL.Safety.enterFrame 3 then
              if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                if let some #[_, _, frame, dst] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
                  if env.contains `CIL.Safety.enterFrame_preserves_caller_memory then
                    let kept := mkApp6 (mkConst `CIL.Safety.enterFrame_preserves_caller_memory)
                      body args src dst frame d.toExpr
                    belowEdges := belowEdges.push
                      (mkApp (mkConst ``Memory.nextIdentity) src, src, dst, kept)
          else if let some #[vMem, vInputs, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
            if !(← exprMemEq vMem curMem) &&
                (← withNewMCtxDepth (isDefEq vInputs inputs)) then
              earlierValids := earlierValids.push (vMem, d.toExpr)
          if formedCur?.isNone then
            if dt.isAppOfArity ``Memory.WellFormed 1 then
              if ← exprMemEq dt.appArg! curMem then
                formedCur? := some d.toExpr
        if formedCur?.isNone && env.contains `CIL.Safety.ValidCall.wellFormed then
          try formedCur? := some (← mkAppM `CIL.Safety.ValidCall.wellFormed #[proof])
          catch _ => pure ()
        if let some formedCur := formedCur? then
          let rec chainAt (prevMem dst : Expr) : MetaM (Option Expr) := do
            let wm := mkApp (mkConst ``Memory.nextIdentity) prevMem
            let mut matching : Array (Expr × Expr × Expr) := #[]
            for (w, a, b, p) in belowEdges do
              let wmMatch ← match argumentsOf? w.consumeMData ``Memory.nextIdentity 1 with
                | some #[wmMem] => exprMemEq wmMem prevMem
                | _ => withNewMCtxDepth (isDefEq w wm)
              if wmMatch then
                matching := matching.push (a, b, p)
            if matching.isEmpty then return none
            let mut frontier : Array (Expr × Array Expr) := #[(prevMem, #[])]
            let mut visited : Array Expr := #[prevMem]
            let mut head := 0
            while head < frontier.size do
              let (cur, path) := frontier[head]!
              head := head + 1
              for (a, b, edgeP) in matching do
                unless ← exprMemEq a cur do continue
                let nextPath := path.push edgeP
                if ← exprMemEq b dst then
                  let mut acc := nextPath[0]!
                  for i in [1:nextPath.size] do
                    acc ← mkAppM `CIL.Safety.MemoryBelow.trans #[acc, nextPath[i]!]
                  return some acc
                if !(← visited.anyM fun v => exprMemEq v b) then
                  visited := visited.push b
                  frontier := frontier.push (b, nextPath)
            return none
          for (prevMem, vExpr) in earlierValids do
            if let some belowExpr ← chainAt prevMem curMem then
              let vT ← Term.exprToSyntax vExpr
              let bT ← Term.exprToSyntax belowExpr
              let fT ← Term.exprToSyntax formedCur
              for (pos, view) in inputEntries do
                let viewT ← Term.exprToSyntax (← withTransparency .default <| whnf view)
                let memT ← `(List.mem_of_getElem? (i := $(quote pos)) rfl)
                extraWordFacts := extraWordFacts.push
                  (Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.input_word_step_after_below)
                    #[vT, bT, fT, viewT, memT])
              break
  let facts := extraWordFacts ++ (← validCallArgumentFacts call proofTy).map (·.2.1)
  let prepared ← normaliseStepFacts (← `(Lean.Parser.Tactic.optConfig|))
    (← prepareOperationFacts facts)
  for fact in prepared do
    discard <| assertLoopFact `cilOutputValidFact fact #[]

open Lean Meta in
/-- Extract the active `run` application at the head of a `WP` or existential execution goal in
    O(1), falling back to `find?` only for unusual goal wrappers. -/
private def activeRunTerm? (target : Expr) : Option Expr :=
  let target := target.consumeMData
  if target.isAppOfArity `CIL.Safety.WP 3 then
    let exec := (target.getArg! 1).consumeMData
    if exec.isAppOfArity `CIL.Safety.Execution 1 then
      match (exec.getArg! 0).consumeMData with
      | .lam _ _ body _ =>
        let body := body.consumeMData
        if body.isAppOfArity ``CIL.Safety.run 8 then some body
        else target.find? (·.isAppOfArity ``CIL.Safety.run 8)
      | _ => target.find? (·.isAppOfArity ``CIL.Safety.run 8)
    else target.find? (·.isAppOfArity ``CIL.Safety.run 8)
  else
    target.find? (·.isAppOfArity ``CIL.Safety.run 8)

open Lean Elab Tactic Meta in
/-- Reuse current-memory argument facts after a write or call, deriving `ValidCall` argument facts
    and `read`-based load facts lazily only on instructions that touch memory or pass references.
    Empty-stack or scalar returns consume no argument evidence. -/
def cilOutputFacts (operation : Name) : TacticM (Array Term) := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some execution := activeRunTerm? target | return #[]
  let #[_, _, _, _, _, _, stack, memory] := execution.getAppArgs | return #[]
  if operation == ``CIL.Instruction.ret then
    let stackW ← whnfD stack
    if stackW.isAppOf ``List.nil then return #[]
    if let some #[_, hd, tl] := argumentsOf? stackW ``List.cons 3 then
      if (← whnfD tl).isAppOf ``List.nil && (← whnfD hd).isAppOf ``Value.scalar then
        return #[]
  -- Scan only declarations after the non-let memory variable under `memory`'s activations, so
  -- stale output facts of earlier memories are not rescanned at every step of a call chain.
  let lctx ← getLCtx
  let (base, _) := peelActivations memory
  let startIdx := match base with
    | .fvar fid => match lctx.find? fid with
      | some d => if d.isLet then 0 else d.index + 1
      | none => 0
    | _ => 0
  let memFVar? := match base with | .fvar fid => some fid | _ => none
  let mut retained := #[]
  let mut validRetained := #[]
  let mut readRetained := #[]
  let mut calls := #[]
  let mut pendingReads := #[]
  for i in [startIdx:lctx.numIndices] do
    let some declaration := lctx.decls[i]! | continue
    let name := declaration.userName.eraseMacroScopes
    if name == `cilOutputFact then retained := retained.push declaration
    else if name == `cilOutputValidFact then validRetained := validRetained.push declaration
    else if name == `cilOutputReadFact then readRetained := readRetained.push declaration
    else if name == `cilOutputCall then calls := calls.push declaration
    else if name == `cilOutputRead then pendingReads := pendingReads.push declaration
  if retained.isEmpty && validRetained.isEmpty && readRetained.isEmpty &&
      calls.isEmpty && pendingReads.isEmpty then return #[]
  let mentionsActiveMem (ty : Expr) : Bool :=
    match memFVar? with
    | some fid => ty.containsFVar fid
    | none => true
  -- Formation and span validity survive entering an activation, so a retained `cilOutputFact`
  -- also applies when it was stated at a memory `memory` entered from.
  let entered := enteredFrom memory
  let currentFacts (markers : Array LocalDecl) : TacticM (Array Term) := withMainContext do
    let mut facts := #[]
    for declaration in markers do
      if !mentionsActiveMem declaration.type then continue
      let accepted := if declaration.userName.eraseMacroScopes == `cilOutputFact then entered
        else #[memory]
      if (← loopFactMemories declaration.type).any accepted.contains then
        facts := facts.push (← Term.exprToSyntax declaration.toExpr)
    return facts
  let validFacts ← currentFacts validRetained
  let readFacts ← currentFacts readRetained
  -- Only materialize `ValidCall` / `read` step lemmas on operations that actually read/write
  -- memory or pass references, so chains of scalar/local/arithmetic steps pay O(1) cost.
  let opMayNeedMemory :=
    [``CIL.Instruction.ldfld, ``CIL.Instruction.stfld, ``CIL.Instruction.ldind,
     ``CIL.Instruction.stind, ``CIL.Instruction.ldobj, ``CIL.Instruction.stobj,
     ``CIL.Instruction.initobj, ``CIL.Instruction.ldflda, ``CIL.Instruction.ldsflda,
     ``CIL.Instruction.ldarg, ``CIL.Instruction.call, ``CIL.Instruction.callvirt,
     ``CIL.Instruction.newobj, ``CIL.Instruction.ret].contains operation
  let opNeedsValidExpand ← do
    if !opMayNeedMemory then pure false
    else if operation == ``CIL.Instruction.call || operation == ``CIL.Instruction.callvirt then
      pure (stack.find? (fun e =>
        e.isConstOf ``Value.reference || e.isConstOf ``Value.readOnlyReference ||
        e.isConstOf ``Value.object || e.isConstOf ``Value.bufferSpan)).isSome
    else if operation == ``CIL.Instruction.ldarg then
      pure (execution.getAppArgs[4]!.find? (fun e =>
        e.isConstOf ``Value.reference || e.isConstOf ``Value.readOnlyReference)).isSome
    else pure true
  let mut expanded := false
  if opNeedsValidExpand && validFacts.isEmpty && !calls.isEmpty then
    for declaration in calls do
      let type ← instantiateMVars declaration.type
      if let some #[callMem, inputs, outputs] := argumentsOf? type `CIL.Safety.ValidCall 3 then
        if callMem == memory then
          let hasViews := !(← whnf inputs).isAppOf ``List.nil ||
            !(← whnf outputs).isAppOf ``List.nil
          if hasViews then
            cilRememberOutputFacts (← Term.exprToSyntax declaration.toExpr)
            expanded := true
            break
  if opMayNeedMemory && readFacts.isEmpty && !pendingReads.isEmpty &&
      operation != ``CIL.Instruction.ret then
    let mut readTerms : Array Term := #[]
    for declaration in pendingReads do
      if !mentionsActiveMem declaration.type then continue
      if (← loopFactMemories declaration.type).contains memory then
        readTerms := readTerms.push (← Term.exprToSyntax declaration.toExpr)
    if !readTerms.isEmpty then
      let prepared ← normaliseStepFacts (← `(Lean.Parser.Tactic.optConfig|))
        (← prepareOperationFacts readTerms)
      for fact in prepared do
        discard <| assertLoopFact `cilOutputReadFact fact #[]
      expanded := true
  if expanded then
    let allRetained ← withMainContext do
      let lctx' ← getLCtx
      let mut found := #[]
      for i in [startIdx:lctx'.numIndices] do
        let some declaration := lctx'.decls[i]! | continue
        let nm := declaration.userName.eraseMacroScopes
        if nm == `cilOutputFact || nm == `cilOutputValidFact || nm == `cilOutputReadFact ||
            nm == `cilOutputRead then
          found := found.push declaration
      return found
    return ← currentFacts allRetained
  return (← currentFacts (retained ++ pendingReads)) ++ validFacts ++ readFacts

open Lean Elab Tactic Meta in
/-- Input formation and read equations supply no checked write. Any other supplied fact keeps
    the ordinary store attempt first, including whole-step facts and custom normalization. -/
def cilOnlyInputFacts (operation : Name) (facts : Array Term) : TacticM Bool :=
  facts.allM fun fact => suppliedFactSatisfies fact fun type => do
    let some (_, left, _) := type.getForallBody.consumeMData.eq? | return false
    if left.isAppOf ``form || left.isAppOf ``read then return true
    let some #[_, op, _, _, _, _, _] := argumentsOf? left ``step 7 | return false
    -- Only known reads are excluded; a generic or custom step retains its priority.
    return op.isAppOf ``CIL.Instruction.ldfld && operation != ``CIL.Instruction.ldfld

open Lean Meta in
/-- Chain `MemoryBelow watermark src dst` from `src` to `dst` via BFS over `edges`
    (`(watermark, a, b, proof)`), requiring each edge's watermark to match `watermark`. -/
private def chainMemoryBelow (edges : Array (Expr × Expr × Expr × Expr))
    (watermark src dst : Expr) : MetaM (Option Expr) := do
  if ← withNewMCtxDepth (isDefEq src dst) then return none
  let mut matching : Array (Expr × Expr × Expr) := #[]
  for (w, a, b, p) in edges do
    if ← withNewMCtxDepth (isDefEq w watermark) then
      matching := matching.push (a, b, p)
  if matching.isEmpty then return none
  let mut frontier : Array (Expr × Option Expr) := #[(src, none)]
  let mut visited : Array Expr := #[src]
  let mut head := 0
  while head < frontier.size do
    let (cur, curProof?) := frontier[head]!
    head := head + 1
    for (a, b, edgeProof) in matching do
      unless ← withNewMCtxDepth (isDefEq a cur) do continue
      let nextProof ← match curProof? with
        | none => pure edgeProof
        | some p => mkAppM `CIL.Safety.MemoryBelow.trans #[p, edgeProof]
      if ← withNewMCtxDepth (isDefEq b dst) then return some nextProof
      if !(← visited.anyM fun v => withNewMCtxDepth (isDefEq v b)) then
        visited := visited.push b
        frontier := frontier.push (b, some nextProof)
  return none

open Lean Elab Tactic Meta in
/-- Collect all `ValidCall` hypotheses valid at `memory` (direct, struct-field, or transported
    from an earlier memory via `enterFrame`, `EntryMemory`, `MemoryBelow`, `write`, or
    `CallResult`), returning `(validProof, inputs, outputs)` triples with direct matches first. -/
private def collectValidCallsAt (memory : Expr) : TacticM (Array (Expr × Expr × Expr)) := do
  let env ← getEnv
  let mut directValids : Array (Expr × Expr × Expr) := #[]
  let mut earlierValids : Array (Expr × Expr × Expr × Expr) := #[]
  let mut enterEdges : Array (Expr × Expr × Expr) := #[]
  let mut entryEdges : Array (Expr × Expr × Expr) := #[]
  let mut belowEdges : Array (Expr × Expr × Expr × Expr) := #[]
  let mut writeEdges : Array (Expr × Expr × Expr) := #[]
  let mut callEdges : Array (Expr × Expr × Expr) := #[]
  let mut confinedEdges : Array (Expr × Expr × Expr × Expr) := #[]
  let mut constructs : Array (Expr × Expr × Expr) := #[]
  let mut formedAt : Array (Expr × Expr) := #[]
  let mut writableAccesses : Array (Expr × Expr × Expr × Expr) := #[]
  let recordSetup (setupProof setupType : Expr)
      (enters : Array (Expr × Expr × Expr))
      (belows : Array (Expr × Expr × Expr × Expr)) :
      MetaM (Array (Expr × Expr × Expr) × Array (Expr × Expr × Expr × Expr)) := do
    let some (_, lhs, rhs) := setupType.eq? | return (enters, belows)
    let some #[_, _, src] := argumentsOf? lhs `CIL.Safety.enterFrame 3 | return (enters, belows)
    let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 | return (enters, belows)
    let some #[_, _, _, dst] := argumentsOf? (← whnfR pair) ``Prod.mk 4 | return (enters, belows)
    let enters := enters.push (src, dst, setupProof)
    let mut belows := belows
    if env.contains `CIL.Safety.enterFrame_preserves_caller_memory then
      try
        let kept ← mkAppOptM `CIL.Safety.enterFrame_preserves_caller_memory
          #[none, none, none, none, none, some setupProof]
        belows := belows.push (mkApp (mkConst ``Memory.nextIdentity) src, src, dst, kept)
      catch _ => pure ()
    return (enters, belows)
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail || isWalkTailAlias declaration then continue
    let type := (← instantiateMVars declaration.type).consumeMData
    if let some #[callMemory, inputs, outputs] := argumentsOf? type `CIL.Safety.ValidCall 3 then
      formedAt := formedAt.push (callMemory,
        mkApp4 (mkConst `CIL.Safety.ValidCall.wellFormed) callMemory inputs outputs
          declaration.toExpr)
      if ← exprMemEq callMemory memory then
        directValids := directValids.push (declaration.toExpr, inputs, outputs)
      else
        earlierValids := earlierValids.push (declaration.toExpr, callMemory, inputs, outputs)
    else if type.isAppOfArity ``Memory.WellFormed 1 then
      formedAt := formedAt.push (type.appArg!, declaration.toExpr)
    else if let some #[w, src, dst] := argumentsOf? type `CIL.Safety.MemoryBelow 3 then
      belowEdges := belowEdges.push (w, src, dst, declaration.toExpr)
    else if let some #[src, dst] := argumentsOf? type `CIL.Safety.EntryMemory 2 then
      entryEdges := entryEdges.push (src, dst, declaration.toExpr)
      if env.contains `CIL.Safety.EntryMemory.kept then
        belowEdges := belowEdges.push (mkApp (mkConst ``Memory.nextIdentity) src, src, dst,
          ← mkAppM `CIL.Safety.EntryMemory.kept #[declaration.toExpr])
      if env.contains `CIL.Safety.EntryMemory.wellFormed then
        formedAt := formedAt.push (dst,
          ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[declaration.toExpr])
    else if let some #[_, _, frameMem, _, _, _] := argumentsOf? type `CIL.Safety.LoopFrame 6 then
      if env.contains `CIL.Safety.LoopFrame.wellFormed then
        formedAt := formedAt.push (frameMem,
          ← mkAppM `CIL.Safety.LoopFrame.wellFormed #[declaration.toExpr])
    else if let some #[_, _, fAfter] := argumentsOf? type `CIL.Safety.FrameInvariants 3 then
      if env.contains `CIL.Safety.FrameInvariants.formed then
        formedAt := formedAt.push (fAfter,
          ← mkAppM `CIL.Safety.FrameInvariants.formed #[declaration.toExpr])
    else if let some #[beforeMem, updMem, _, _] :=
        argumentsOf? type `CIL.Safety.ConstructStorage 4 then
      constructs := constructs.push (beforeMem, updMem, declaration.toExpr)
      if env.contains `CIL.Safety.ConstructStorage.formed then
        formedAt := formedAt.push (updMem,
          ← mkAppM `CIL.Safety.ConstructStorage.formed #[declaration.toExpr])
      if env.contains `CIL.Safety.ConstructStorage.preserved then
        try
          let kept ← mkAppM `CIL.Safety.ConstructStorage.preserved #[declaration.toExpr]
          belowEdges := belowEdges.push
            (mkApp (mkConst ``Memory.nextIdentity) beforeMem, beforeMem, updMem, kept)
        catch _ => pure ()
    else if let some #[_, _, _, _, _, _, src, dst, _] :=
        argumentsOf? type `CIL.Safety.CallResult 9 then
      callEdges := callEdges.push (src, dst, declaration.toExpr)
      if env.contains `CIL.Safety.CallResult.framed then
        try
          let fr ← mkAppM `CIL.Safety.CallResult.framed #[declaration.toExpr]
          if let some #[fp, fSrc, fDst] :=
              argumentsOf? (← instantiateMVars (← inferType fr)).consumeMData
                `CIL.Safety.Confined 3 then
            confinedEdges := confinedEdges.push (fSrc, fDst, fp, fr)
        catch _ => pure ()
    else if let some #[fp, src, dst] := argumentsOf? type `CIL.Safety.Confined 3 then
      confinedEdges := confinedEdges.push (src, dst, fp, declaration.toExpr)
      if (← whnf fp).isAppOf ``List.nil && env.contains `CIL.Safety.Confined.nil_memoryBelow then
        try
          let nb ← mkAppM `CIL.Safety.Confined.nil_memoryBelow #[declaration.toExpr]
          belowEdges := belowEdges.push (mkApp (mkConst ``Memory.nextIdentity) src, src, dst, nb)
        catch _ => pure ()
    else if let some (_, lhs, rhs) := type.eq? then
      if let some #[wSrc, _, _, _] := argumentsOf? lhs ``CIL.Safety.write 4 then
        if let some #[_, _, wDst] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
          writeEdges := writeEdges.push (wSrc, wDst, declaration.toExpr)
      else if declaration.userName.eraseMacroScopes != `snapshotAccess then
        if let some #[accMem, accRef, accWidth, _, accWriting] :=
            argumentsOf? lhs ``CIL.Safety.access 5 then
          if (← whnfR rhs).isAppOfArity ``Except.ok 3 &&
              (← whnfR accWriting).isConstOf ``Bool.true then
            writableAccesses := writableAccesses.push (accMem, accRef, accWidth, declaration.toExpr)
        else
          let (e', b') ← recordSetup declaration.toExpr type enterEdges belowEdges
          enterEdges := e'
          belowEdges := b'
      else
        let (e', b') ← recordSetup declaration.toExpr type enterEdges belowEdges
        enterEdges := e'
        belowEdges := b'
    else
      if propTypeMayHaveHead env type #[`CIL.Safety.ValidCall, ``Memory.WellFormed,
          ``CIL.Safety.access] then
        for (head, subProof, subType) in ← extractByHeadFromProof declaration.toExpr type
            #[`CIL.Safety.ValidCall, ``Memory.WellFormed, ``CIL.Safety.access] do
          if head == `CIL.Safety.ValidCall then
            if let some #[callMemory, inputs, outputs] :=
                argumentsOf? subType `CIL.Safety.ValidCall 3 then
              formedAt := formedAt.push (callMemory,
                mkApp4 (mkConst `CIL.Safety.ValidCall.wellFormed) callMemory inputs outputs
                  subProof)
              if ← exprMemEq callMemory memory then
                directValids := directValids.push (subProof, inputs, outputs)
              else
                earlierValids := earlierValids.push (subProof, callMemory, inputs, outputs)
          else if head == ``Memory.WellFormed then
            formedAt := formedAt.push (subType.appArg!, subProof)
          else if head == ``CIL.Safety.access then
            if let some (_, lhs, rhs) := subType.eq? then
              if let some #[accMem, accRef, accWidth, _, accWriting] :=
                  argumentsOf? lhs ``CIL.Safety.access 5 then
                if (← whnfR rhs).isAppOfArity ``Except.ok 3 &&
                    (← whnfR accWriting).isConstOf ``Bool.true then
                  writableAccesses := writableAccesses.push (accMem, accRef, accWidth, subProof)
      if let .const structName levels := type.getAppFn then
        if let some fieldName := findStructFieldByHead? env structName `CIL.Safety.EntryMemory then
          try
            let ep ← mkProjection declaration.toExpr fieldName
            let et := (← instantiateMVars (← inferType ep)).consumeMData
            if let some #[src, dst] := argumentsOf? et `CIL.Safety.EntryMemory 2 then
              entryEdges := entryEdges.push (src, dst, ep)
              if env.contains `CIL.Safety.EntryMemory.kept then
                belowEdges := belowEdges.push (mkApp (mkConst ``Memory.nextIdentity) src,
                  src, dst, ← mkAppM `CIL.Safety.EntryMemory.kept #[ep])
              if env.contains `CIL.Safety.EntryMemory.wellFormed then
                formedAt := formedAt.push (dst,
                  ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[ep])
          catch _ => pure ()
        let wfName := structName ++ `wellFormed
        if env.contains wfName then
          try
            let wfExpr := mkAppN (mkConst wfName levels) (type.getAppArgs.push declaration.toExpr)
            let wfType := (← instantiateMVars (← inferType wfExpr)).consumeMData
            if wfType.isAppOfArity ``Memory.WellFormed 1 then
              formedAt := formedAt.push (wfType.appArg!, wfExpr)
          catch _ => pure ()
        for fieldName in findStructFieldsByEqLhsHead env structName `CIL.Safety.enterFrame do
          try
            let sp ← mkProjection declaration.toExpr fieldName
            let st := (← instantiateMVars (← inferType sp)).consumeMData
            let (e', b') ← recordSetup sp st enterEdges belowEdges
            enterEdges := e'
            belowEdges := b'
          catch _ => pure ()
  if earlierValids.isEmpty && writableAccesses.isEmpty then return directValids
  -- Pair `ConstructStorage` with its following `CallResult` so caller `ValidCall` survives plain
  -- `cil_contract_construct` without needing an explicit `Confined []` fact.
  if !constructs.isEmpty && !callEdges.isEmpty &&
      env.contains `CIL.Safety.ConstructStorage.confined_nil &&
      env.contains `CIL.Safety.CallResult.framed &&
      env.contains `CIL.Safety.Confined.nil_memoryBelow then
    for (cBefore, cUpdated, sProof) in constructs do
      for (callSrc, callDst, cProof) in callEdges do
        if ← exprMemEq callSrc cUpdated then
          try
            let framed ← mkAppM `CIL.Safety.CallResult.framed #[cProof]
            let cNil ← mkAppM `CIL.Safety.ConstructStorage.confined_nil #[sProof, framed]
            let nb ← mkAppM `CIL.Safety.Confined.nil_memoryBelow #[cNil]
            belowEdges := belowEdges.push
              (mkApp (mkConst ``Memory.nextIdentity) cBefore, cBefore, callDst, nb)
          catch _ => pure ()
  -- Propagate `WellFormed` across `enterFrame`, `write`, and `CallResult` edges so transported
  -- `ValidCall`s work even without a standalone `memory.WellFormed` hypothesis.
  let mut formedMap : Std.HashMap FVarId Expr := {}
  let mut formedExtra : Array (Expr × Expr) := #[]
  for (fm, fp) in formedAt do
    match fm.consumeMData with
    | .fvar fid => unless formedMap.contains fid do formedMap := formedMap.insert fid fp
    | _ => formedExtra := formedExtra.push (fm, fp)
  let lookupFormed (fMap : Std.HashMap FVarId Expr) (fExt : Array (Expr × Expr)) (m : Expr) :
      MetaM (Option Expr) := do
    match m.consumeMData with
    | .fvar fid => if let some fp := fMap[fid]? then return some fp
    | _ => pure ()
    for (fm, fp) in fExt do
      if ← exprMemEq fm m then return some fp
    return none
  let mut wfQueue := formedAt
  let mut wfIdx := 0
  while wfIdx < wfQueue.size do
    let (curM, curWf) := wfQueue[wfIdx]!
    wfIdx := wfIdx + 1
    if env.contains `CIL.Safety.enterFrame_preserves_wellFormed then
      for (src, dst, eProof) in enterEdges do
        if (← exprMemEq src curM) && (← lookupFormed formedMap formedExtra dst).isNone then
          try
            let wf ← mkAppOptM `CIL.Safety.enterFrame_preserves_wellFormed
              #[none, none, none, none, none, some curWf, some eProof]
            match dst.consumeMData with
            | .fvar fid => formedMap := formedMap.insert fid wf
            | _ => formedExtra := formedExtra.push (dst, wf)
            wfQueue := wfQueue.push (dst, wf)
          catch _ => pure ()
    if env.contains `CIL.Safety.write_preserves_wellFormed then
      for (src, dst, wProof) in writeEdges do
        if (← exprMemEq src curM) && (← lookupFormed formedMap formedExtra dst).isNone then
          try
            let wf ← mkAppOptM `CIL.Safety.write_preserves_wellFormed
              #[none, none, none, none, none, some curWf, some wProof]
            match dst.consumeMData with
            | .fvar fid => formedMap := formedMap.insert fid wf
            | _ => formedExtra := formedExtra.push (dst, wf)
            wfQueue := wfQueue.push (dst, wf)
          catch _ => pure ()
    if env.contains `CIL.Safety.CallResult.wellFormed then
      for (src, dst, cProof) in callEdges do
        if (← exprMemEq src curM) && (← lookupFormed formedMap formedExtra dst).isNone then
          try
            let wf ← mkAppM `CIL.Safety.CallResult.wellFormed #[cProof, curWf]
            match dst.consumeMData with
            | .fvar fid => formedMap := formedMap.insert fid wf
            | _ => formedExtra := formedExtra.push (dst, wf)
            wfQueue := wfQueue.push (dst, wf)
          catch _ => pure ()
  let targetWf? ← lookupFormed formedMap formedExtra memory
  -- Synthesize single-output `ValidCall` proofs from writable `access` + `WellFormed` so
  -- constructor walks need no manual `ValidCall` bundle.
  if !writableAccesses.isEmpty && env.contains `CIL.Safety.ValidCall.of_writable then
    let viewTy := mkConst `CIL.Safety.ArgumentView
    let nilViews := mkApp (mkConst ``List.nil [Level.zero]) viewTy
    for (accMem, accRef, accWidth, accProof) in writableAccesses do
      if let some wfProof ← lookupFormed formedMap formedExtra accMem then
        try
          let vcProof ← mkAppM `CIL.Safety.ValidCall.of_writable #[wfProof, accProof]
          let oneView := mkApp2 (mkConst `CIL.Safety.ArgumentView.mk) accRef accWidth
          let outsExpr := mkApp3 (mkConst ``List.cons [Level.zero]) viewTy oneView nilViews
          if ← exprMemEq accMem memory then
            directValids := directValids.push (vcProof, nilViews, outsExpr)
          else
            earlierValids := earlierValids.push (vcProof, accMem, nilViews, outsExpr)
        catch _ => pure ()
  if earlierValids.isEmpty then return directValids
  let mut out := directValids
  for (vProof, vMem, inputs, outputs) in earlierValids do
    let mut transported? : Option Expr := none
    -- Walk `enterFrame` and `write` edges from `vMem`, since both preserve `ValidCall`.
    let mut reached : Array (Expr × Expr) := #[(vMem, vProof)]
    let mut rIdx := 0
    while rIdx < reached.size do
      let (curMem, curProof) := reached[rIdx]!
      rIdx := rIdx + 1
      if ← exprMemEq curMem memory then
        transported? := some curProof
        break
      if env.contains `CIL.Safety.ValidCall.after_enterFrame then
        for (eSrc, eDst, eProof) in enterEdges do
          if (← exprMemEq eSrc curMem) &&
              !(← reached.anyM fun (rm, _) => exprMemEq rm eDst) then
            try
              let nextProof ← mkAppM `CIL.Safety.ValidCall.after_enterFrame #[curProof, eProof]
              if ← exprMemEq eDst memory then
                transported? := some nextProof
                break
              reached := reached.push (eDst, nextProof)
            catch _ => pure ()
      if transported?.isSome then break
      if env.contains `CIL.Safety.ValidCall.after_memoryBelow &&
          env.contains `CIL.Safety.EntryMemory.kept &&
          env.contains `CIL.Safety.EntryMemory.wellFormed then
        for (eSrc, eDst, eProof) in entryEdges do
          if (← exprMemEq eSrc curMem) &&
              !(← reached.anyM fun (rm, _) => exprMemEq rm eDst) then
            try
              let kept ← mkAppM `CIL.Safety.EntryMemory.kept #[eProof]
              let wf ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[eProof]
              let nextProof ← mkAppM `CIL.Safety.ValidCall.after_memoryBelow #[curProof, kept, wf]
              if ← exprMemEq eDst memory then
                transported? := some nextProof
                break
              reached := reached.push (eDst, nextProof)
            catch _ => pure ()
      if transported?.isSome then break
      if env.contains `CIL.Safety.ValidCall.after_memoryBelow then
        let curNext := mkApp (mkConst ``Memory.nextIdentity) curMem
        for (bw, bSrc, bDst, bProof) in belowEdges do
          if (← exprMemEq bSrc curMem) &&
              !(← reached.anyM fun (rm, _) => exprMemEq rm bDst) &&
              (bw == curNext || (← withNewMCtxDepth (isDefEq bw curNext))) then
            if let some dstWf ← lookupFormed formedMap formedExtra bDst then
              try
                let nextProof ← mkAppM `CIL.Safety.ValidCall.after_memoryBelow
                  #[curProof, bProof, dstWf]
                if ← exprMemEq bDst memory then
                  transported? := some nextProof
                  break
                reached := reached.push (bDst, nextProof)
              catch _ => pure ()
      if transported?.isSome then break
      if env.contains `CIL.Safety.ValidCall.after_write then
        for (wSrc, wDst, wProof) in writeEdges do
          if (← exprMemEq wSrc curMem) &&
              !(← reached.anyM fun (rm, _) => exprMemEq rm wDst) then
            try
              let nextProof ← mkAppM `CIL.Safety.ValidCall.after_write #[curProof, wProof]
              if ← exprMemEq wDst memory then
                transported? := some nextProof
                break
              reached := reached.push (wDst, nextProof)
            catch _ => pure ()
      if transported?.isSome then break
    if transported?.isNone then
      if let some targetWf := targetWf? then
        for (curMem, curProof) in reached do
          let curNext := mkApp (mkConst ``Memory.nextIdentity) curMem
          if let some belowProof ← chainMemoryBelow belowEdges curNext curMem memory then
            if env.contains `CIL.Safety.ValidCall.after_memoryBelow then
              try
                transported? := some (← mkAppM `CIL.Safety.ValidCall.after_memoryBelow
                  #[curProof, belowProof, targetWf])
              catch _ => pure ()
            if transported?.isNone && env.contains `CIL.Safety.ValidCall.after_below &&
                env.contains `CIL.Safety.MemoryBelow.accessBelow then
              try
                let accBelow ← mkAppM `CIL.Safety.MemoryBelow.accessBelow #[belowProof]
                let covers ← mkAppM ``Nat.le_refl #[curNext]
                transported? := some (← mkAppM `CIL.Safety.ValidCall.after_below
                  #[curProof, accBelow, covers, targetWf])
              catch _ => pure ()
          if transported?.isSome then break
    if let some transported := transported? then
      out := out.push (transported, inputs, outputs)
    else if !confinedEdges.isEmpty && env.contains `CIL.Safety.ValidCall.outputs_only &&
        env.contains `CIL.Safety.ValidCall.after_confined then
      -- Output write authority survives any `Confined` call without input apartness.
      let viewTy := mkConst `CIL.Safety.ArgumentView
      let nilViews := mkApp (mkConst ``List.nil [Level.zero]) viewTy
      let entryTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
        (mkConst ``Reference) (mkConst ``Nat)
      try
        let mut outReached : Array (Expr × Expr) := #[]
        for (rm, rp) in reached do
          outReached := outReached.push (rm, ← mkAppM `CIL.Safety.ValidCall.outputs_only #[rp])
        let mut outHit? : Option Expr := none
        let mut oIdx := 0
        while oIdx < outReached.size && outHit?.isNone do
          let (curMem, curProof) := outReached[oIdx]!
          oIdx := oIdx + 1
          let pushOut (dst nextProof : Expr) :
              MetaM (Option Expr × Array (Expr × Expr)) := do
            if ← exprMemEq dst memory then return (some nextProof, outReached)
            if !(← outReached.anyM fun (rm, _) => exprMemEq rm dst) then
              return (none, outReached.push (dst, nextProof))
            return (none, outReached)
          for (src, dst, fp, cProof) in confinedEdges do
            unless ← exprMemEq src curMem do continue
            let some dstWf ← lookupFormed formedMap formedExtra dst | continue
            try
              let outerPred := Expr.lam `input viewTy
                (Expr.forallE `entry entryTy
                  (Expr.forallE `member
                    (mkApp5 (mkConst ``Membership.mem [Level.zero, Level.zero])
                      entryTy (mkApp (mkConst ``List [Level.zero]) entryTy)
                      (mkApp (mkConst ``List.instMembership [Level.zero]) entryTy)
                      fp (mkBVar 0))
                    (mkApp3 (mkConst `CIL.Safety.Apart)
                      (mkApp (mkConst `CIL.Safety.ArgumentView.reference) (mkBVar 2))
                      (mkApp (mkConst `CIL.Safety.ArgumentView.width) (mkBVar 2))
                      (mkBVar 1)) .default) .default) .default
              let apartNil := mkApp2 (mkConst ``CIL.Safety.forall_mem_nil [Level.zero])
                viewTy outerPred
              let nextProof ← mkAppM `CIL.Safety.ValidCall.after_confined
                #[curProof, cProof, dstWf, apartNil]
              let (hit?, nextArr) ← pushOut dst nextProof
              outReached := nextArr
              if hit?.isSome then outHit? := hit?; break
            catch _ => pure ()
          if outHit?.isSome then break
          if env.contains `CIL.Safety.ValidCall.after_write then
            for (wSrc, wDst, wProof) in writeEdges do
              unless ← exprMemEq wSrc curMem do continue
              try
                let nextProof ← mkAppM `CIL.Safety.ValidCall.after_write #[curProof, wProof]
                let (hit?, nextArr) ← pushOut wDst nextProof
                outReached := nextArr
                if hit?.isSome then outHit? := hit?; break
              catch _ => pure ()
          if outHit?.isSome then break
          if env.contains `CIL.Safety.ValidCall.after_enterFrame then
            for (eSrc, eDst, eProof) in enterEdges do
              unless ← exprMemEq eSrc curMem do continue
              try
                let nextProof ← mkAppM `CIL.Safety.ValidCall.after_enterFrame #[curProof, eProof]
                let (hit?, nextArr) ← pushOut eDst nextProof
                outReached := nextArr
                if hit?.isSome then outHit? := hit?; break
              catch _ => pure ()
        if let some hit := outHit? then
          out := out.push (hit, nilViews, outputs)
      catch _ => pure ()
  return out

open Lean Elab Tactic Meta in
/-- Materialize a checked `initobj` zeroing write on a valid output view or writable reference. -/
private def cilPrepareInitobj (program methodIdx instruction opcode memory : Expr)
    (stack : Array (Nat × Expr)) (facts : Array Term) : TacticM (Array Term) := do
  let some (_, address) := stack[0]? | return facts
  let address ← whnf address
  let some #[target] := argumentsOf? address ``Value.reference 1 | return facts
  let target ← whnf target
  let some #[reference] := argumentsOf? target ``ManagedReference.address 1 | return facts
  let bodyExpr ← match instruction.find? (·.isAppOfArity ``CIL.Method.code 1) with
    | some code => pure code.appArg!
    | none =>
      let lookup ← mkAppM ``GetElem?.getElem? #[program, methodIdx]
      let some #[_, body] := argumentsOf? (← whnf lookup) ``Option.some 2 | return facts
      pure body
  let some typeExpr := lastArgument? opcode | return facts
  let shape := mkApp2 (mkConst ``CIL.Method.valueShape) bodyExpr typeExpr
  let (shapeExpr, shapeProof?) ←
    match ← ResolutionFacts.sharedShape? ``CIL.Method.valueShape shape with
    | some (.done resolved) => pure (resolved.expr, some (← resolved.getProof))
    | _ => pure (← whnf shape, none)
  let sizeOpt ← whnf (mkApp (mkConst ``CIL.ValueShape.size?) shapeExpr)
  let some #[_, sizeExpr] := argumentsOf? sizeOpt ``Option.some 2 | return facts
  let sizeExpr ← whnf sizeExpr
  let sizeProofExpr ← match shapeProof? with
    | some proof => mkCongrArg (mkConst ``CIL.ValueShape.size?) proof
    | none => mkEqRefl sizeOpt
  let addInitStep (initialized : Ident) : TacticM Term := withMainContext do
    let initExpr ← Term.elabTerm initialized none
    let specExpr := mkApp3 initExpr bodyExpr typeExpr sizeProofExpr
    let specType ← instantiateMVars (← inferType specExpr)
    let specName ← mkFreshUserName `initobjStep
    replaceMainGoal [(← addFact (← getMainGoal) specName specType specExpr).2]
    return mkIdent specName
  if (← getEnv).contains `CIL.Safety.ValidCall.initobj_output then
    for (callProof, _, outputs) in ← collectValidCallsAt memory do
      for (position, view) in ← listEntries outputs do
        let view ← whnf view
        let some #[viewed, width] := argumentsOf? view `CIL.Safety.ArgumentView.mk 2 | continue
        unless ← withNewMCtxDepth <| isDefEq viewed reference do continue
        unless ← withNewMCtxDepth <| isDefEq width sizeExpr do continue
        let saved ← saveState
        try
          let call ← Term.exprToSyntax callProof
          let refTerm ← Term.exprToSyntax reference
          let sizeTerm ← Term.exprToSyntax sizeExpr
          let bases := #["stored", "initialized", "written", "readback", "storedCall"]
          let index := firstUnusedSuffix (← getLCtx) bases
          let names := bases.map (fun base => mkIdent (suffixedName index base))
          let #[after, initialized, written, readback, retained] := names
            | throwError "cilPrepareInitobj: expected a name for each of {bases}"
          let init := Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.initobj_output)
            #[call, refTerm, sizeTerm, ← `(List.mem_of_getElem? (i := $(quote position)) rfl)]
          Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
            obtain ⟨$after, $initialized, $written, $readback, $retained⟩ := $init))
          discard <| assertLoopFact `cilOutputCall retained #[]
          let spec ← addInitStep initialized
          return facts.push spec
        catch _ => saved.restore
  if (← getEnv).contains `CIL.Safety.step_initobj_home then
    for declaration in ← getLCtx do
      if declaration.isImplementationDetail then continue
      let type := (← instantiateMVars declaration.type).consumeMData
      let some (_, accessApp, okTerm) := type.eq? | continue
      unless okTerm.isAppOf ``Except.ok do continue
      let some #[accMem, accRef, accSize, accAlign, accWrite] :=
          argumentsOf? accessApp ``CIL.Safety.access 5 | continue
      unless ← exprMemEq accMem memory do continue
      unless ← withNewMCtxDepth <| isDefEq accRef reference do continue
      unless ← withNewMCtxDepth <| isDefEq accSize sizeExpr do continue
      unless ← withNewMCtxDepth <| isDefEq accAlign (mkNatLit 1) do continue
      unless ← withNewMCtxDepth <| isDefEq accWrite (mkConst ``Bool.true) do continue
      let saved ← saveState
      try
        let acc ← Term.exprToSyntax declaration.toExpr
        let bases := #["stored", "initialized", "written", "readback"]
        let index := firstUnusedSuffix (← getLCtx) bases
        let names := bases.map (fun base => mkIdent (suffixedName index base))
        let #[after, initialized, written, readback] := names
          | throwError "cilPrepareInitobj: expected a name for each of {bases}"
        let init := Syntax.mkApp (mkCIdent `CIL.Safety.step_initobj_home) #[acc]
        Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
          obtain ⟨$after, $initialized, $written, $readback⟩ := $init))
        let spec ← addInitStep initialized
        return facts.push spec
      catch _ => saved.restore
  return facts

open Lean Elab Tactic Meta in
/-- Match a target `reference` against a `ValidCall` output `viewed`, returning the byte delta
    `0` when `reference` equals `viewed`, or `delta` when `reference` is
    `{ viewed with offset := viewed.offset + delta }`. -/
private def cilMatchOutputReference (viewed reference : Expr) : MetaM (Option Expr) := do
  if ← withNewMCtxDepth <| isDefEq viewed reference then
    return some (mkNatLit 0)
  let refW ← whnf reference
  let some #[refAlloc, refOff] := argumentsOf? refW ``Reference.mk 2 | return none
  let viewW ← whnf viewed
  let viewAlloc ← whnf (mkApp (mkConst ``Reference.allocation) viewW)
  let viewOff ← whnf (mkApp (mkConst ``Reference.offset) viewW)
  unless ← withNewMCtxDepth <| isDefEq refAlloc viewAlloc do return none
  let refOffClean := refOff.consumeMData
  let addPair? : Option (Expr × Expr) :=
    if let some #[_, _, _, _, lhs, rhs] := argumentsOf? refOffClean ``HAdd.hAdd 6 then
      some (lhs, rhs)
    else if let some #[_, _, lhs, rhs] := argumentsOf? refOffClean ``Add.add 4 then
      some (lhs, rhs)
    else if let some #[lhs, rhs] := argumentsOf? refOffClean ``Nat.add 2 then
      some (lhs, rhs)
    else none
  if let some (lhs, rhs) := addPair? then
    if ← withNewMCtxDepth <| isDefEq lhs viewOff then
      return some (← whnf rhs)
    if ← withNewMCtxDepth <| isDefEq rhs viewOff then
      return some (← whnf lhs)
  let refOffR ← whnfR refOffClean
  if let some #[lhs, rhs] := argumentsOf? refOffR ``Nat.add 2 then
    if ← withNewMCtxDepth <| isDefEq lhs viewOff then
      return some (← whnf rhs)
    if ← withNewMCtxDepth <| isDefEq rhs viewOff then
      return some (← whnf lhs)
  -- Fallback when `Nat.add` was already reduced to a chain of `Nat.succ`.
  let mut cursor := refOffR
  let mut count : Nat := 0
  while cursor.isAppOfArity ``Nat.succ 1 do
    cursor := cursor.appArg!
    count := count + 1
  if count > 0 && (← withNewMCtxDepth <| isDefEq cursor viewOff) then
    return some (mkNatLit count)
  return none

open Lean Elab Tactic Meta in
/-- Resolve `body` from an instruction lookup equality or `program[methodIdx]?`. -/
private def cilLookupBody (program methodIdx instruction : Expr) : MetaM (Option Expr) := do
  if let some code := instruction.find? (·.isAppOfArity ``CIL.Method.code 1) then
    return some code.appArg!
  let lookup ← mkAppM ``GetElem?.getElem? #[program, methodIdx]
  let some #[_, body] := argumentsOf? (← whnf lookup) ``Option.some 2 | return none
  return some body

open Lean Meta in
/-- Reduce the outer `MethodContract.post` projection on `postTy` by unfolding the contract
    definition up to 4 steps, without unfolding terms inside the postcondition body. -/
def reduceContractPostType (postTy : Expr) : MetaM Expr := do
  let mut e := postTy.consumeMData
  for _ in [:4] do
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if fn.isConstOf `CIL.Safety.MethodContract.post && args.size ≥ 3 then
      let mut c := args[2]!.consumeMData
      for _ in [:4] do
        if c.isAppOf `CIL.Safety.MethodContract.mk then break
        match ← unfoldDefinition? c with
        | some cu => c := cu.headBeta.consumeMData
        | none => break
      let e' := mkAppN fn (args.set! 2 c)
      match ← unfoldDefinition? e' with
      | some u => e := u.headBeta.consumeMData
      | none =>
        e := (← withTransparency .reducible (whnf e')).headBeta.consumeMData
        break
    else if let .proj `CIL.Safety.MethodContract idx structExpr := fn then
      let mut c := structExpr.consumeMData
      for _ in [:4] do
        if c.isAppOf `CIL.Safety.MethodContract.mk then break
        match ← unfoldDefinition? c with
        | some cu => c := cu.headBeta.consumeMData
        | none => break
      let e' := mkAppN (.proj `CIL.Safety.MethodContract idx c) args
      e := (← withTransparency .reducible (whnf e')).headBeta.consumeMData
    else
      break
  for _ in [:4] do
    if e.isAppOf ``And || e.eq?.isSome then break
    let some u ← unfoldDefinition? e | break
    let u := u.headBeta.consumeMData
    if u == e then break
    e := u
  return e

open Lean Meta in
/-- Reduce `MethodContract.pre` and consumer `Prop` wrapper definitions on `preTy` up to 4 layers
    without unfolding atomic CIL predicates such as `StaticWorldValid`, `ValidCall`, `Apart`,
    `WordsDisjoint`, `Ne`, `Eq`, `True`, `Memory.WellFormed`, `read`, `access`, or `form`. -/
def reduceContractPreType (preTy : Expr) : MetaM Expr := do
  let isAtomicPre (t : Expr) : Bool :=
    let t := t.consumeMData
    t.isForall || t.isAppOf ``And || t.eq?.isSome || t.isConstOf ``True ||
    t.isAppOf ``Ne || t.isAppOf ``Not ||
    t.isAppOf ``CIL.Safety.Memory.WellFormed ||
    t.isAppOf ``CIL.Safety.StaticWorldValid ||
    t.isAppOf `CIL.Safety.ValidCall ||
    t.isAppOf `CIL.Safety.Apart ||
    t.isAppOf `CIL.Safety.WordsDisjoint ||
    t.isAppOf `CIL.Safety.WritableHomes ||
    t.isAppOf `CIL.Safety.CompleteWritableHomes ||
    t.isAppOf ``CIL.Safety.read ||
    t.isAppOf ``CIL.Safety.access ||
    t.isAppOf ``CIL.Safety.form ||
    t.isAppOf ``List.Pairwise
  let mut e := preTy.consumeMData
  for _ in [:4] do
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if fn.isConstOf `CIL.Safety.MethodContract.pre && args.size ≥ 3 then
      let mut c := args[2]!.consumeMData
      for _ in [:4] do
        if c.isAppOf `CIL.Safety.MethodContract.mk then break
        match ← unfoldDefinition? c with
        | some cu => c := cu.headBeta.consumeMData
        | none => break
      let e' := mkAppN fn (args.set! 2 c)
      match ← unfoldDefinition? e' with
      | some u => e := u.headBeta.consumeMData
      | none =>
        e := (← withTransparency .reducible (whnf e')).headBeta.consumeMData
        break
    else if let .proj `CIL.Safety.MethodContract idx structExpr := fn then
      let mut c := structExpr.consumeMData
      for _ in [:4] do
        if c.isAppOf `CIL.Safety.MethodContract.mk then break
        match ← unfoldDefinition? c with
        | some cu => c := cu.headBeta.consumeMData
        | none => break
      let e' := mkAppN (.proj `CIL.Safety.MethodContract idx c) args
      e := (← withTransparency .reducible (whnf e')).headBeta.consumeMData
    else
      break
  -- Unfold consumer `Prop` wrapper `def`s (not CIL predicates and not structures) up to 4 steps.
  let env ← getEnv
  for _ in [:4] do
    if isAtomicPre e then break
    let fn := e.getAppFn.consumeMData
    if let .const nm _ := fn then
      if nm.getRoot == `CIL || (getStructureInfo? env nm).isSome then break
      let some u ← unfoldDefinition? e | break
      let u := u.headBeta.consumeMData
      if u == e then break
      e := u
    else if e.isProj then
      let some u ← reduceProj? e | break
      e := u.headBeta.consumeMData
    else break
  return e

open Lean Elab Tactic Meta in
/-- Derive `form memory targetRef = .ok targetRef` from a `form`, `read`, `access`, nonempty
    `SpanView.validate`, or writable local home (`WritableHomes`, `CompleteWritableHomes`,
    `NumericHomes`, `LoopFrame.homes`, `Checked.writableHomes`) in `lctx`, transporting across
    `write`, `Confined`, `CallResult`, `EntryMemory`, `enterFrame`, and `MemoryBelow` chains. -/
def deriveFormFromContext (memory targetRef : Expr) : TacticM (Option Expr) :=
    withMainContext do
  let env ← getEnv
  -- Fast direct pass at `memory` (newest-first) before unpacking `CallResult`s or edge graphs.
  let lctx ← getLCtx
  for step in [:lctx.numIndices] do
    let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
    if decl.isImplementationDetail then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    if let some (_, lhs, rhs) := dt.eq? then
      let l := lhs.consumeMData
      if let some #[fMem, fRef] := argumentsOf? l ``CIL.Safety.form 2 then
        if (← exprMemEq fMem memory) && (← withNewMCtxDepth (isDefEq fRef targetRef)) &&
            (← whnfR rhs).isAppOfArity ``Except.ok 3 then
          return some decl.toExpr
      else if let some #[rMem, rRef, _, _] := argumentsOf? l ``CIL.Safety.read 4 then
        if (← exprMemEq rMem memory) && (← withNewMCtxDepth (isDefEq rRef targetRef)) &&
            (← whnfR rhs).isAppOfArity ``Except.ok 3 then
          if env.contains `CIL.Safety.read_reference_valid then
            try
              return some (← mkAppOptM `CIL.Safety.read_reference_valid
                #[none, none, none, none, none, some decl.toExpr])
            catch _ => pure ()
      else if let some #[aMem, aRef, _, _, _] := argumentsOf? l ``CIL.Safety.access 5 then
        if (← exprMemEq aMem memory) && (← withNewMCtxDepth (isDefEq aRef targetRef)) &&
            (← whnfR rhs).isAppOfArity ``Except.ok 3 then
          if env.contains `CIL.Safety.access_reference_valid then
            try
              return some (← mkAppOptM `CIL.Safety.access_reference_valid
                #[none, none, none, none, none, some decl.toExpr])
            catch _ => pure ()
  let belowEdgesRef ← IO.mkRef (#[] : Array (Expr × Expr × Expr × Expr))
  let writeEdgesRef ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
  let enterEdgesRef ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
  let confinedEdgesRef ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
  let callFormedRef ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
  let formedAtRef ← IO.mkRef (#[] : Array (Expr × Expr))
  let earlierFormsRef ← IO.mkRef (#[] : Array (Expr × Expr))
  let earlierValidViewsRef ← IO.mkRef (#[] : Array (Expr × Expr × Expr × Expr × Bool))
  let earlierHomesRef ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
  let rec recordFact (proof type : Expr) (depth : Nat) : TacticM (Option Expr) := do
    match depth with
    | 0 => return none
    | depth + 1 =>
      let type := type.consumeMData
      if let some #[l, r] := argumentsOf? type ``And 2 then
        if let some hit ← recordFact (mkApp3 (mkConst ``And.left) l r proof) l depth then
          return some hit
        return ← recordFact (mkApp3 (mkConst ``And.right) l r proof) r depth
      if type.isAppOfArity ``Memory.WellFormed 1 then
        formedAtRef.modify (·.push (type.appArg!, proof))
      else if let some #[callMem, inputs, outputs] :=
          argumentsOf? type `CIL.Safety.ValidCall 3 then
        formedAtRef.modify (·.push (callMem, mkApp4 (mkConst `CIL.Safety.ValidCall.wellFormed)
          callMem inputs outputs proof))
        let hasDirectForm := env.contains `CIL.Safety.ValidCall.input_formed &&
          env.contains `CIL.Safety.ValidCall.output_formed
        let hasBelowForm := env.contains `CIL.Safety.ValidCall.input_formed_after_below &&
          env.contains `CIL.Safety.ValidCall.output_formed_after_below
        if hasDirectForm || hasBelowForm then
          let findMatchingView (views : Expr) : TacticM (Option (Expr × Expr × Expr)) := do
            for (pos, head) in ← (try listEntries views catch _ => pure #[]) do
              let some (viewW, viewed, _) ← normalizeArgumentView? head | continue
              if ← withNewMCtxDepth (isDefEq viewed targetRef) then
                if let some memProof ← mkViewMemProof views viewW pos then
                  return some (viewW, viewed, memProof)
            return none
          for (views, isInput) in [(inputs, true), (outputs, false)] do
            if let some (viewW, viewed, memProof) ← findMatchingView views then
              let sameMem ← exprMemEq callMem memory
              if !sameMem && hasBelowForm then
                earlierValidViewsRef.modify (·.push (callMem, proof, viewW, memProof, isInput))
              try
                let rawFormProof ← if hasDirectForm then
                    let lemmaName := if isInput then `CIL.Safety.ValidCall.input_formed
                      else `CIL.Safety.ValidCall.output_formed
                    mkAppM lemmaName #[proof, viewW, memProof]
                  else
                    let lemmaName :=
                      if isInput then `CIL.Safety.ValidCall.input_formed_after_below
                      else `CIL.Safety.ValidCall.output_formed_after_below
                    let reflBelow ← mkAppM ``MemoryBelow.refl
                      #[mkApp (mkConst ``Memory.nextIdentity) callMem, callMem]
                    mkAppM lemmaName #[proof, reflBelow, viewW, memProof]
                let formTy ← mkEq (mkApp2 (mkConst ``CIL.Safety.form) callMem viewed)
                  (← mkAppOptM ``Except.ok
                    #[some (mkConst ``CIL.Safety.Fault), some (mkConst ``Reference),
                      some viewed])
                let formProof := mkExpectedPropHint rawFormProof formTy
                if sameMem then
                  return some formProof
                earlierFormsRef.modify (·.push (callMem, formProof))
              catch _ => pure ()
              break
      else if let some #[_, _, fMem, _, _, _] := argumentsOf? type `CIL.Safety.LoopFrame 6 then
        if env.contains `CIL.Safety.LoopFrame.wellFormed then
          formedAtRef.modify (·.push (fMem, ← mkAppM `CIL.Safety.LoopFrame.wellFormed #[proof]))
      else if let some #[srcMem, entryMem] := argumentsOf? type `CIL.Safety.EntryMemory 2 then
        if env.contains `CIL.Safety.EntryMemory.wellFormed then
          formedAtRef.modify (·.push (entryMem,
            ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[proof]))
        if env.contains `CIL.Safety.EntryMemory.kept then
          let kept ← mkAppM `CIL.Safety.EntryMemory.kept #[proof]
          belowEdgesRef.modify (·.push
            (mkApp (mkConst ``Memory.nextIdentity) srcMem, srcMem, entryMem, kept))
      else if let some #[w, srcMem, dstMem] := argumentsOf? type `CIL.Safety.MemoryBelow 3 then
        belowEdgesRef.modify (·.push (w, srcMem, dstMem, proof))
      else if let some #[_, srcMem, dstMem] := argumentsOf? type `CIL.Safety.Confined 3 then
        confinedEdgesRef.modify (·.push (srcMem, dstMem, proof))
      else if let some #[_, _, _, _, _, _, srcMem, dstMem, _] :=
          argumentsOf? type `CIL.Safety.CallResult 9 then
        callFormedRef.modify (·.push (srcMem, dstMem, proof))
        try
          let framed ← mkAppM `CIL.Safety.CallResult.framed #[proof]
          let fTy ← instantiateMVars (← inferType framed)
          let fW ← match ← unfoldDefinition? fTy.consumeMData with
            | some u => pure u.headBeta
            | none => pure fTy
          if let some hit ← recordFact (mkExpectedPropHint framed fW) fW depth then
            return some hit
        catch _ => pure ()
        try
          let post ← mkAppM `CIL.Safety.CallResult.post #[proof]
          let pTy ← instantiateMVars (← inferType post)
          let pW ← reduceContractPostType pTy
          let typedPost := mkApp2 (mkConst ``id [Level.zero]) pW post
          if let some hit ← recordFact typedPost pW depth then
            return some hit
        catch _ => pure ()
      else if let .const structName _ := type.getAppFn then
        if let some fieldName := findStructFieldByHead? env structName `CIL.Safety.EntryMemory then
          try
            let proj ← mkProjection proof fieldName
            let projType := (← instantiateMVars (← inferType proj)).consumeMData
            if let some hit ← recordFact proj projType depth then return some hit
          catch _ => pure ()
        for fieldName in findStructFieldsByEqLhsHead env structName `CIL.Safety.enterFrame do
          try
            let proj ← mkProjection proof fieldName
            let projType := (← instantiateMVars (← inferType proj)).consumeMData
            if let some hit ← recordFact proj projType depth then return some hit
          catch _ => pure ()
        if let some fieldName := findStructFieldByHead? env structName `CIL.Safety.ValidCall then
          try
            let proj ← mkProjection proof fieldName
            let projType := (← instantiateMVars (← inferType proj)).consumeMData
            if let some hit ← recordFact proj projType depth then return some hit
          catch _ => pure ()
        else if structName.getRoot != `CIL &&
            propTypeMayHaveHead env type #[`CIL.Safety.ValidCall, ``Memory.WellFormed,
              ``CIL.Safety.access] then
          if let some (.defnInfo _) := env.find? structName then
            if let some unfolded ← unfoldDefinition? type then
              let unfolded := unfolded.headBeta.consumeMData
              let typedProof := mkExpectedPropHint proof unfolded
              if let some hit ← recordFact typedProof unfolded depth then return some hit
      if env.contains `CIL.Safety.WritableHomes.writable_at &&
          env.contains `CIL.Safety.access_reference_valid then
        let homes? : Option (Expr × Expr × Expr) ←
          if let some #[hMem, _, _, slots] := argumentsOf? type `CIL.Safety.WritableHomes 4 then
            pure (some (hMem, proof, slots))
          else if let some #[hMem, _, _, slots] :=
              argumentsOf? type `CIL.Safety.CompleteWritableHomes 4 then
            if env.contains `CIL.Safety.CompleteWritableHomes.writable then
              pure (some (hMem, ← mkAppM `CIL.Safety.CompleteWritableHomes.writable #[proof],
                slots))
            else pure none
          else if let some #[hMem, _, _, slots] :=
              argumentsOf? type `CIL.Safety.NumericHomes 4 then
            if env.contains `CIL.Safety.NumericHomes.writable then
              pure (some (hMem, ← mkAppM `CIL.Safety.NumericHomes.writable #[proof], slots))
            else pure none
          else if let some #[_, _, fMem, _, slots, _] :=
              argumentsOf? type `CIL.Safety.LoopFrame 6 then
            if env.contains `CIL.Safety.LoopFrame.homes then
              pure (some (fMem, ← mkAppM `CIL.Safety.LoopFrame.homes #[proof], slots))
            else pure none
          else if let .const structName levels := type.getAppFn then
            let whName := structName ++ `writableHomes
            if env.contains whName then
              try
                let app := mkAppN (mkConst whName levels) (type.getAppArgs.push proof)
                let appType := (← instantiateMVars (← inferType app)).consumeMData
                if let some #[hMem, _, _, slots] :=
                    argumentsOf? appType `CIL.Safety.WritableHomes 4 then
                  pure (some (hMem, app, slots))
                else pure none
              catch _ => pure none
            else pure none
          else pure none
        if let some (hMem, whProof, slots) := homes? then
          if ← exprMemEq hMem memory then
            for (slotIdx, slot) in ← listEntries slots do
              let some #[_, homeRef] := argumentsOf? (← whnf slot) ``LocalSlot.bytes 2 | continue
              if ← withNewMCtxDepth (isDefEq homeRef targetRef) then
                let savedH ← saveState
                try
                  let whT ← Term.exprToSyntax whProof
                  let slotEqT ← `(show _[$(quote slotIdx)]? = some _ from rfl)
                  let accProof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
                    (← `($(mkCIdent `CIL.Safety.WritableHomes.writable_at) $whT $slotEqT)) none
                  let accProof ← instantiateMVars accProof
                  unless accProof.hasMVar do
                    return some (← mkAppOptM `CIL.Safety.access_reference_valid
                      #[none, none, none, none, none, some accProof])
                catch _ => pure ()
                savedH.restore
          else
            earlierHomesRef.modify (·.push (hMem, whProof, slots))
      if let some (_, lhs, rhs) := type.eq? then
        let lhs := lhs.consumeMData
        if let some #[wSrc, _, _, _] := argumentsOf? lhs ``CIL.Safety.write 4 then
          if let some #[_, _, wDst] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
            writeEdgesRef.modify (·.push (wSrc, wDst, proof))
        else if let some #[_, _, eSrc] := argumentsOf? lhs `CIL.Safety.enterFrame 3 then
          if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
            if let some #[_, _, _, eDst] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
              enterEdgesRef.modify (·.push (eSrc, eDst, proof))
              if env.contains `CIL.Safety.enterFrame_preserves_caller_memory then
                try
                  let kept ← mkAppOptM `CIL.Safety.enterFrame_preserves_caller_memory
                    #[none, none, none, none, none, some proof]
                  belowEdgesRef.modify (·.push
                    (mkApp (mkConst ``Memory.nextIdentity) eSrc, eSrc, eDst, kept))
                catch _ => pure ()
        else if let some #[fMem, fRef] := argumentsOf? lhs ``CIL.Safety.form 2 then
          if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
            if ← withNewMCtxDepth (isDefEq fRef targetRef) then
              if ← exprMemEq fMem memory then
                return some proof
              else
                earlierFormsRef.modify (·.push (fMem, proof))
        else if let some #[rMem, rRef, _, _] := argumentsOf? lhs ``CIL.Safety.read 4 then
          if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
            if ← withNewMCtxDepth (isDefEq rRef targetRef) then
              if env.contains `CIL.Safety.read_reference_valid then
                let fPrf ← mkAppOptM `CIL.Safety.read_reference_valid
                  #[none, none, none, none, none, some proof]
                if ← exprMemEq rMem memory then
                  return some fPrf
                else
                  earlierFormsRef.modify (·.push (rMem, fPrf))
        else if let some #[aMem, aRef, _, _, _] := argumentsOf? lhs ``CIL.Safety.access 5 then
          if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
            if ← withNewMCtxDepth (isDefEq aRef targetRef) then
              if env.contains `CIL.Safety.access_reference_valid then
                let fPrf ← mkAppOptM `CIL.Safety.access_reference_valid
                  #[none, none, none, none, none, some proof]
                if ← exprMemEq aMem memory then
                  return some fPrf
                else
                  earlierFormsRef.modify (·.push (aMem, fPrf))
        else if let some #[viewExpr, vMem] :=
            argumentsOf? lhs `CIL.Safety.SpanView.validate 2 then
          if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
            if env.contains `CIL.Safety.SpanView.validate_reference_valid then
              let viewW ← whnf viewExpr
              if let some #[refExpr, lenExpr, _, _] :=
                  argumentsOf? viewW `CIL.Safety.SpanView.mk 4 then
                if let some #[baseRef] :=
                    argumentsOf? (← whnf refExpr) ``ManagedReference.address 1 then
                  if ← withNewMCtxDepth (isDefEq baseRef targetRef) then
                    let savedPos ← saveState
                    let posType ← mkAppM ``LT.lt #[mkNatLit 0, lenExpr]
                    if let some posProof ← observing? <| Term.withoutErrToSorry <|
                        withoutRecover <| Term.withSynthesize <| Term.elabTerm
                          (← `(by first | assumption | decide)) (some posType) then
                      let posProof ← instantiateMVars posProof
                      if !posProof.hasMVar && !posProof.hasSorry then
                        if let some formProof ← observing? <|
                            mkAppM `CIL.Safety.SpanView.validate_reference_valid
                              #[proof, posProof] then
                          if ← exprMemEq vMem memory then
                            return some formProof
                          else
                            earlierFormsRef.modify (·.push (vMem, formProof))
                            return none
                    savedPos.restore
      return none
  for decl in ← getLCtx do
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if let some hit ← recordFact decl.toExpr type 4 then
      return some hit
  -- Materialize `form` proofs from earlier `WritableHomes` only if a slot matches `targetRef`.
  for (hMem, whProof, slots) in ← earlierHomesRef.get do
    for (slotIdx, slot) in ← listEntries slots do
      let some #[_, homeRef] := argumentsOf? (← whnf slot) ``LocalSlot.bytes 2 | continue
      if ← withNewMCtxDepth (isDefEq homeRef targetRef) then
        let savedH ← saveState
        try
          let whT ← Term.exprToSyntax whProof
          let slotEqT ← `(show _[$(quote slotIdx)]? = some _ from rfl)
          let accProof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
            (← `($(mkCIdent `CIL.Safety.WritableHomes.writable_at) $whT $slotEqT)) none
          let accProof ← instantiateMVars accProof
          unless accProof.hasMVar do
            let fPrf ← mkAppOptM `CIL.Safety.access_reference_valid
              #[none, none, none, none, none, some accProof]
            earlierFormsRef.modify (·.push (hMem, fPrf))
            break
        catch _ => savedH.restore
  let belowEdges ← belowEdgesRef.get
  -- Transport matching `ValidCall` views across `MemoryBelow` (including `enterFrame` and
  -- `EntryMemory`) via `ValidCall.input_formed_after_below` / `output_formed_after_below`,
  -- without requiring `Memory.WellFormed.form_below` in the environment.
  for (callMem, vProof, viewHead, memProof, isInput) in ← earlierValidViewsRef.get do
    let expectedW := mkApp (mkConst ``Memory.nextIdentity) callMem
    let lemmaName := if isInput then `CIL.Safety.ValidCall.input_formed_after_below
      else `CIL.Safety.ValidCall.output_formed_after_below
    let mut visited : Array Expr := #[callMem]
    let mut frontier : Array (Expr × Option Expr) := #[(callMem, none)]
    let mut fIdx := 0
    while fIdx < frontier.size do
      let (curM, curBelow?) := frontier[fIdx]!
      fIdx := fIdx + 1
      for (bw, bSrc, bDst, bProof) in belowEdges do
        if (← exprMemEq bSrc curM) &&
            (bw == expectedW || (← withNewMCtxDepth (isDefEq bw expectedW))) then
          let nextBelow? : Option Expr ← match curBelow? with
            | none => pure (some bProof)
            | some prevBelow =>
              try pure (some (← mkAppM ``MemoryBelow.trans #[prevBelow, bProof]))
              catch _ => pure none
          if let some nextBelow := nextBelow? then
            try
              let formAtDst ← mkAppM lemmaName #[vProof, nextBelow, viewHead, memProof]
              if ← exprMemEq bDst memory then
                return some formAtDst
              earlierFormsRef.modify (·.push (bDst, formAtDst))
            catch _ => pure ()
            if !(← visited.anyM (fun vm => exprMemEq vm bDst)) then
              visited := visited.push bDst
              frontier := frontier.push (bDst, some nextBelow)
  let earlierForms ← earlierFormsRef.get
  if earlierForms.isEmpty then return none
  -- Entering a storage-free activation preserves the meaning of reference formation.
  if let some #[caller] := argumentsOf? memory ``Memory.enterActivation 1 then
    for (source, proof) in earlierForms do
      if ← exprMemEq source caller then return some proof
  let writeEdges ← writeEdgesRef.get
  let enterEdges ← enterEdgesRef.get
  let confinedEdges ← confinedEdgesRef.get
  let callFormed ← callFormedRef.get
  -- Propagate `Memory.WellFormed` across `write` and `CallResult` edges in O(V + E) using an
  -- FVarId-indexed map (no fixed round cap so long call chains stay covered).
  let mut formedMap : Std.HashMap FVarId Expr := {}
  let mut formedExtra : Array (Expr × Expr) := #[]
  for (fm, fp) in ← formedAtRef.get do
    match fm.consumeMData with
    | .fvar fid => unless formedMap.contains fid do formedMap := formedMap.insert fid fp
    | _ => formedExtra := formedExtra.push (fm, fp)
  let lookupFormed (fMap : Std.HashMap FVarId Expr) (fExt : Array (Expr × Expr))
      (m : Expr) : MetaM (Option Expr) := do
    match m.consumeMData with
    | .fvar fid => if let some fp := fMap[fid]? then return some fp
    | _ => pure ()
    for (fm, fp) in fExt do
      if ← exprMemEq fm m then return some fp
    return none
  let mut wfQueue : Array (Expr × Expr) := ← formedAtRef.get
  let mut wfIdx := 0
  while wfIdx < wfQueue.size do
    let (curM, curWf) := wfQueue[wfIdx]!
    wfIdx := wfIdx + 1
    if env.contains `CIL.Safety.write_preserves_wellFormed then
      for (wSrc, wDst, wProof) in writeEdges do
        if ← exprMemEq wSrc curM then
          if (← lookupFormed formedMap formedExtra wDst).isNone then
            try
              let dstWf ← mkAppOptM `CIL.Safety.write_preserves_wellFormed
                #[none, none, none, none, none, some curWf, some wProof]
              match wDst.consumeMData with
              | .fvar fid => formedMap := formedMap.insert fid dstWf
              | _ => formedExtra := formedExtra.push (wDst, dstWf)
              wfQueue := wfQueue.push (wDst, dstWf)
            catch _ => pure ()
    if env.contains `CIL.Safety.enterFrame_preserves_wellFormed then
      for (eSrc, eDst, eProof) in enterEdges do
        if ← exprMemEq eSrc curM then
          if (← lookupFormed formedMap formedExtra eDst).isNone then
            try
              let dstWf ← mkAppOptM `CIL.Safety.enterFrame_preserves_wellFormed
                #[none, none, none, none, none, some curWf, some eProof]
              match eDst.consumeMData with
              | .fvar fid => formedMap := formedMap.insert fid dstWf
              | _ => formedExtra := formedExtra.push (eDst, dstWf)
              wfQueue := wfQueue.push (eDst, dstWf)
            catch _ => pure ()
    if env.contains `CIL.Safety.CallResult.wellFormed then
      for (cSrc, cDst, cProof) in callFormed do
        if ← exprMemEq cSrc curM then
          if (← lookupFormed formedMap formedExtra cDst).isNone then
            try
              let dstWf ← mkAppM `CIL.Safety.CallResult.wellFormed #[cProof, curWf]
              match cDst.consumeMData with
              | .fvar fid => formedMap := formedMap.insert fid dstWf
              | _ => formedExtra := formedExtra.push (cDst, dstWf)
              wfQueue := wfQueue.push (cDst, dstWf)
            catch _ => pure ()
  -- BFS from each earlier `(srcMem, formProof)` to `memory` over `write`, `Confined`, and
  -- `MemoryBelow` edges (visited-set bounded, no 24-step cap).
  let mut visitedFVars : Std.HashSet FVarId := {}
  let mut visitedOther : Array Expr := #[]
  let mut queue : Array (Expr × Expr) := earlierForms
  let mut idx := 0
  while idx < queue.size do
    let (curMem, curForm) := queue[idx]!
    idx := idx + 1
    let seen ← match curMem.consumeMData with
      | .fvar fid =>
        if visitedFVars.contains fid then pure true
        else do visitedFVars := visitedFVars.insert fid; pure false
      | _ => do
        if ← visitedOther.anyM fun vm => exprMemEq vm curMem then pure true
        else do visitedOther := visitedOther.push curMem; pure false
    if seen then continue
    -- 1. `write` edges (`write_preserves_form`, needs no `WellFormed`).
    if env.contains `CIL.Safety.write_preserves_form then
      for (wSrc, wDst, wProof) in writeEdges do
        if ← exprMemEq wSrc curMem then
          try
            let nextForm ← mkAppM `CIL.Safety.write_preserves_form #[wProof, curForm]
            if ← exprMemEq wDst memory then return some nextForm
            queue := queue.push (wDst, nextForm)
          catch _ => pure ()
    -- 2. `Confined` edges (`Confined.form`, needs `curMem.WellFormed`).
    if env.contains `CIL.Safety.Confined.form then
      if let some curWf ← lookupFormed formedMap formedExtra curMem then
        for (cSrc, cDst, cProof) in confinedEdges do
          if ← exprMemEq cSrc curMem then
            try
              let nextForm ← mkAppM `CIL.Safety.Confined.form #[cProof, curWf, curForm]
              if ← exprMemEq cDst memory then return some nextForm
              queue := queue.push (cDst, nextForm)
            catch _ => pure ()
    -- 3. `MemoryBelow` edges (`MemoryBelow.form` via `form_below` or `form_bound`).
    let formBoundName? : Option Name :=
      if env.contains `CIL.Safety.Memory.WellFormed.form_below then
        some `CIL.Safety.Memory.WellFormed.form_below
      else if env.contains `CIL.Safety.Memory.WellFormed.form_bound then
        some `CIL.Safety.Memory.WellFormed.form_bound
      else none
    if let (true, some formBoundName) :=
        (env.contains `CIL.Safety.MemoryBelow.form, formBoundName?) then
      if let some curWf ← lookupFormed formedMap formedExtra curMem then
        let curNext := mkApp (mkConst ``Memory.nextIdentity) curMem
        for (bw, bSrc, bDst, bProof) in belowEdges do
          if (← exprMemEq bSrc curMem) &&
              (bw == curNext || (← withNewMCtxDepth (isDefEq bw curNext))) then
            let saved ← saveState
            try
              let bound ← mkAppM formBoundName #[curWf, curForm]
              let eqForm ← mkAppOptM `CIL.Safety.MemoryBelow.form
                #[none, none, none, some bProof, some targetRef, some bound]
              let nextForm ← mkEqTrans eqForm curForm
              if ← exprMemEq bDst memory then return some nextForm
              queue := queue.push (bDst, nextForm)
            catch _ => saved.restore
  return none

open Lean Elab Tactic Meta in
/-- Materialize `form memory homeRef = .ok homeRef` for `ldarga` or `ldloca` when stepping failed
    due to a missing formation fact (such as a by-value aggregate copy or homed local). -/
private def cilPrepareLocalAddress (program methodIdx instruction opcode frameExpr argsExpr
    memory : Expr) (facts : Array Term) : TacticM (Array Term) := withMainContext do
  -- In snapshot mode, let `snapshotAddress` handle `ldloca`/`ldarga` so it also records
  -- `snapshotAccess` and `homeFormed` for subsequent helper calls.
  if (← getLCtx).any (fun d =>
      !d.isImplementationDetail && d.type.consumeMData.isAppOf `CIL.Safety.LocalSnapshots) then
    return facts
  let some idxExpr := lastArgument? opcode | return facts
  let some idx ← getNatValue? (← whnf idxExpr) | return facts
  let targetRef? : Option Expr ← do
    if opcode.isAppOfArity ``CIL.Instruction.ldloca 1 then
      let frameW ← whnf frameExpr
      if let some #[_, localsExpr, _, _, _] := argumentsOf? frameW ``Frame.mk 5 then
        let entries ← listEntries localsExpr
        if let some (_, slot) := entries[idx]? then
          if let some #[_, ref] := argumentsOf? (← whnf slot) ``LocalSlot.bytes 2 then
            pure (some ref)
          else pure none
        else pure none
      else pure none
    else if opcode.isAppOfArity ``CIL.Instruction.ldarga 1 then
      let some bodyExpr ← cilLookupBody program methodIdx instruction | pure none
      let accessVal ← whnf (mkApp2 (mkConst ``CIL.Method.argumentAccess) bodyExpr (mkNatLit idx))
      if let some #[slotIdxExpr] := argumentsOf? accessVal ``CIL.ArgumentAccess.home 1 then
        if let some slotIdx ← getNatValue? (← whnf slotIdxExpr) then
          let frameW ← whnf frameExpr
          if let some #[_, localsExpr, _, _, _] := argumentsOf? frameW ``Frame.mk 5 then
            let entries ← listEntries localsExpr
            if let some (_, slot) := entries[slotIdx]? then
              if let some #[_, ref] := argumentsOf? (← whnf slot) ``LocalSlot.bytes 2 then
                pure (some ref)
              else pure none
            else pure none
          else pure none
        else pure none
      else
        let argEntries ← listEntries argsExpr
        if let some (_, argVal) := argEntries[idx]? then
          let argW ← whnf argVal
          let addr? :=
            (argumentsOf? argW ``Value.reference 1).bind (·[0]?) <|>
            (argumentsOf? argW ``Value.readOnlyReference 1).bind (·[0]?)
          match addr? with
          | some a =>
            match argumentsOf? (← whnf a) ``ManagedReference.address 1 with
            | some #[ref] => pure (some ref)
            | _ => pure none
          | none => pure none
        else pure none
    else pure none
  let some targetRef := targetRef? | return facts
  if let some formProof ← deriveFormFromContext memory targetRef then
    let formType ← instantiateMVars (← inferType formProof)
    let formName ← mkFreshUserName `argForm
    replaceMainGoal [(← addFact (← getMainGoal) formName formType formProof).2]
    return facts.push (mkIdent formName)
  return facts

open Lean Elab Tactic Meta in
/-- Materialize a checked `add` fact for `ldflda` or `Unsafe.Add`, or `form` for `Unsafe.As`,
    `Unsafe.AsRef`, and `MemoryMarshal.GetReference`. -/
private def cilPrepareOutputAddress (program methodIdx instruction opcode memory : Expr)
    (operation : Name) (stack : Array (Nat × Expr)) (facts : Array Term) :
    TacticM (Array Term) := do
  if operation == ``CIL.Instruction.ldflda then
    unless (← getEnv).contains `CIL.Safety.ValidCall.output_field_address do return facts
    let some (_, address) := stack[0]? | return facts
    let address ← whnf address
    let some #[target] := argumentsOf? address ``Value.reference 1 | return facts
    let some #[reference] := argumentsOf? target ``ManagedReference.address 1 | return facts
    let some bodyExpr ← cilLookupBody program methodIdx instruction | return facts
    let some field := lastArgument? opcode | return facts
    let some (shape, _) ← fieldShapeKnown? bodyExpr field | return facts
    let some #[fieldOffset, width, _] := argumentsOf? shape ``CIL.FieldShape.value 3
      | return facts
    let offsetTerm ← Term.exprToSyntax (← whnf fieldOffset)
    let widthTerm ← Term.exprToSyntax (← whnf width)
    for (callProof, _, outputs) in ← collectValidCallsAt memory do
      for (position, view) in ← listEntries outputs do
        let view ← whnf view
        let some #[viewed, _] := argumentsOf? view `CIL.Safety.ArgumentView.mk 2 | continue
        unless ← withNewMCtxDepth <| isDefEq viewed reference do continue
        let saved ← saveState
        try
          let call ← Term.exprToSyntax callProof
          let viewTerm ← Term.exprToSyntax view
          let addrName := mkIdent (← mkFreshUserName `fieldAddr)
          let proof := Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.output_field_address)
            #[call, viewTerm, ← `(List.mem_of_getElem? (i := $(quote position)) rfl),
              offsetTerm, widthTerm, ← `(by dsimp only; first | decide | omega),
              ← `(by dsimp only; first | decide | omega)]
          Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
            have $addrName:ident := $proof))
          return facts.push addrName
        catch _ => saved.restore
    return facts
  if operation == ``CIL.Instruction.call then
    let some (_, top) := stack[0]? | return facts
    let topW ← whnf top
    -- Unary `Unsafe.AsRef` / `Unsafe.As` (`MemoryOp.asRef`) or `MemoryMarshal.GetReference`:
    -- derive `form memory reference` for an in-bounds offset of a `ValidCall` view, a `read`,
    -- or a valid `SpanView`. Filter on the callee's method name first so unrelated calls (like
    -- `Unsafe.SkipInit`) pay no `ValidCall` scan or `stepModelFact?` lookup.
    let calleeNameCode? : Option Nat ← match argument? opcode 0 with
      | none => pure none
      | some calleeRef => do
        let nameCode ← whnf (mkApp (mkConst ``CIL.MetadataName.code)
          (mkApp (mkConst ``CIL.Extraction.MethodRef.name) calleeRef))
        getNatValue? nameCode
    let isGetRefCandidate := calleeNameCode? == some (name!"GetReference").code
    if isGetRefCandidate then
      if let some #[spanViewExpr] := argumentsOf? topW ``Value.bufferSpan 1 then
        if let some #[refExpr, _, _, _] :=
            argumentsOf? (← whnf spanViewExpr) `CIL.Safety.SpanView.mk 4 then
          if let some #[baseRef] := argumentsOf? (← whnf refExpr) ``ManagedReference.address 1 then
            if let some formProof ← deriveFormFromContext memory baseRef then
              let formType ← instantiateMVars (← inferType formProof)
              let formName ← mkFreshUserName `cilOutputFact
              replaceMainGoal [(← addFact (← getMainGoal) formName formType formProof).2]
              return facts.push (mkIdent formName)
    let isAsRefCandidate : Bool := match calleeNameCode? with
      | some code => code == (name!"As").code || code == (name!"AsRef").code
      | none => true
    let topTarget? :=
      if !isAsRefCandidate then none
      else
        (argumentsOf? topW ``Value.reference 1).bind (·[0]?) <|>
        (argumentsOf? topW ``Value.readOnlyReference 1).bind (·[0]?)
    if let some topTarget := topTarget? then
      if let some #[topRef] := argumentsOf? (← whnf topTarget) ``ManagedReference.address 1 then
        let env ← getEnv
        let mut asRefCandidates : Array (Name × Expr × Nat × Expr × Option Expr) := #[]
        if env.contains `CIL.Safety.ValidCall.output_offset_formed then
          for (callProof, inputs, outputs) in ← collectValidCallsAt memory do
            for (position, view) in ← listEntries outputs do
              let view ← whnf view
              let some #[viewed, _] := argumentsOf? view `CIL.Safety.ArgumentView.mk 2 | continue
              if let some deltaExpr ← cilMatchOutputReference viewed topRef then
                let delta? := if topRef == viewed then none else some deltaExpr
                asRefCandidates := asRefCandidates.push
                  (`CIL.Safety.ValidCall.output_offset_formed, callProof, position, view, delta?)
            for (position, view) in ← listEntries inputs do
              let view ← whnf view
              let some #[viewed, _] := argumentsOf? view `CIL.Safety.ArgumentView.mk 2 | continue
              if let some deltaExpr ← cilMatchOutputReference viewed topRef then
                let delta? := if topRef == viewed then none else some deltaExpr
                asRefCandidates := asRefCandidates.push
                  (`CIL.Safety.ValidCall.input_offset_formed, callProof, position, view, delta?)
        if let some bodyExpr ← cilLookupBody program methodIdx instruction then
          if let some calleeRef := argument? opcode 0 then
            if let some modelFact ← stepModelFact? bodyExpr calleeRef ``CIL.CallOpcode.call
                facts then
              let modelType ← instantiateMVars (← inferType modelFact)
              if let some (_, _, rhs) := modelType.consumeMData.eq? then
                if let some #[_, model] := argumentsOf? (← whnf rhs) ``Option.some 2 then
                  if let some #[memOp] := argumentsOf? (← whnf model)
                      ``CIL.RuntimeModel.memory 1 then
                    if (← whnf memOp).isConstOf ``CIL.MemoryOp.asRef then
                      for (lemmaName, callProof, position, view, delta?) in asRefCandidates do
                        let saved ← saveState
                        try
                          let call ← Term.exprToSyntax callProof
                          let viewTerm ← Term.exprToSyntax view
                          let proof ← match delta? with
                            | none =>
                              let baseLemma :=
                                if lemmaName == `CIL.Safety.ValidCall.output_offset_formed then
                                  `CIL.Safety.ValidCall.output_formed
                                else `CIL.Safety.ValidCall.input_formed
                              pure (Syntax.mkApp (mkCIdent baseLemma)
                                #[call, viewTerm,
                                  ← `(List.mem_of_getElem? (i := $(quote position)) rfl)])
                            | some deltaExpr =>
                              let deltaTerm ← Term.exprToSyntax deltaExpr
                              pure (Syntax.mkApp (mkCIdent lemmaName)
                                #[call, viewTerm,
                                  ← `(List.mem_of_getElem? (i := $(quote position)) rfl),
                                  deltaTerm, ← `(by dsimp only; first | decide | omega)])
                          -- Match the memory left by `form_enterActivation` in the step goal.
                          let memTerm ← Term.exprToSyntax (peelActivations memory).1
                          let refTerm ← Term.exprToSyntax topRef
                          let formed ← `(@id (form $memTerm $refTerm = .ok $refTerm) $proof)
                          if let some (fact, _) ← assertLoopFact `cilOutputFact formed #[] then
                            return facts.push fact
                          saved.restore
                        catch _ => saved.restore
                      if let some formProof ← deriveFormFromContext memory topRef then
                        let formType ← instantiateMVars (← inferType formProof)
                        let formName ← mkFreshUserName `cilOutputFact
                        replaceMainGoal [(← addFact (← getMainGoal) formName formType formProof).2]
                        return facts.push (mkIdent formName)
    let some (_, belowTop) := stack[1]? | return facts
    let belowW ← whnf belowTop
    let addrOf (v : Expr) : Option Expr :=
      (argumentsOf? v ``Value.reference 1).bind (·[0]?) <|>
      (argumentsOf? v ``Value.readOnlyReference 1).bind (·[0]?)
    let (scalarExpr, addrExpr) ← match argumentsOf? topW ``Value.scalar 1, addrOf belowW with
      | some #[s], some t => pure (s, t)
      | _, _ => match argumentsOf? belowW ``Value.scalar 1, addrOf topW with
        | some #[s], some t => pure (s, t)
        | _, _ => return facts
    let some #[reference] := argumentsOf? (← whnf addrExpr) ``ManagedReference.address 1
      | return facts
    -- Check that the scalar offset is a closed literal and `reference` matches a `ValidCall`
    -- view or readable slice BEFORE calling `stepModelFact?`, so ordinary helper calls pay no
    -- model lookup cost.
    let extractBitVecNat (bits : Expr) : MetaM (Option Nat) := do
      if let some ⟨_, v⟩ ← getBitVecValue? bits then return some v.toNat
      let bitsW ← whnf bits
      if let some ⟨_, v⟩ ← getBitVecValue? bitsW then return some v.toNat
      if let some #[_, finVal] := argumentsOf? bitsW ``BitVec.ofFin 2 then
        if let some #[_, n, _] := argumentsOf? (← whnf finVal) ``Fin.mk 3 then
          return ← getNatValue? (← whnf n)
      return none
    let scalarW ← whnf scalarExpr
    let countNat? : Option Nat ← match scalarW.getAppFnArgs with
      | (``CIL.Value.i32, #[bits]) =>
        match ← extractBitVecNat bits with
        | some v => pure (if v < 2 ^ 31 then some v else none)
        | none => pure none
      | (``CIL.Value.i64, #[bits]) => extractBitVecNat bits
      | _ => pure none
    let some countNat := countNat? | return facts
    let env ← getEnv
    let mut matchedView? : Option (Name × Expr × Nat × Expr) := none
    if env.contains `CIL.Safety.ValidCall.output_element_add ||
        env.contains `CIL.Safety.ValidCall.input_element_add then
      for (callProof, inputs, outputs) in ← collectValidCallsAt memory do
        if matchedView?.isNone && env.contains `CIL.Safety.ValidCall.output_element_add then
          for (position, view) in ← listEntries outputs do
            let view ← whnf view
            let some #[viewed, _] := argumentsOf? view `CIL.Safety.ArgumentView.mk 2 | continue
            if ← withNewMCtxDepth <| isDefEq viewed reference then
              matchedView? := some (`CIL.Safety.ValidCall.output_element_add,
                callProof, position, view)
              break
        if matchedView?.isNone && env.contains `CIL.Safety.ValidCall.input_element_add then
          for (position, view) in ← listEntries inputs do
            let view ← whnf view
            let some #[viewed, _] := argumentsOf? view `CIL.Safety.ArgumentView.mk 2 | continue
            if ← withNewMCtxDepth <| isDefEq viewed reference then
              matchedView? := some (`CIL.Safety.ValidCall.input_element_add,
                callProof, position, view)
              break
        if matchedView?.isSome then break
    let mut formedExpr? : Option Expr := none
    let mut matchedRead? : Option Expr := none
    let mut earlierReads : Array (LocalDecl × Expr × Expr) := #[]
    let mut belowEdges : Array (Expr × Expr × Expr × Expr) := #[]
    let mut enterEdges : Array (Expr × Expr × Expr) := #[]
    let mut formedAt : Array (Expr × Expr) := #[]
    if matchedView?.isNone then
      for declaration in ← getLCtx do
        if declaration.isImplementationDetail || isWalkTailAlias declaration then continue
        let type := (← instantiateMVars declaration.type).consumeMData
        if type.isAppOfArity ``Memory.WellFormed 1 then
          formedAt := formedAt.push (type.appArg!, declaration.toExpr)
          if formedExpr?.isNone && (← exprMemEq type.appArg! memory) then
            formedExpr? := some declaration.toExpr
        if let some #[callMemory, inputs, outputs] := argumentsOf? type `CIL.Safety.ValidCall 3 then
          let wf := mkApp4 (mkConst `CIL.Safety.ValidCall.wellFormed)
            callMemory inputs outputs declaration.toExpr
          formedAt := formedAt.push (callMemory, wf)
          if formedExpr?.isNone && (← exprMemEq callMemory memory) then
            formedExpr? := some wf
        else if propTypeMayHaveHead env type #[`CIL.Safety.ValidCall, ``Memory.WellFormed] then
          for (head, subProof, subType) in ← extractByHeadFromProof declaration.toExpr type
              #[`CIL.Safety.ValidCall, ``Memory.WellFormed] do
            if head == ``Memory.WellFormed then
              formedAt := formedAt.push (subType.appArg!, subProof)
              if formedExpr?.isNone && (← exprMemEq subType.appArg! memory) then
                formedExpr? := some subProof
            else if let some #[callMemory, inputs, outputs] :=
                argumentsOf? subType `CIL.Safety.ValidCall 3 then
              let wf := mkApp4 (mkConst `CIL.Safety.ValidCall.wellFormed)
                callMemory inputs outputs subProof
              formedAt := formedAt.push (callMemory, wf)
              if formedExpr?.isNone && (← exprMemEq callMemory memory) then
                formedExpr? := some wf
        if let some #[srcMem, entryMem] := argumentsOf? type `CIL.Safety.EntryMemory 2 then
          if env.contains `CIL.Safety.EntryMemory.wellFormed then
            let wf ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[declaration.toExpr]
            formedAt := formedAt.push (entryMem, wf)
            if formedExpr?.isNone && (← exprMemEq entryMem memory) then
              formedExpr? := some wf
          if env.contains `CIL.Safety.EntryMemory.kept then
            let kept ← mkAppM `CIL.Safety.EntryMemory.kept #[declaration.toExpr]
            belowEdges := belowEdges.push
              (mkApp (mkConst ``Memory.nextIdentity) srcMem, srcMem, entryMem, kept)
        if let some #[w, srcMem, dstMem] := argumentsOf? type `CIL.Safety.MemoryBelow 3 then
          belowEdges := belowEdges.push (w, srcMem, dstMem, declaration.toExpr)
        if let some #[_, _, frameMem, _, _, _] := argumentsOf? type `CIL.Safety.LoopFrame 6 then
          if env.contains `CIL.Safety.LoopFrame.wellFormed then
            let wf ← mkAppM `CIL.Safety.LoopFrame.wellFormed #[declaration.toExpr]
            formedAt := formedAt.push (frameMem, wf)
            if formedExpr?.isNone && (← exprMemEq frameMem memory) then
              formedExpr? := some wf
        if let some (_, lhs, rhs) := type.eq? then
          if let some #[_, _, eSrc] := argumentsOf? lhs `CIL.Safety.enterFrame 3 then
            if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
              if let some #[_, _, _, eDst] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
                enterEdges := enterEdges.push (eSrc, eDst, declaration.toExpr)
                if env.contains `CIL.Safety.enterFrame_preserves_caller_memory then
                  try
                    let kept ← mkAppOptM `CIL.Safety.enterFrame_preserves_caller_memory
                      #[none, none, none, none, none, some declaration.toExpr]
                    belowEdges := belowEdges.push
                      (mkApp (mkConst ``Memory.nextIdentity) eSrc, eSrc, eDst, kept)
                  catch _ => pure ()
          else if matchedRead?.isNone && env.contains ``CIL.Safety.add_slice_of_read then
            if let some #[rMem, rRef, rWidth, _] := argumentsOf? lhs ``CIL.Safety.read 4 then
              if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
                if ← withNewMCtxDepth <| isDefEq rRef reference then
                  if ← exprMemEq rMem memory then
                    matchedRead? := some declaration.toExpr
                  else
                    earlierReads := earlierReads.push (declaration, rMem, rWidth)
        else if let .const structName levels := type.getAppFn then
          if let some ef := findStructFieldByHead? env structName `CIL.Safety.EntryMemory then
            try
              let ep ← mkProjection declaration.toExpr ef
              let et := (← instantiateMVars (← inferType ep)).consumeMData
              if let some #[srcMem, entryMem] := argumentsOf? et `CIL.Safety.EntryMemory 2 then
                if env.contains `CIL.Safety.EntryMemory.wellFormed then
                  let wf ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[ep]
                  formedAt := formedAt.push (entryMem, wf)
                  if formedExpr?.isNone && (← exprMemEq entryMem memory) then
                    formedExpr? := some wf
                if env.contains `CIL.Safety.EntryMemory.kept then
                  let kept ← mkAppM `CIL.Safety.EntryMemory.kept #[ep]
                  belowEdges := belowEdges.push
                    (mkApp (mkConst ``Memory.nextIdentity) srcMem, srcMem, entryMem, kept)
            catch _ => pure ()
          let wfName := structName ++ `wellFormed
          if env.contains wfName then
            try
              let wfExpr := mkAppN (mkConst wfName levels) (type.getAppArgs.push declaration.toExpr)
              let wfType := (← instantiateMVars (← inferType wfExpr)).consumeMData
              if wfType.isAppOfArity ``Memory.WellFormed 1 then
                formedAt := formedAt.push (wfType.appArg!, wfExpr)
                if formedExpr?.isNone && (← exprMemEq wfType.appArg! memory) then
                  formedExpr? := some wfExpr
            catch _ => pure ()
          for sf in findStructFieldsByEqLhsHead env structName `CIL.Safety.enterFrame do
            try
              let sp ← mkProjection declaration.toExpr sf
              let st := (← instantiateMVars (← inferType sp)).consumeMData
              if let some (_, lhs, rhs) := st.eq? then
                if let some #[_, _, eSrc] := argumentsOf? lhs `CIL.Safety.enterFrame 3 then
                  if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                    if let some #[_, _, _, eDst] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
                      enterEdges := enterEdges.push (eSrc, eDst, sp)
                      if env.contains `CIL.Safety.enterFrame_preserves_caller_memory then
                        let kept ← mkAppOptM `CIL.Safety.enterFrame_preserves_caller_memory
                          #[none, none, none, none, none, some sp]
                        belowEdges := belowEdges.push
                          (mkApp (mkConst ``Memory.nextIdentity) eSrc, eSrc, eDst, kept)
            catch _ => pure ()
      if formedExpr?.isNone && env.contains `CIL.Safety.enterFrame_preserves_wellFormed then
        for (eSrc, eDst, eProof) in enterEdges do
          if ← exprMemEq eDst memory then
            for (fMem, fProof) in formedAt do
              if ← exprMemEq fMem eSrc then
                try
                  let wf ← mkAppOptM `CIL.Safety.enterFrame_preserves_wellFormed
                    #[none, none, none, none, none, some fProof, some eProof]
                  formedExpr? := some wf
                  formedAt := formedAt.push (eDst, wf)
                  break
                catch _ => pure ()
            if formedExpr?.isSome then break
    if matchedView?.isNone && matchedRead?.isNone && env.contains ``CIL.Safety.add_slice_of_read &&
        env.contains `CIL.Safety.MemoryBelow.read then
      for (rDecl, rMem, rWidth) in earlierReads do
        let srcNext := mkApp (mkConst ``Memory.nextIdentity) rMem
        let some belowProof ← chainMemoryBelow belowEdges srcNext rMem memory | continue
        let mut srcFormed? : Option Expr := none
        for (fMem, fProof) in formedAt do
          if ← exprMemEq fMem rMem then srcFormed? := some fProof; break
        let some srcFormed := srcFormed? | continue
        let savedT ← saveState
        try
          let acc ← mkAppM ``CIL.Safety.read_access #[rDecl.toExpr]
          let bound ← mkAppM ``Memory.WellFormed.access_bound #[srcFormed, acc]
          let eqRead ← mkAppOptM `CIL.Safety.MemoryBelow.read
            #[none, none, none, some belowProof, some reference, some bound,
              some rWidth, some (mkNatLit 1)]
          matchedRead? := some (← mkEqTrans eqRead rDecl.toExpr)
          break
        catch _ => savedT.restore
    if matchedView?.isNone && (matchedRead?.isNone || formedExpr?.isNone) then return facts
    let some bodyExpr ← cilLookupBody program methodIdx instruction | return facts
    let some calleeRef := argument? opcode 0 | return facts
    let some modelFact ← stepModelFact? bodyExpr calleeRef ``CIL.CallOpcode.call facts
      | return facts
    let some (_, _, modelRhs) := (← instantiateMVars (← inferType modelFact)).eq? | return facts
    let some #[_, modelVal] := argumentsOf? (← whnf modelRhs) ``Option.some 2 | return facts
    let some #[memOp] := argumentsOf? (← whnf modelVal) ``CIL.RuntimeModel.memory 1 | return facts
    let some #[elemSizeExpr, _] := argumentsOf? (← whnf memOp) ``CIL.MemoryOp.add 2 | return facts
    let elemSizeExpr ← whnf elemSizeExpr
    let elemSizeTerm ← Term.exprToSyntax elemSizeExpr
    let countTerm := Syntax.mkNumLit (toString countNat)
    if let some (lemmaName, callProof, position, view) := matchedView? then
      let saved ← saveState
      try
        let call ← Term.exprToSyntax callProof
        let viewTerm ← Term.exprToSyntax view
        let addrName := mkIdent (← mkFreshUserName `elemAddr)
        let proof := Syntax.mkApp (mkCIdent lemmaName)
          #[call, viewTerm, ← `(List.mem_of_getElem? (i := $(quote position)) rfl),
            elemSizeTerm, countTerm, ← `(by dsimp only; first | decide | omega),
            ← `(by dsimp only; first | decide | omega)]
        Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
          have $addrName:ident := $proof))
        return facts.push addrName
      catch _ => saved.restore
    if let (some readProofExpr, some formedExpr) := (matchedRead?, formedExpr?) then
      let saved ← saveState
      try
        let formedTerm ← Term.exprToSyntax formedExpr
        let readTerm ← Term.exprToSyntax readProofExpr
        let addrName := mkIdent (← mkFreshUserName `elemAddr)
        let proof := Syntax.mkApp (mkCIdent ``CIL.Safety.add_slice_of_read)
          #[formedTerm, readTerm, elemSizeTerm, countTerm,
            ← `(by dsimp only; first | decide | omega),
            ← `(by dsimp only; first | decide | omega)]
        Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
          have $addrName:ident := $proof))
        return facts.push addrName
      catch _ => saved.restore
  return facts

open Lean Elab Tactic Meta in
/-- Extract the `Reference` inside a managed reference value on the evaluation stack. -/
private def extractStackRefAddr? (val : Expr) : MetaM (Option Expr) := do
  let valW ← whnf val
  let some addrExpr :=
    (argumentsOf? valW ``Value.reference 1).bind (·[0]?) <|>
    (argumentsOf? valW ``Value.readOnlyReference 1).bind (·[0]?)
    | return none
  let some #[r] := argumentsOf? (← whnf addrExpr) ``ManagedReference.address 1 | return none
  return some r

open Lean Elab Tactic Meta in
/-- Decode an unlinked runtime-modeled load `.call` (such as `Vector128.LoadUnsafe`,
    `Vector256.LoadUnsafe`, `Unsafe.Read`, `Unsafe.ReadUnaligned`, or `MemoryMarshal.Read`) into
    `(baseStackRef, subWidth, isSigned, isAggregate, vecLoadAt?, marshalRead?)`. -/
private def sliceLoadCallSpec? (program methodIdx instruction opcode : Expr)
    (stack : Array (Nat × Expr)) (facts : Array Term) :
    TacticM (Option (Expr × Nat × Bool × Bool × Option (Nat × Nat) × Option (Expr × Expr))) := do
  -- Fast callee-name filter so ordinary managed calls pay no `stepModelFact?` cost.
  let calleeNameCode? : Option Nat ← match argument? opcode 0 with
    | none => pure none
    | some calleeRef => do
      let nameCode ← whnf (mkApp (mkConst ``CIL.MetadataName.code)
        (mkApp (mkConst ``CIL.Extraction.MethodRef.name) calleeRef))
      getNatValue? nameCode
  let isLoadCallName : Bool := match calleeNameCode? with
    | some code =>
      code == (name!"LoadUnsafe").code || code == (name!"Load").code ||
      code == (name!"LoadAligned").code || code == (name!"LoadAlignedNonTemporal").code ||
      code == (name!"Read").code || code == (name!"ReadUnaligned").code
    | none => false
  unless isLoadCallName do return none
  let some bodyExpr ← cilLookupBody program methodIdx instruction | return none
  let some calleeRef := argument? opcode 0 | return none
  let some modelFact ← stepModelFact? bodyExpr calleeRef ``CIL.CallOpcode.call facts
    | return none
  let some (_, _, modelRhs) := (← instantiateMVars (← inferType modelFact)).eq? | return none
  let some #[_, modelVal] := argumentsOf? (← whnf modelRhs) ``Option.some 2 | return none
  let modelW ← whnf modelVal
  let rec decodeTransferKind (kindExpr : Expr) : MetaM (Option (Nat × Bool × Bool)) := do
    match (← whnf kindExpr).getAppFnArgs with
    | (``CIL.TransferKind.scalar, #[wExpr, sExpr]) =>
      let some w ← getNatValue? (← whnf wExpr) | return none
      return some (w, (← whnf sExpr).isConstOf ``Bool.true, false)
    | (``CIL.TransferKind.snapshot, #[shapeExpr]) =>
      match (← whnf shapeExpr).getAppFnArgs with
      | (``CIL.SnapshotShape.aggregate, #[wExpr]) =>
        let some w ← getNatValue? (← whnf wExpr) | return none
        return some (w, false, true)
      | (``CIL.SnapshotShape.vector128, #[]) => return some (16, false, false)
      | (``CIL.SnapshotShape.vector256, #[]) => return some (32, false, false)
      | (``CIL.SnapshotShape.vector512, #[]) => return some (64, false, false)
      | _ => return none
    | _ => return none
  if let some #[kindExpr, storeExpr] :=
      argumentsOf? modelW ``CIL.RuntimeModel.typedTransfer 2 then
    unless (← whnf storeExpr).isConstOf ``Bool.false do return none
    let some (w, signed, agg) ← decodeTransferKind kindExpr | return none
    let some (_, top) := stack[0]? | return none
    let some baseRef ← extractStackRefAddr? top | return none
    return some (baseRef, w, signed, agg, none, none)
  if let some #[memOp] := argumentsOf? modelW ``CIL.RuntimeModel.memory 1 then
    match (← whnf memOp).getAppFnArgs with
    | (``CIL.MemoryOp.load128, #[]) =>
      let some (_, top) := stack[0]? | return none
      let some baseRef ← extractStackRefAddr? top | return none
      return some (baseRef, 16, false, false, none, none)
    | (``CIL.MemoryOp.load256, #[]) =>
      let some (_, top) := stack[0]? | return none
      let some baseRef ← extractStackRefAddr? top | return none
      return some (baseRef, 32, false, false, none, none)
    | (``CIL.MemoryOp.load512, #[]) =>
      let some (_, top) := stack[0]? | return none
      let some baseRef ← extractStackRefAddr? top | return none
      return some (baseRef, 64, false, false, none, none)
    | (``CIL.MemoryOp.vectorUnsafe, #[vecW, elemSizeExpr, storeExpr, offsetExpr]) =>
      unless (← whnf storeExpr).isConstOf ``Bool.false do return none
      let vecBytes : Option Nat := match (← whnf vecW).getAppFnArgs with
        | (``CIL.UnsafeVectorWidth.vector128, #[]) => some 16
        | (``CIL.UnsafeVectorWidth.vector256, #[]) => some 32
        | _ => none
      let some vw := vecBytes | return none
      if (← whnf offsetExpr).isConstOf ``Bool.false then
        let some (_, top) := stack[0]? | return none
        let some baseRef ← extractStackRefAddr? top | return none
        return some (baseRef, vw, false, false, none, none)
      else
        let some (_, offVal) := stack[0]? | return none
        let some (_, refVal) := stack[1]? | return none
        let some #[sVal] := argumentsOf? (← whnf offVal) ``Value.scalar 1 | return none
        let some #[bits] := argumentsOf? (← whnf sVal) ``CIL.Value.i64 1 | return none
        let offNat? : Option Nat ← do
          let b := bits.consumeMData
          if let some #[_, lit, _] := argumentsOf? b ``OfNat.ofNat 3 then
            match lit.rawNatLit? with
            | some n => pure (some n)
            | none => getNatValue? lit
          else if let some #[_, n] := argumentsOf? b ``BitVec.ofNat 2 then
            getNatValue? (← whnf n)
          else if let some ⟨_, v⟩ ← getBitVecValue? b then
            pure (some v.toNat)
          else
            getNatValue? (← whnf (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) b))
        let some offNat := offNat? | return none
        let some elemNat ← getNatValue? (← whnf elemSizeExpr) | return none
        let some baseRef ← extractStackRefAddr? refVal | return none
        return some (baseRef, vw, false, false, some (elemNat, offNat), none)
    | (``CIL.MemoryOp.pointerTransfer, #[kindExpr, _, storeExpr]) =>
      unless (← whnf storeExpr).isConstOf ``Bool.false do return none
      let some (w, signed, agg) ← decodeTransferKind kindExpr | return none
      let some (_, top) := stack[0]? | return none
      let some baseRef ← extractStackRefAddr? top | return none
      return some (baseRef, w, signed, agg, none, none)
    | (``CIL.MemoryOp.marshalRead, #[kindExpr, tryReadExpr]) =>
      unless (← whnf tryReadExpr).isConstOf ``Bool.false do return none
      let some (w, signed, agg) ← decodeTransferKind kindExpr | return none
      let some (_, top) := stack[0]? | return none
      let some #[viewExpr] := argumentsOf? (← whnf top) ``Value.bufferSpan 1 | return none
      let viewW ← whnf viewExpr
      let refField := mkApp (mkConst ``SpanView.reference) viewW
      let some #[baseRef] :=
          argumentsOf? (← whnf refField) ``ManagedReference.address 1 | return none
      return some (baseRef, w, signed, agg, none, some (viewExpr, kindExpr))
    | _ => return none
  return none

open Lean Meta in
/-- A proof of `src.nextIdentity ≤ dst.nextIdentity` along the shortest chain of `edges`, where
    each edge `(a, b, proof)` proves `a.nextIdentity ≤ b.nextIdentity`. Composes `Nat.le_trans`
    only along the found path; costs O(V * E) memory comparisons. -/
def chainNextIdentityLe (edges : Array (Expr × Expr × Expr)) (src dst : Expr) :
    MetaM (Option Expr) := do
  if ← exprMemEq src dst then
    return some (← mkAppM ``Nat.le_refl #[mkApp (mkConst ``Memory.nextIdentity) src])
  let mut frontier : Array (Expr × Array Expr) := #[(src, #[])]
  let mut visited : Array Expr := #[src]
  let mut head := 0
  while head < frontier.size do
    let (cur, curPath) := frontier[head]!
    head := head + 1
    for (a, b, edgeProof) in edges do
      unless ← exprMemEq a cur do continue
      let nextPath := curPath.push edgeProof
      if ← exprMemEq b dst then
        let mut acc := nextPath[0]!
        for i in [1:nextPath.size] do
          acc ← mkAppM ``Nat.le_trans #[acc, nextPath[i]!]
        return some acc
      if !(← visited.anyM fun v => exprMemEq v b) then
        visited := visited.push b
        frontier := frontier.push (b, nextPath)
  return none

open Lean Elab Tactic Meta in
/-- Materialize a checked `loadValue` fact (and field address for `ldfld`) for `ldobj`, `ldind`,
    `ldfld`, or runtime-modeled load `.call`s from a direct, wider, or earlier `read` (or
    `ValidCall` input snapshot), transporting earlier reads across `Memory` equalities,
    `MemoryBelow`, `enterFrame`, disjoint `write`s, and `Confined` calls when apartness is
    provable from context. -/
private def cilPrepareSliceLoad (program methodIdx instruction opcode memory : Expr)
    (operation : Name) (stack : Array (Nat × Expr)) (facts : Array Term) :
    TacticM (Array Term) := do
  -- Decode call shape first so non-load `.call`s skip scanning the local context.
  let mut baseStackRef? : Option Expr := none
  let mut subWidth? : Option Nat := none
  let mut isSigned := false
  let mut isAggregate := false
  let mut fieldOffsetNat? : Option Nat := none
  let mut fieldShapeProof? : Option Expr := none
  let mut vecLoadAt? : Option (Nat × Nat) := none
  let mut marshalRead? : Option (Expr × Expr) := none
  if operation == ``CIL.Instruction.call then
    let some (bRef, w, signed, agg, vecAt?, mRead?) ←
      sliceLoadCallSpec? program methodIdx instruction opcode stack facts | return facts
    baseStackRef? := some bRef
    subWidth? := some w
    isSigned := signed
    isAggregate := agg
    vecLoadAt? := vecAt?
    marshalRead? := mRead?
  else
    let some (_, top) := stack[0]? | return facts
    baseStackRef? ← extractStackRefAddr? top
  let some baseStackRef := baseStackRef? | return facts
  -- Skip immediately when no `read`/`ValidCall`/`CallResult` exists in scope.
  let context ← getLCtx
  let env ← getEnv
  let mut hasRead := false
  let mut hasFormed := false
  for decl in context do
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    let raw := decl.type.consumeMData
    if !hasRead && (raw.hasMVar || raw.isAppOfArity `CIL.Safety.CallResult 9 ||
        propTypeMayHaveHead env raw #[`CIL.Safety.ValidCall, ``CIL.Safety.read] ||
        (raw.find? (·.isConstOf ``CIL.Safety.read)).isSome) then
      hasRead := true
    if !hasFormed && (raw.hasMVar ||
        propTypeMayHaveHead env raw #[``Memory.WellFormed, `CIL.Safety.ValidCall] ||
        raw.isAppOfArity `CIL.Safety.EntryMemory 2 ||
        raw.isAppOfArity `CIL.Safety.LoopFrame 6 ||
        raw.isAppOfArity `CIL.Safety.FrameInvariants 3 ||
        raw.isAppOfArity `CIL.Safety.ConstructStorage 4) then
      hasFormed := true
    if !hasFormed then
      if let .const structName _ := raw.getAppFn then
        if (findStructFieldByHead? env structName `CIL.Safety.EntryMemory).isSome ||
            env.contains (structName ++ `wellFormed) then
          hasFormed := true
    if hasRead && hasFormed then break
  unless hasRead do return facts
  let mut targetRef := baseStackRef
  if let some (elemNat, offNat) := vecLoadAt? then
    let byteOff := elemNat * offNat
    if byteOff > 0 then
      targetRef := mkApp2 (mkConst ``Reference.mk)
        (mkApp (mkConst ``Reference.allocation) baseStackRef)
        (mkApp2 (mkConst ``Nat.add) (mkApp (mkConst ``Reference.offset) baseStackRef)
          (mkNatLit byteOff))
  if operation == ``CIL.Instruction.ldobj then
    let some bodyExpr ← cilLookupBody program methodIdx instruction | return facts
    let some typeExpr := lastArgument? opcode | return facts
    let shape := mkApp2 (mkConst ``CIL.Method.valueShape) bodyExpr typeExpr
    let shapeExpr ← match ← ResolutionFacts.sharedShape? ``CIL.Method.valueShape shape with
      | some (.done resolved) => pure resolved.expr
      | _ => whnf shape
    match (← whnf shapeExpr).getAppFnArgs with
    | (``CIL.ValueShape.vector, #[w]) =>
      subWidth? ← getNatValue? (← whnf w)
    | (``CIL.ValueShape.primitive, #[w, signed]) =>
      subWidth? ← getNatValue? (← whnf w)
      isSigned := (← whnf signed).isConstOf ``Bool.true
    | (``CIL.ValueShape.aggregate, #[w]) =>
      subWidth? ← getNatValue? (← whnf w)
      isAggregate := true
    | _ => pure ()
  else if operation == ``CIL.Instruction.ldind then
    let some kind := lastArgument? opcode | return facts
    let kindW ← whnf kind
    subWidth? ← getNatValue? (← whnf (mkApp (mkConst ``CIL.NumericKind.width) kindW))
    isSigned := (← whnf (mkApp (mkConst ``CIL.NumericKind.signed) kindW)).isConstOf ``Bool.true
  else if operation == ``CIL.Instruction.ldfld then
    let some bodyExpr ← cilLookupBody program methodIdx instruction | return facts
    let some field := lastArgument? opcode | return facts
    let some (shape, shapeProof) ← fieldShapeKnown? bodyExpr field | return facts
    let some #[fieldOffsetExpr, wExpr, signedExpr] := argumentsOf? shape ``CIL.FieldShape.value 3
      | return facts
    let some offNat ← getNatValue? (← whnf fieldOffsetExpr) | return facts
    subWidth? ← getNatValue? (← whnf wExpr)
    isSigned := (← whnf signedExpr).isConstOf ``Bool.true
    fieldOffsetNat? := some offNat
    fieldShapeProof? := some shapeProof
    if offNat > 0 then
      targetRef := mkApp2 (mkConst ``Reference.mk)
        (mkApp (mkConst ``Reference.allocation) baseStackRef)
        (mkApp2 (mkConst ``Nat.add) (mkApp (mkConst ``Reference.offset) baseStackRef)
          (mkNatLit offNat))
  let some subWidth := subWidth? | return facts
  unless isAggregate || [1, 2, 4, 8, 16, 32, 64].contains subWidth do return facts
  let reference := targetRef
  -- Emit `loadValue` or `loadSnapshot` (plus `add` for `ldfld` / offset vector loads) from a
  -- candidate read at `memory`, building kernel terms directly when bounds are concrete so large
  -- `ValidCall` / `read` proofs never round-trip through syntax or `omega`.
  let rec emitLoadFromRead (formedExpr? : Option Expr) (readProofExpr baseRef : Expr)
      (fullWidth : Nat) : TacticM (Option (Array Term)) := do
    let some deltaExpr ← cilMatchOutputReference baseRef reference | return none
    let some deltaNat ← getNatValue? (← whnf deltaExpr) | return none
    unless deltaNat + subWidth ≤ fullWidth do return none
    let saved ← saveState
    try
      let introKernelFact (baseName : Name) (proof : Expr) : TacticM Ident := do
        let nm ← mkFreshUserName baseName
        let ty ← instantiateMVars (← inferType proof)
        let (_, nextGoal) ← (← (← getMainGoal).assert nm ty proof).intro1P
        replaceMainGoal [nextGoal]
        return mkIdent nm
      let sliceProofExpr : Expr ← if deltaNat == 0 && subWidth == fullWidth then
          pure readProofExpr
        else
          let some formedExpr := formedExpr? | saved.restore; return none
          let nonempty ← mkDecideProof
            (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit subWidth])
          if deltaNat == 0 then
            let within ← mkDecideProof
              (← mkAppM ``LE.le #[mkNatLit subWidth, mkNatLit fullWidth])
            mkAppM ``CIL.Safety.read_slice_bytes_zero
              #[formedExpr, readProofExpr, mkNatLit subWidth, nonempty, within]
          else
            let sumExpr ← mkAppM ``HAdd.hAdd #[mkNatLit deltaNat, mkNatLit subWidth]
            let within ← mkDecideProof (← mkAppM ``LE.le #[sumExpr, mkNatLit fullWidth])
            mkAppM ``CIL.Safety.read_slice_bytes
              #[formedExpr, readProofExpr, mkNatLit deltaNat, mkNatLit subWidth, nonempty, within]
      let mut outFacts := facts
      if let some offNat := fieldOffsetNat? then
        if let some shapePrf := fieldShapeProof? then
          outFacts := outFacts.push (← Term.exprToSyntax shapePrf)
        let some formedExpr := formedExpr? | saved.restore; return none
        let some baseDeltaExpr ← cilMatchOutputReference baseRef baseStackRef
          | saved.restore; return none
        let some baseDeltaNat ← getNatValue? (← whnf baseDeltaExpr) | saved.restore; return none
        unless baseDeltaNat == 0 && offNat + 1 ≤ fullWidth do saved.restore; return none
        let posPrf ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit 1])
        let boundLhs ← mkAppM ``HAdd.hAdd
          #[← mkAppM ``HMul.hMul #[mkNatLit 1, mkNatLit offNat], mkNatLit 1]
        let withinPrf ← mkDecideProof (← mkAppM ``LE.le #[boundLhs, mkNatLit fullWidth])
        let rawAdd ← mkAppM ``CIL.Safety.add_slice_of_read
          #[formedExpr, readProofExpr, mkNatLit 1, mkNatLit offNat, posPrf, withinPrf]
        let addName ← introKernelFact `sliceFieldAddr rawAdd
        if offNat == 0 then
          Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
            try simp only [Nat.one_mul, Nat.add_zero] at $addName:ident))
        else
          withMainContext do
            if let some d := (← getLCtx).findFromUserName? addName.getId then
              let addLhs := mkApp4 (mkConst ``CIL.Safety.add) memory baseStackRef (mkNatLit 1)
                (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit offNat))
              let addRhs := mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
                (mkConst ``CIL.Safety.Fault) (mkConst ``Reference) targetRef
              let cleanTy ← mkEq addLhs addRhs
              if ← withNewMCtxDepth (isDefEq d.type cleanTy) then
                replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq d.fvarId cleanTy]
        outFacts := outFacts.push addName
      if let some (elemNat, offNat) := vecLoadAt? then
        let some formedExpr := formedExpr? | saved.restore; return none
        let some baseDeltaExpr ← cilMatchOutputReference baseRef baseStackRef
          | saved.restore; return none
        let some baseDeltaNat ← getNatValue? (← whnf baseDeltaExpr) | saved.restore; return none
        unless baseDeltaNat == 0 && elemNat * offNat + elemNat ≤ fullWidth do
          saved.restore; return none
        let posPrf ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit elemNat])
        let boundLhs ← mkAppM ``HAdd.hAdd
          #[← mkAppM ``HMul.hMul #[mkNatLit elemNat, mkNatLit offNat], mkNatLit elemNat]
        let withinPrf ← mkDecideProof (← mkAppM ``LE.le #[boundLhs, mkNatLit fullWidth])
        let rawAdd ← mkAppM ``CIL.Safety.add_slice_of_read
          #[formedExpr, readProofExpr, mkNatLit elemNat, mkNatLit offNat, posPrf, withinPrf]
        let addLhs := mkApp4 (mkConst ``CIL.Safety.add) memory baseStackRef (mkNatLit elemNat)
          (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit offNat))
        let addRhs := mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
          (mkConst ``CIL.Safety.Fault) (mkConst ``Reference) targetRef
        let cleanTy ← mkEq addLhs addRhs
        let addName ←
          if ← withNewMCtxDepth (isDefEq (← inferType rawAdd) cleanTy) then
            introKernelFact `sliceVecAddr (mkApp2 (mkConst ``id [Level.zero]) cleanTy rawAdd)
          else
            let rawName ← introKernelFact `sliceVecAddr rawAdd
            Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
              try simp only [Nat.reduceMul, Nat.mul_one, Nat.one_mul, Nat.mul_zero,
                Nat.add_zero] at $rawName:ident))
            pure rawName
        outFacts := outFacts.push addName
      -- Emit the `memoryInstruction (.marshalRead kind false)` step fact from a validated byte
      -- span once a `loadValue` or `loadSnapshot` fact is in scope.
      let rec emitMarshalStep (viewExpr : Expr) (loadTransferTerm : Term)
          (curFacts : Array Term) : TacticM (Array Term) := do
        let rec matchSpanValid (proof rawTy : Expr) : MetaM (Option Expr) := do
          let mut work : Array (Expr × Expr) := #[(proof, rawTy)]
          while !work.isEmpty do
            let (p, t) := work.back!
            work := work.pop
            let dt := (← instantiateMVars t).consumeMData
            if let some #[l, r] := argumentsOf? dt ``And 2 then
              work := work.push (mkApp3 (mkConst ``And.right) l r p, r)
              work := work.push (mkApp3 (mkConst ``And.left) l r p, l)
            else if let some (_, lhs, rhs) := dt.eq? then
              if let some #[v, m] := argumentsOf? lhs.consumeMData ``SpanView.validate 2 then
                if (← whnfR rhs).isAppOfArity ``Except.ok 3 && (← exprMemEq m memory) &&
                    (← withNewMCtxDepth (isDefEq v viewExpr)) then
                  return some p
          return none
        let mut spanValid? : Option Expr := none
        let curLctx ← getLCtx
        for fact in curFacts do
          let resolved? : Option (Expr × Expr) ←
            if fact.raw.isIdent then
              pure ((curLctx.findFromUserName? fact.raw.getId).map fun d => (d.toExpr, d.type))
            else
              let savedF ← saveState
              try
                let e ← instantiateMVars (← Term.withoutErrToSorry (Term.elabTerm fact none))
                pure (some (e, ← inferType e))
              catch _ =>
                savedF.restore
                pure none
          if let some (p, t) := resolved? then
            if let some hit ← matchSpanValid p t then
              spanValid? := some hit
              break
        if spanValid?.isNone then
          for step in [:curLctx.numIndices] do
            let some decl := curLctx.decls[curLctx.numIndices - 1 - step]! | continue
            if decl.isImplementationDetail || isWalkTailAlias decl then continue
            if let some hit ← matchSpanValid decl.toExpr decl.type then
              spanValid? := some hit
              break
        let some spanValidExpr := spanValid? | return curFacts
        let marshalName := mkIdent (← mkFreshUserName `marshalReadStep)
        let spanValidTerm ← Term.exprToSyntax spanValidExpr
        let savedM ← saveState
        try
          Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
            have $marshalName:ident := CIL.Safety.memoryInstruction_marshalRead_of_valid
              $spanValidTerm
              (by
                try dsimp only
                all_goals first | rfl | assumption | omega)
              (by
                try simp only [CIL.TransferKind.width, CIL.SnapshotShape.width]
                try dsimp only
                all_goals first | decide | assumption | omega)
              $loadTransferTerm))
          return curFacts.push marshalName
        catch _ =>
          savedM.restore
          return curFacts
      if let some (viewExpr, kindExpr) := marshalRead? then
        if let some #[shapeExpr] :=
            argumentsOf? (← whnf kindExpr) ``CIL.TransferKind.snapshot 1 then
          let readName ← introKernelFact `sliceRead sliceProofExpr
          outFacts := outFacts.push readName
          let loadName := mkIdent (← mkFreshUserName `sliceLoad)
          let shapeTerm ← Term.exprToSyntax shapeExpr
          Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
            have $loadName:ident := CIL.Safety.loadSnapshot_of_read (shape := $shapeTerm) $readName
            simp only [CIL.Safety.snapshotValue_known_aggregate,
              CIL.Safety.snapshotValue_known_vector128, CIL.Safety.snapshotValue_known_vector256,
              CIL.Safety.snapshotValue_known_vector512] at $loadName:ident)))
          outFacts := outFacts.push loadName
          let transferTerm ← `(Eq.trans (CIL.Safety.loadTransfer_snapshot_eq _ _ _) $loadName)
          outFacts ← emitMarshalStep viewExpr transferTerm outFacts
          return some outFacts
      if isAggregate then
        let readName ← introKernelFact `sliceRead sliceProofExpr
        outFacts := outFacts.push readName
        if env.contains `CIL.Safety.loadSnapshot_aggregate_of_read then
          let aggPrf ← mkAppM `CIL.Safety.loadSnapshot_aggregate_of_read #[sliceProofExpr]
          let loadName ← introKernelFact `sliceLoad aggPrf
          outFacts := outFacts.push loadName
        return some outFacts
      let loadLemma := if isSigned then ``CIL.Safety.loadValue_signed_of_read
        else ``CIL.Safety.loadValue_of_read
      let scalarPrf ← mkDecideProof (mkApp (mkConst ``CIL.Safety.ScalarWidth) (mkNatLit subWidth))
      let rawLoad ← mkAppM loadLemma #[scalarPrf, sliceProofExpr]
      let rawLoadTy ← instantiateMVars (← inferType rawLoad)
      let hasNumBytes := (rawLoadTy.find? (·.isConstOf ``CIL.Safety.numberBytes)).isSome
      let loadName ←
        if !hasNumBytes && !isSigned && [4, 8, 16, 32, 64].contains subWidth then
          let cleanLoadTy? : Option Expr ← match rawLoadTy.consumeMData.eq? with
            | some (_, lhs, rhs) =>
              match argumentsOf? lhs.consumeMData ``CIL.Safety.loadValue 4,
                  argumentsOf? rhs.consumeMData ``Except.ok 3 with
              | some #[lMem, _, lW, lS], some #[_, _, numVal] =>
                let decoded? : Option Expr := match numVal.consumeMData.getAppArgs[1]? with
                  | some numArg =>
                    match subWidth with
                    | 4 => some (mkApp (mkConst ``CIL.Value.i32)
                        (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) numArg))
                    | 8 => some (mkApp (mkConst ``CIL.Value.i64)
                        (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) numArg))
                    | 16 => some (mkApp (mkConst ``CIL.Value.v128)
                        (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 128) numArg))
                    | 32 => some (mkApp (mkConst ``CIL.Value.v256)
                        (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 256) numArg))
                    | 64 => some (mkApp (mkConst ``CIL.Value.v512)
                        (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 512) numArg))
                    | _ => none
                  | none => none
                match decoded? with
                | some decVal =>
                  let newLhs := mkApp4 (mkConst ``CIL.Safety.loadValue) lMem
                    (mkApp (mkConst ``ManagedReference.address) reference) lW lS
                  let newRhs := mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
                    (mkConst ``CIL.Safety.Fault) (mkConst ``CIL.Value) decVal
                  pure (some (← mkEq newLhs newRhs))
                | none => pure none
              | _, _ => pure none
            | none => pure none
          match cleanLoadTy? with
          | some cleanTy =>
            if ← withNewMCtxDepth (isDefEq rawLoadTy cleanTy) then
              introKernelFact `sliceLoad (mkApp2 (mkConst ``id [Level.zero]) cleanTy rawLoad)
            else
              let nm ← introKernelFact `sliceLoad rawLoad
              Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
                simp only [CIL.Safety.numericOfWidth, CIL.Safety.signedOfWidth,
                  CIL.Safety.decode_word32, CIL.Safety.decode_word64, CIL.Safety.decode_vector128,
                  CIL.Safety.decode_vector256, CIL.Safety.decode_vector512] at $nm:ident))
              pure nm
          | none =>
            let nm ← introKernelFact `sliceLoad rawLoad
            Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
              simp only [CIL.Safety.numericOfWidth, CIL.Safety.signedOfWidth,
                CIL.Safety.decode_word32, CIL.Safety.decode_word64, CIL.Safety.decode_vector128,
                CIL.Safety.decode_vector256, CIL.Safety.decode_vector512] at $nm:ident))
            pure nm
        else
          let nm ← introKernelFact `sliceLoad rawLoad
          Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
            simp only [CIL.Safety.numericOfWidth, CIL.Safety.signedOfWidth,
              CIL.Safety.decode_word32, CIL.Safety.decode_word64, CIL.Safety.decode_vector128,
              CIL.Safety.decode_vector256, CIL.Safety.decode_vector512] at $nm:ident))
          withMainContext do
            if let some decl := (← getLCtx).findFromUserName? nm.getId then
              let ty ← instantiateMVars decl.type
              if let some (_, lhs, rhs) := ty.consumeMData.eq? then
                if let some #[lMem, _, lW, lS] :=
                    argumentsOf? lhs.consumeMData ``CIL.Safety.loadValue 4 then
                  let newLhs := mkApp4 (mkConst ``CIL.Safety.loadValue) lMem
                    (mkApp (mkConst ``ManagedReference.address) reference) lW lS
                  let newTy ← mkEq newLhs rhs
                  let savedNorm ← saveState
                  try
                    replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq decl.fvarId newTy]
                  catch _ => savedNorm.restore
          pure nm
      outFacts := outFacts.push loadName
      if let some (viewExpr, _) := marshalRead? then
        let transferTerm ← `(CIL.Safety.loadTransfer_scalar_of_loadValue (by decide) $loadName)
        outFacts ← emitMarshalStep viewExpr transferTerm outFacts
      return some outFacts
    catch _ =>
      saved.restore
      return none
  -- Fast pass: skip immediately if a matching `loadValue` (for `ldind`/`ldobj`) or `argumentRead`
  -- `ldfld` step lemma is already in scope at `memory`; otherwise check direct `read`s at `memory`
  -- (newest-first) before unpacking `CallResult`s or building memory edge graphs.
  let signedCtor := if isSigned then ``Bool.true else ``Bool.false
  let mut directFormed? : Option Expr := none
  let mut directReads : Array (Expr × Expr × Nat) := #[]
  for step in [:context.numIndices] do
    let some decl := context.decls[context.numIndices - 1 - step]! | continue
    if decl.isImplementationDetail then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    if directFormed?.isNone && dt.isAppOfArity ``Memory.WellFormed 1 then
      if ← exprMemEq dt.appArg! memory then directFormed? := some decl.toExpr
    else if let some (_, lhs, rhs) := dt.eq? then
      let lhsC := lhs.consumeMData
      if operation != ``CIL.Instruction.ldfld && marshalRead?.isNone then
        if let some #[lMem, lAddr, lWidth, lSigned] :=
            argumentsOf? lhsC ``CIL.Safety.loadValue 4 then
          if (← exprMemEq lMem memory) && (← whnf lSigned).isConstOf signedCtor &&
              (← whnfR rhs).isAppOfArity ``Except.ok 3 then
            if (← getNatValue? (← whnf lWidth)) == some subWidth then
              if let some #[lRef] := argumentsOf? (← whnf lAddr) ``ManagedReference.address 1 then
                if lRef == reference || (← withNewMCtxDepth (isDefEq lRef reference)) then
                  return facts
      if let some #[rMem, baseRef, widthExpr, _] :=
          argumentsOf? lhsC ``CIL.Safety.read 4 then
        if (← exprMemEq rMem memory) && (← whnfR rhs).isAppOfArity ``Except.ok 3 then
          if let some fullWidth ← getNatValue? (← whnf widthExpr) then
            if subWidth ≤ fullWidth then
              directReads := directReads.push (decl.toExpr, baseRef, fullWidth)
    else if let some offNat := fieldOffsetNat? then
      -- Skip `ldfld` preparation when an `argumentRead` step lemma already covers this field.
      if dt.isForall && decl.userName.eraseMacroScopes == `argumentRead then
        let mut cur := dt
        let mut shapeOk := false
        while cur.isForall do
          match cur with
          | .forallE _ dom body _ =>
            if !shapeOk then
              if let some (_, _, rhs) := dom.consumeMData.eq? then
                if let some #[oE, wE, sE] :=
                    argumentsOf? rhs.consumeMData ``CIL.FieldShape.value 3 then
                  if !oE.hasLooseBVars && !wE.hasLooseBVars && !sE.hasLooseBVars then
                    if (← getNatValue? (← whnf oE)) == some offNat &&
                        (← getNatValue? (← whnf wE)) == some subWidth &&
                        (← whnf sE).isConstOf signedCtor then
                      shapeOk := true
            cur := body.consumeMData
          | _ => break
        if shapeOk then
          if let some (_, lhs, rhs) := cur.eq? then
            if rhs.consumeMData.isAppOfArity ``Except.ok 3 then
              if let some #[_, opE, _, _, _, stE, sMem] :=
                  argumentsOf? lhs.consumeMData ``step 7 then
                if !sMem.hasLooseBVars && opE.consumeMData.isAppOf ``CIL.Instruction.ldfld &&
                    (← exprMemEq sMem memory) then
                  if let some #[_, headVal, _] := argumentsOf? stE.consumeMData ``List.cons 3 then
                    let aExpr? :=
                      (argumentsOf? headVal.consumeMData ``Value.reference 1).bind (·[0]?) <|>
                      (argumentsOf? headVal.consumeMData ``Value.readOnlyReference 1).bind (·[0]?)
                    if let some aExpr := aExpr? then
                      if let some #[sRef] :=
                          argumentsOf? aExpr.consumeMData ``ManagedReference.address 1 then
                        if !sRef.hasLooseBVars &&
                            (sRef == baseStackRef ||
                              (← withNewMCtxDepth (isDefEq sRef baseStackRef))) then
                          return facts
  for (rp, br, fw) in directReads do
    if let some res ← emitLoadFromRead directFormed? rp br fw then
      return res
  let context ← getLCtx
  -- Unpack `And` (via an explicit worklist) and `CallResult` (`framed` + `post`) once for read
  -- transport.
  let rec collectHyps (rootProof rootType : Expr) (acc : Array (Expr × Expr)) :
      MetaM (Array (Expr × Expr)) := do
    let mut acc := acc
    let mut work : Array (Expr × Expr × Nat) := #[(rootProof, rootType, 3)]
    while !work.isEmpty do
      let (proof, type, depth) := work.back!
      work := work.pop
      let dt := (← instantiateMVars type).consumeMData
      acc := acc.push (proof, dt)
      if let some #[l, r] := argumentsOf? dt ``And 2 then
        work := work.push (mkApp3 (mkConst ``And.right) l r proof, r, depth)
        work := work.push (mkApp3 (mkConst ``And.left) l r proof, l, depth)
      else if depth > 0 && dt.isAppOfArity `CIL.Safety.CallResult 9 then
        if env.contains `CIL.Safety.CallResult.framed then
          try
            let fr ← mkAppM `CIL.Safety.CallResult.framed #[proof]
            let frTyRaw := (← instantiateMVars (← inferType fr)).consumeMData
            let frTy ← unfoldContractProjections frTyRaw
            let typedFr := if frTy == frTyRaw then fr
              else mkApp2 (mkConst ``id [Level.zero]) frTy fr
            acc := acc.push (typedFr, frTy)
          catch _ => pure ()
        if env.contains `CIL.Safety.CallResult.post then
          try
            let po ← mkAppM `CIL.Safety.CallResult.post #[proof]
            let poTy ← reduceContractPostType (← instantiateMVars (← inferType po))
            let typedPo := mkApp2 (mkConst ``id [Level.zero]) poTy po
            work := work.push (typedPo, poTy, depth - 1)
          catch _ => pure ()
      else if depth > 0 && dt.isAppOf `CIL.Safety.MethodContract.pre then
        try
          let reduced ← reduceContractPreType dt
          if reduced != dt then
            let typed := mkApp2 (mkConst ``id [Level.zero]) reduced proof
            work := work.push (typed, reduced, depth - 1)
        catch _ => pure ()
      else if dt.isAppOfArity ``List.Pairwise 3 || dt.isAppOfArity ``List.Nodup 2 then
        for (pairPrf, pairTy) in ← unpackPairwiseExprs proof dt do
          work := work.push (pairPrf, pairTy, depth)
      else if depth > 0 then
        if let .const structName _ := dt.getAppFn then
          let sliceTargets : Array Name := #[
            `CIL.Safety.ValidCall, ``Memory.WellFormed, ``CIL.Safety.read, ``CIL.Safety.access,
            ``List.Pairwise, ``List.Nodup, ``Ne, `CIL.Safety.Apart, `CIL.Safety.WordsDisjoint]
          for sf in findStructFieldsByHeads env structName sliceTargets do
            try
              let sp ← mkProjection proof sf
              let st := (← instantiateMVars (← inferType sp)).consumeMData
              work := work.push (sp, st, depth - 1)
            catch _ => pure ()
          for sf in findStructFieldsByEqLhsHead env structName `CIL.Safety.enterFrame do
            try
              let sp ← mkProjection proof sf
              let st := (← instantiateMVars (← inferType sp)).consumeMData
              acc := acc.push (sp, st)
            catch _ => pure ()
          if structName.getRoot != `CIL && propTypeMayHaveHead env dt sliceTargets then
            if let some (.defnInfo _) := env.find? structName then
              if let some unfolded ← unfoldDefinition? dt then
                let unfolded := unfolded.headBeta.consumeMData
                work := work.push (mkApp2 (mkConst ``id [Level.zero]) unfolded proof, unfolded,
                  depth - 1)
    return acc
  let mut allHyps : Array (Expr × Expr) := #[]
  for step in [:context.numIndices] do
    let some decl := context.decls[context.numIndices - 1 - step]! | continue
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    allHyps ← collectHyps decl.toExpr decl.type allHyps
  let mut formedExpr? : Option Expr := directFormed?
  let mut readEntries : Array (Expr × Expr × Nat) := #[]
  let mut validCallFallbacks : Array (Expr × Expr × Nat) := #[]
  let mut earlierReads : Array (Expr × Expr × Expr × Nat) := #[]
  let mut earlierValidReads : Array (Expr × Expr × Expr × Nat) := #[]
  let mut belowEdges : Array (Expr × Expr × Expr × Expr) := #[]
  let mut enterEdges : Array (Expr × Expr × Expr) := #[]
  let mut writeEdges : Array (Expr × Expr × Expr × Expr × Expr) := #[]
  let mut confinedEdges : Array (Expr × Expr × Expr × Expr) := #[]
  let mut callEdges : Array (Expr × Expr × Expr) := #[]
  let mut eqEdges : Array (Expr × Expr × Expr) := #[]
  let mut nextLeEdges : Array (Expr × Expr × Expr) := #[]
  let mut formedAt : Array (Expr × Expr) := #[]
  let mut allocNeHyps : Array (Expr × Expr × Expr) := #[]
  let mut apartHyps : Array (Expr × Expr × Expr × Expr × Expr) := #[]
  let mut orDisjointHyps : Array (Expr × Expr) := #[]
  let mut writableHomes : Array (Expr × Expr × Expr) := #[]
  let mut validCallsAll : Array (Expr × Expr × Expr × Expr) := #[]
  let mut ltHyps : Array (Expr × Expr × Expr) := #[]
  let mut leHyps : Array (Expr × Expr × Expr) := #[]
  let normAlloc (e : Expr) : MetaM Expr := do
    let e := e.consumeMData
    if let some #[r] := argumentsOf? e ``Reference.allocation 1 then
      if let some #[a, _] := argumentsOf? (← whnfR r) ``Reference.mk 2 then
        return a.consumeMData
    return e
  for (proof, type) in allHyps do
    if type.isAppOfArity ``Memory.WellFormed 1 then
      formedAt := formedAt.push (type.appArg!, proof)
      if formedExpr?.isNone && (← withNewMCtxDepth <| isDefEq type.appArg! memory) then
        formedExpr? := some proof
    if let some #[callMem, inputs, outputs] := argumentsOf? type `CIL.Safety.ValidCall 3 then
      let wf := mkApp4 (mkConst `CIL.Safety.ValidCall.wellFormed) callMem inputs outputs proof
      formedAt := formedAt.push (callMem, wf)
      validCallsAll := validCallsAll.push (proof, callMem, inputs, outputs)
      let atCurrent ← exprMemEq callMem memory
      if atCurrent && formedExpr?.isNone then formedExpr? := some wf
      if env.contains `CIL.Safety.ValidCall.input_snapshot then
        for (pos, view) in ← (try listEntries inputs catch _ => pure #[]) do
          let some (viewW, viewed, widthExpr) ← normalizeArgumentView? view | continue
          if let some fullWidth ← getNatValue? (← whnf widthExpr) then
            if subWidth ≤ fullWidth then
              if (← cilMatchOutputReference viewed reference).isNone then continue
              let savedMem ← saveState
              try
                let some memProof ← mkViewMemProof inputs viewW pos | savedMem.restore; continue
                let rawSnap := mkAppN (mkConst `CIL.Safety.ValidCall.input_snapshot)
                  #[callMem, inputs, outputs, proof, viewW, memProof]
                let rawSnapTy ← instantiateMVars (← inferType rawSnap)
                let snapProof ← match rawSnapTy.eq? with
                  | some (eqTy, _, rhs) =>
                    let cleanLhs := mkApp4 (mkConst ``CIL.Safety.read)
                      callMem viewed (mkNatLit fullWidth) (mkNatLit 1)
                    let cleanTy := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) eqTy cleanLhs rhs
                    pure (mkApp2 (mkConst ``id [Level.zero]) cleanTy rawSnap)
                  | none => pure rawSnap
                if atCurrent then
                  validCallFallbacks := validCallFallbacks.push (snapProof, viewed, fullWidth)
                else
                  earlierValidReads :=
                    earlierValidReads.push (snapProof, callMem, viewed, fullWidth)
              catch _ => savedMem.restore
    if let some #[srcMem, entryMem] := argumentsOf? type `CIL.Safety.EntryMemory 2 then
      if env.contains `CIL.Safety.EntryMemory.wellFormed then
        let wf ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[proof]
        formedAt := formedAt.push (entryMem, wf)
        if formedExpr?.isNone && (← exprMemEq entryMem memory) then
          formedExpr? := some wf
      if env.contains `CIL.Safety.EntryMemory.kept then
        let kept ← mkAppM `CIL.Safety.EntryMemory.kept #[proof]
        belowEdges := belowEdges.push
          (mkApp (mkConst ``Memory.nextIdentity) srcMem, srcMem, entryMem, kept)
      if env.contains `CIL.Safety.EntryMemory.grown then
        nextLeEdges := nextLeEdges.push
          (srcMem, entryMem, ← mkAppM `CIL.Safety.EntryMemory.grown #[proof])
    if let some #[w, srcMem, dstMem] := argumentsOf? type `CIL.Safety.MemoryBelow 3 then
      belowEdges := belowEdges.push (w, srcMem, dstMem, proof)
    if let some #[_, callerMem, frameMem, _, slots, _] :=
        argumentsOf? type `CIL.Safety.LoopFrame 6 then
      if env.contains `CIL.Safety.LoopFrame.wellFormed then
        let wf ← mkAppM `CIL.Safety.LoopFrame.wellFormed #[proof]
        formedAt := formedAt.push (frameMem, wf)
        if formedExpr?.isNone && (← exprMemEq frameMem memory) then
          formedExpr? := some wf
      if env.contains `CIL.Safety.LoopFrame.homes then
        writableHomes := writableHomes.push
          (← mkAppM `CIL.Safety.LoopFrame.homes #[proof],
            mkApp (mkConst ``Memory.nextIdentity) callerMem, slots)
    if let some #[_, lower, _, slots] := argumentsOf? type `CIL.Safety.WritableHomes 4 then
      writableHomes := writableHomes.push (proof, lower, slots)
    else if let some #[_, lower, _, slots] :=
        argumentsOf? type `CIL.Safety.CompleteWritableHomes 4 then
      if env.contains `CIL.Safety.CompleteWritableHomes.writable then
        writableHomes := writableHomes.push
          (← mkAppM `CIL.Safety.CompleteWritableHomes.writable #[proof], lower, slots)
    if let some #[fp, srcMem, dstMem] := argumentsOf? type `CIL.Safety.Confined 3 then
      confinedEdges := confinedEdges.push (srcMem, dstMem, fp, proof)
      if env.contains `CIL.Safety.Confined.grows then
        nextLeEdges := nextLeEdges.push
          (srcMem, dstMem, ← mkAppM `CIL.Safety.Confined.grows #[proof])
      if (← whnf fp).isAppOf ``List.nil && env.contains `CIL.Safety.Confined.nil_memoryBelow then
        try
          let nb ← mkAppM `CIL.Safety.Confined.nil_memoryBelow #[proof]
          belowEdges := belowEdges.push
            (mkApp (mkConst ``Memory.nextIdentity) srcMem, srcMem, dstMem, nb)
        catch _ => pure ()
    if let some #[_, _, _, _, _, _, srcMem, dstMem, _] :=
        argumentsOf? type `CIL.Safety.CallResult 9 then
      callEdges := callEdges.push (srcMem, dstMem, proof)
    if let some #[_, l, r] := argumentsOf? type ``Ne 3 then
      allocNeHyps := allocNeHyps.push (← normAlloc l, ← normAlloc r, proof)
    else if let some #[inner] := argumentsOf? type ``Not 1 then
      if let some (_, l, r) := inner.consumeMData.eq? then
        allocNeHyps := allocNeHyps.push (← normAlloc l, ← normAlloc r, proof)
    else if let some #[ar1, aw1, aEntry] := argumentsOf? type `CIL.Safety.Apart 3 then
      if let some #[_, _, ar2, aw2] := argumentsOf? (← whnfR aEntry) ``Prod.mk 4 then
        apartHyps := apartHyps.push (ar1, aw1, ar2, aw2, proof)
    else if let some #[ar1, ar2] := argumentsOf? type `CIL.Safety.WordsDisjoint 2 then
      apartHyps := apartHyps.push (ar1, mkNatLit 8, ar2, mkNatLit 8, proof)
    else if type.isAppOfArity ``Or 2 then
      orDisjointHyps := orDisjointHyps.push (type, proof)
    else if let some #[_, _, lhs, rhs] := argumentsOf? type ``LT.lt 4 then
      ltHyps := ltHyps.push (← normAlloc lhs, rhs, proof)
    else if let some #[_, _, lhs, rhs] := argumentsOf? type ``LE.le 4 then
      leHyps := leHyps.push (lhs, ← normAlloc rhs, proof)
      if let (some #[m1], some #[m2]) :=
          (argumentsOf? lhs ``Memory.nextIdentity 1, argumentsOf? rhs ``Memory.nextIdentity 1) then
        nextLeEdges := nextLeEdges.push (m1, m2, proof)
    if let some #[_, _, fAfter] := argumentsOf? type `CIL.Safety.FrameInvariants 3 then
      if env.contains `CIL.Safety.FrameInvariants.formed then
        let wf ← mkAppM `CIL.Safety.FrameInvariants.formed #[proof]
        formedAt := formedAt.push (fAfter, wf)
        if formedExpr?.isNone && (← exprMemEq fAfter memory) then
          formedExpr? := some wf
    if let some #[_, updMem, _, _] := argumentsOf? type `CIL.Safety.ConstructStorage 4 then
      if env.contains `CIL.Safety.ConstructStorage.formed then
        let wf ← mkAppM `CIL.Safety.ConstructStorage.formed #[proof]
        formedAt := formedAt.push (updMem, wf)
        if formedExpr?.isNone && (← exprMemEq updMem memory) then
          formedExpr? := some wf
    if let .const structName levels := type.getAppFn then
      if let some info := getStructureInfo? env structName then
        if info.fieldNames.contains `entryMemory then
          try
            let proj ← mkProjection proof `entryMemory
            let projType := (← instantiateMVars (← inferType proj)).consumeMData
            if let some #[srcMem, entryMem] := argumentsOf? projType `CIL.Safety.EntryMemory 2 then
              if env.contains `CIL.Safety.EntryMemory.wellFormed then
                let wf ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[proj]
                formedAt := formedAt.push (entryMem, wf)
                if formedExpr?.isNone && (← exprMemEq entryMem memory) then
                  formedExpr? := some wf
              if env.contains `CIL.Safety.EntryMemory.kept then
                let kept ← mkAppM `CIL.Safety.EntryMemory.kept #[proj]
                belowEdges := belowEdges.push
                  (mkApp (mkConst ``Memory.nextIdentity) srcMem, srcMem, entryMem, kept)
              if env.contains `CIL.Safety.EntryMemory.grown then
                nextLeEdges := nextLeEdges.push
                  (srcMem, entryMem, ← mkAppM `CIL.Safety.EntryMemory.grown #[proj])
          catch _ => pure ()
        let wfName := structName ++ `wellFormed
        if env.contains wfName then
          try
            let wfExpr := mkAppN (mkConst wfName levels) (type.getAppArgs.push proof)
            let wfType := (← instantiateMVars (← inferType wfExpr)).consumeMData
            if wfType.isAppOfArity ``Memory.WellFormed 1 then
              formedAt := formedAt.push (wfType.appArg!, wfExpr)
              if formedExpr?.isNone && (← exprMemEq wfType.appArg! memory) then
                formedExpr? := some wfExpr
          catch _ => pure ()
        let whName := structName ++ `writableHomes
        if env.contains whName then
          try
            let app := mkAppN (mkConst whName levels) (type.getAppArgs.push proof)
            let appType := (← instantiateMVars (← inferType app)).consumeMData
            if let some #[_, lower, _, slots] :=
                argumentsOf? appType `CIL.Safety.WritableHomes 4 then
              writableHomes := writableHomes.push (app, lower, slots)
          catch _ => pure ()
    if let some (eqTy, lhs, rhs) := type.eq? then
      if eqTy.consumeMData.isConstOf ``CIL.Safety.Memory then
        eqEdges := eqEdges.push (lhs, rhs, proof)
        try
          eqEdges := eqEdges.push (rhs, lhs, ← mkEqSymm proof)
        catch _ => pure ()
      else if let some #[rMem, baseRef, widthExpr, _] := argumentsOf? lhs ``CIL.Safety.read 4 then
        if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
          if let some fullWidth ← getNatValue? (← whnf widthExpr) then
            if subWidth ≤ fullWidth then
              if (← cilMatchOutputReference baseRef reference).isSome then
                if ← exprMemEq rMem memory then
                  readEntries := readEntries.push (proof, baseRef, fullWidth)
                else
                  earlierReads := earlierReads.push (proof, rMem, baseRef, fullWidth)
      else if let some #[wMem, wTargetRef, bytes, _] := argumentsOf? lhs ``CIL.Safety.write 4 then
        if let some #[_, _, dstMem] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
          writeEdges := writeEdges.push (wMem, dstMem, wTargetRef, bytes, proof)
          if env.contains ``CIL.Safety.write_nextIdentity then
            try
              let eqN ← mkAppM ``CIL.Safety.write_nextIdentity #[proof]
              nextLeEdges := nextLeEdges.push
                (wMem, dstMem, ← mkAppM ``Nat.le_of_eq #[← mkEqSymm eqN])
            catch _ => pure ()
      else if let some #[_, _, caller] := argumentsOf? lhs ``enterFrame 3 then
        if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
          if let some #[_, _, _, entered] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
            enterEdges := enterEdges.push (caller, entered, proof)
            if env.contains `CIL.Safety.enterFrame_preserves_caller_memory then
              try
                let kept ← mkAppOptM `CIL.Safety.enterFrame_preserves_caller_memory
                  #[none, none, none, none, none, some proof]
                belowEdges := belowEdges.push
                  (mkApp (mkConst ``Memory.nextIdentity) caller, caller, entered, kept)
              catch _ => pure ()
  if readEntries.isEmpty && validCallFallbacks.isEmpty &&
      earlierReads.isEmpty && earlierValidReads.isEmpty then
    return facts
  -- Propagate `WellFormed` forward along `write`, `CallResult`, and `Memory` equality edges in
  -- O(V + E) using an FVarId-indexed map (reversing `writeEdges`/`callEdges` since `allHyps`
  -- scanned `lctx` backwards).
  writeEdges := writeEdges.reverse
  callEdges := callEdges.reverse
  let mut formedMap : Std.HashMap FVarId Expr := {}
  let mut formedExtra : Array (Expr × Expr) := #[]
  for (fm, fp) in formedAt do
    match fm.consumeMData with
    | .fvar fid => unless formedMap.contains fid do formedMap := formedMap.insert fid fp
    | _ => formedExtra := formedExtra.push (fm, fp)
  let lookupFormed (fMap : Std.HashMap FVarId Expr) (fExt : Array (Expr × Expr))
      (m : Expr) : MetaM (Option Expr) := do
    match m.consumeMData with
    | .fvar fid => if let some fp := fMap[fid]? then return some fp
    | _ => pure ()
    for (fm, fp) in fExt do
      if ← exprMemEq fm m then return some fp
    return none
  let mut wfQueue := formedAt
  let mut wfIdx := 0
  while wfIdx < wfQueue.size do
    let (curM, curWf) := wfQueue[wfIdx]!
    wfIdx := wfIdx + 1
    if env.contains `CIL.Safety.enterFrame_preserves_wellFormed then
      for (src, dst, eProof) in enterEdges do
        if (← exprMemEq src curM) && (← lookupFormed formedMap formedExtra dst).isNone then
          try
            let wf ← mkAppOptM `CIL.Safety.enterFrame_preserves_wellFormed
              #[none, none, none, none, none, some curWf, some eProof]
            match dst.consumeMData with
            | .fvar fid => formedMap := formedMap.insert fid wf
            | _ => formedExtra := formedExtra.push (dst, wf)
            if formedExpr?.isNone && (← exprMemEq dst memory) then formedExpr? := some wf
            wfQueue := wfQueue.push (dst, wf)
          catch _ => pure ()
    if env.contains `CIL.Safety.write_preserves_wellFormed then
      for (src, dst, _, _, wProof) in writeEdges do
        if (← exprMemEq src curM) && (← lookupFormed formedMap formedExtra dst).isNone then
          try
            let wf ← mkAppOptM `CIL.Safety.write_preserves_wellFormed
              #[none, none, none, none, none, some curWf, some wProof]
            match dst.consumeMData with
            | .fvar fid => formedMap := formedMap.insert fid wf
            | _ => formedExtra := formedExtra.push (dst, wf)
            if formedExpr?.isNone && (← exprMemEq dst memory) then formedExpr? := some wf
            wfQueue := wfQueue.push (dst, wf)
          catch _ => pure ()
    if env.contains `CIL.Safety.CallResult.wellFormed then
      for (src, dst, cProof) in callEdges do
        if (← exprMemEq src curM) && (← lookupFormed formedMap formedExtra dst).isNone then
          try
            let wf ← mkAppM `CIL.Safety.CallResult.wellFormed #[cProof, curWf]
            match dst.consumeMData with
            | .fvar fid => formedMap := formedMap.insert fid wf
            | _ => formedExtra := formedExtra.push (dst, wf)
            if formedExpr?.isNone && (← exprMemEq dst memory) then formedExpr? := some wf
            wfQueue := wfQueue.push (dst, wf)
          catch _ => pure ()
    for (src, dst, eqP) in eqEdges do
      if (← exprMemEq src curM) && (← lookupFormed formedMap formedExtra dst).isNone then
        try
          let wf ← mkEqMP (← mkCongrArg (mkConst ``Memory.WellFormed) eqP) curWf
          match dst.consumeMData with
          | .fvar fid => formedMap := formedMap.insert fid wf
          | _ => formedExtra := formedExtra.push (dst, wf)
          if formedExpr?.isNone && (← exprMemEq dst memory) then formedExpr? := some wf
          wfQueue := wfQueue.push (dst, wf)
        catch _ => pure ()
  let findFormedAt (m : Expr) : MetaM (Option Expr) := lookupFormed formedMap formedExtra m
  -- Helpers to prove allocation bounds and interval disjointness for read transport.
  let chainNextLe := chainNextIdentityLe nextLeEdges
  let rec proveBoundLt (alloc watermark : Expr) (curRead? : Option (Expr × Expr)) :
      TacticM (Option Expr) := do
    let aN ← normAlloc alloc
    let mut bounds : Array (Expr × Expr) := #[]
    for (la, lw, lp) in ltHyps do
      if ← withNewMCtxDepth (isDefEq la aN) then bounds := bounds.push (lw, lp)
    if let some (curMem, curReadProof) := curRead? then
      if let some fCur ← findFormedAt curMem then
        try
          let acc ← mkAppM ``CIL.Safety.read_access #[curReadProof]
          let b ← mkAppM ``Memory.WellFormed.access_bound #[fCur, acc]
          bounds := bounds.push (mkApp (mkConst ``Memory.nextIdentity) curMem, b)
        catch _ => pure ()
    for (vProof, vMem, vIn, vOut) in validCallsAll do
      let vNext := mkApp (mkConst ``Memory.nextIdentity) vMem
      if env.contains `CIL.Safety.ValidCall.input_bound then
        for (pos, view) in ← (try listEntries vIn catch _ => pure #[]) do
          let some (viewW, vRef, _) ← normalizeArgumentView? view | continue
          let vAlloc ← normAlloc (mkApp (mkConst ``Reference.allocation) vRef)
          if ← withNewMCtxDepth (isDefEq vAlloc aN) then
            if let some memProof ← mkViewMemProof vIn viewW pos then
              try
                let rawP := mkAppN (mkConst `CIL.Safety.ValidCall.input_bound)
                  #[vMem, vIn, vOut, vProof, viewW, memProof]
                let cleanTy ← mkAppM ``LT.lt #[mkApp (mkConst ``Reference.allocation) vRef, vNext]
                bounds := bounds.push (vNext, mkExpectedPropHint rawP cleanTy)
              catch _ => pure ()
      if env.contains `CIL.Safety.ValidCall.output_bound then
        for (pos, view) in ← (try listEntries vOut catch _ => pure #[]) do
          let some (viewW, vRef, _) ← normalizeArgumentView? view | continue
          let vAlloc ← normAlloc (mkApp (mkConst ``Reference.allocation) vRef)
          if ← withNewMCtxDepth (isDefEq vAlloc aN) then
            if let some memProof ← mkViewMemProof vOut viewW pos then
              try
                let rawP := mkAppN (mkConst `CIL.Safety.ValidCall.output_bound)
                  #[vMem, vIn, vOut, vProof, viewW, memProof]
                let cleanTy ← mkAppM ``LT.lt #[mkApp (mkConst ``Reference.allocation) vRef, vNext]
                bounds := bounds.push (vNext, mkExpectedPropHint rawP cleanTy)
              catch _ => pure ()
    for (w, lp) in bounds do
      if ← withNewMCtxDepth (isDefEq w watermark) then return some lp
    if let some #[wMem] := argumentsOf? watermark ``Memory.nextIdentity 1 then
      for (w, lp) in bounds do
        if let some #[srcMem] := argumentsOf? w ``Memory.nextIdentity 1 then
          if let some leP ← chainNextLe srcMem wMem then
            return some (← mkAppM ``Nat.lt_of_lt_of_le #[lp, leP])
    return none
  let rec proveAllocNeLocal (a1 a2 : Expr) : TacticM (Option Expr) := do
    let a1 ← normAlloc a1
    let a2 ← normAlloc a2
    for (l, r, p) in allocNeHyps do
      if (← withNewMCtxDepth (isDefEq l a1)) && (← withNewMCtxDepth (isDefEq r a2)) then
        return some p
      if (← withNewMCtxDepth (isDefEq l a2)) && (← withNewMCtxDepth (isDefEq r a1)) then
        return some (← mkAppM ``Ne.symm #[p])
    let mut lowerBounds : Array (Expr × Expr × Expr) := leHyps
    for (whProof, lower, slots) in writableHomes do
      let entries ← try listEntries slots catch _ => pure #[]
      let mut idx1? : Option (Nat × Expr × Expr) := none
      let mut idx2? : Option (Nat × Expr × Expr) := none
      for (slotIdx, slot) in entries do
        let some #[kindExpr, homeRef] := argumentsOf? (← whnf slot) ``LocalSlot.bytes 2 | continue
        let hAlloc ← normAlloc (mkApp (mkConst ``Reference.allocation) homeRef)
        if idx1?.isNone && (← withNewMCtxDepth (isDefEq hAlloc a1)) then
          idx1? := some (slotIdx, kindExpr, homeRef)
        if idx2?.isNone && (← withNewMCtxDepth (isDefEq hAlloc a2)) then
          idx2? := some (slotIdx, kindExpr, homeRef)
      if env.contains `CIL.Safety.WritableHomes.distinct then
        if let (some (i, k1, r1), some (j, k2, r2)) := (idx1?, idx2?) then
          if i ≠ j then
            let savedD ← saveState
            try
              let whT ← Term.exprToSyntax whProof
              let k1T ← Term.exprToSyntax k1
              let k2T ← Term.exprToSyntax k2
              let r1T ← Term.exprToSyntax r1
              let r2T ← Term.exprToSyntax r2
              let iT := Syntax.mkNumLit (toString i)
              let jT := Syntax.mkNumLit (toString j)
              let prf ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
                (← `($(mkCIdent `CIL.Safety.WritableHomes.distinct) $whT $iT $jT $k1T $k2T
                  $r1T $r2T (by decide) rfl rfl)) none
              let prf ← instantiateMVars prf
              unless prf.hasMVar do return some prf
            catch _ => savedD.restore
      if env.contains `CIL.Safety.WritableHomes.home_bound then
        for (slotIdx, kindExpr, homeRef) in (#[idx1?, idx2?].filterMap id) do
          let savedB ← saveState
          try
            let whT ← Term.exprToSyntax whProof
            let kT ← Term.exprToSyntax kindExpr
            let rT ← Term.exprToSyntax homeRef
            let idxT := Syntax.mkNumLit (toString slotIdx)
            let p ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
              (← `($(mkCIdent `CIL.Safety.WritableHomes.home_bound) $whT $idxT $kT $rT rfl)) none
            let p ← instantiateMVars p
            unless p.hasMVar do
              lowerBounds := lowerBounds.push
                (lower, ← normAlloc (mkApp (mkConst ``Reference.allocation) homeRef), p)
          catch _ => savedB.restore
    for (w, bAlloc, leP) in lowerBounds do
      if ← withNewMCtxDepth (isDefEq bAlloc a2) then
        if let some ltP ← proveBoundLt a1 w none then
          return some (← mkAppM ``Nat.ne_of_lt #[← mkAppM ``Nat.lt_of_lt_of_le #[ltP, leP]])
      if ← withNewMCtxDepth (isDefEq bAlloc a1) then
        if let some ltP ← proveBoundLt a2 w none then
          return some (← mkAppM ``Nat.ne_of_gt #[← mkAppM ``Nat.lt_of_lt_of_le #[ltP, leP]])
    return none
  let rec proveDisjoint (r1 w1 r2 w2 : Expr) (targetTy : Expr) : TacticM (Option Expr) := do
    let a1 := mkApp (mkConst ``Reference.allocation) r1
    let a2 := mkApp (mkConst ``Reference.allocation) r2
    if let some neP ← proveAllocNeLocal a1 a2 then
      let savedA ← saveState
      try
        let neT ← Term.exprToSyntax neP
        let prf ← Term.withoutErrToSorry <| Term.withSynthesize <|
          Term.elabTerm (← `(Or.inl $neT)) (some targetTy)
        let prf ← instantiateMVars prf
        unless prf.hasMVar do return some prf
      catch _ => savedA.restore
    for (hr1, hw1, hr2, hw2, hp) in apartHyps do
      if (← withNewMCtxDepth (isDefEq hr1 r1)) && (← withNewMCtxDepth (isDefEq hw1 w1)) &&
          (← withNewMCtxDepth (isDefEq hr2 r2)) && (← withNewMCtxDepth (isDefEq hw2 w2)) then
        let savedH ← saveState
        if ← isDefEq (← inferType hp) targetTy then return some hp
        savedH.restore
      if (← withNewMCtxDepth (isDefEq hr1 r2)) && (← withNewMCtxDepth (isDefEq hw1 w2)) &&
          (← withNewMCtxDepth (isDefEq hr2 r1)) && (← withNewMCtxDepth (isDefEq hw2 w1)) then
        if env.contains `CIL.Safety.Apart.symm then
          let savedH ← saveState
          try
            let symP ← mkAppM `CIL.Safety.Apart.symm #[hp]
            if ← isDefEq (← inferType symP) targetTy then return some symP
          catch _ => pure ()
          savedH.restore
    for (orTy, orP) in orDisjointHyps do
      let savedOr ← saveState
      if ← isDefEq orTy targetTy then return some orP
      savedOr.restore
    -- Only try same-allocation offset `omega` when both references share the same allocation.
    if ← withNewMCtxDepth (isDefEq (← normAlloc a1) (← normAlloc a2)) then
      let savedO ← saveState
      try
        let prf ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
          (← `(by
            dsimp only [CIL.Safety.numberBytes_length, List.length_replicate]
            first
            | exact Or.inr (Or.inl (by omega))
            | exact Or.inr (Or.inr (by omega)))) (some targetTy)
        let prf ← instantiateMVars prf
        unless prf.hasMVar do return some prf
      catch _ => savedO.restore
    return none
  -- Transport reads from earlier memories along mixed `Memory` equalities, `MemoryBelow`,
  -- disjoint `write`, and `Confined` edges.
  let rec transportReads (source : Array (Expr × Expr × Expr × Nat)) :
      TacticM (Array (Expr × Expr × Nat)) := do
    let mut out : Array (Expr × Expr × Nat) := #[]
    for (rProof, rMem, baseRef, fullWidth) in source do
      -- Only transport reads whose base reference can actually match the target reference.
      let some deltaExpr ← cilMatchOutputReference baseRef reference | continue
      let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
      unless deltaNat + subWidth ≤ fullWidth do continue
      let widthExpr := mkNatLit fullWidth
      let baseAlloc := mkApp (mkConst ``Reference.allocation) baseRef
      let frontierRef ← IO.mkRef #[(rMem, rProof)]
      let visitedRef ← IO.mkRef #[rMem]
      let mut found? : Option Expr := none
      let mut head := 0
      while head < (← frontierRef.get).size && found?.isNone do
        let (cur, curProof) := (← frontierRef.get)[head]!
        head := head + 1
        let pushNext (dst nextProof : Expr) : MetaM Bool := do
          if ← exprMemEq dst memory then return true
          let visited ← visitedRef.get
          if !(← visited.anyM fun v => exprMemEq v dst) then
            visitedRef.set (visited.push dst)
            frontierRef.modify (·.push (dst, nextProof))
          return false
        for (src, dst, eqP) in eqEdges do
          unless ← exprMemEq src cur do continue
          let savedE ← saveState
          try
            let curTy ← instantiateMVars (← inferType curProof)
            let some (_, curLhs, curRhs) := curTy.consumeMData.eq? | savedE.restore; continue
            let some #[_, rRef, rW, rAl] := argumentsOf? curLhs.consumeMData ``CIL.Safety.read 4
              | savedE.restore; continue
            let pred := Expr.lam `m (mkConst ``CIL.Safety.Memory)
              (mkApp3 (mkConst ``Eq [Level.succ .zero])
                (mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``CIL.Safety.Fault)
                  (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))))
                (mkApp4 (mkConst ``CIL.Safety.read) (.bvar 0) rRef rW rAl)
                curRhs) .default
            let next ← mkEqMP (← mkCongrArg pred eqP) curProof
            if ← pushNext dst next then found? := some next; break
          catch _ => savedE.restore
        if found?.isSome then break
        if env.contains `CIL.Safety.MemoryBelow.read then
          for (w, src, dst, belowProof) in belowEdges do
            unless ← exprMemEq src cur do continue
            let some bound ← proveBoundLt baseAlloc w (some (cur, curProof)) | continue
            let savedT ← saveState
            try
              let eqRead ← mkAppOptM `CIL.Safety.MemoryBelow.read
                #[none, none, none, some belowProof, some baseRef, some bound,
                  some widthExpr, some (mkNatLit 1)]
              let next ← mkEqTrans eqRead curProof
              if ← pushNext dst next then found? := some next; break
            catch _ => savedT.restore
        if found?.isSome then break
        for (src, dst, targetRef, bytes, wProof) in writeEdges do
          unless ← withNewMCtxDepth (isDefEq src cur) do continue
          let savedW ← saveState
          try
            let targetWidth := mkApp2 (mkConst ``List.length [Level.zero])
              (mkApp (mkConst ``BitVec) (mkNatLit 8)) bytes
            let disjTy ← do
              let rT ← Term.exprToSyntax baseRef
              let wT ← Term.exprToSyntax widthExpr
              let trT ← Term.exprToSyntax targetRef
              let twT ← Term.exprToSyntax targetWidth
              Term.elabTerm
                (← `(($rT).allocation ≠ ($trT).allocation ∨
                  ($rT).offset + $wT ≤ ($trT).offset ∨ ($trT).offset + $twT ≤ ($rT).offset)) none
            let some disjProof ← proveDisjoint baseRef widthExpr targetRef targetWidth disjTy
              | savedW.restore; continue
            let next ← mkAppM ``CIL.Safety.write_preserves_disjoint_read
              #[wProof, curProof, disjProof]
            if ← pushNext dst next then found? := some next; break
          catch _ => savedW.restore
        if found?.isSome then break
        if env.contains `CIL.Safety.Confined.read_apart && env.contains `CIL.Safety.Apart then
          let entryTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
            (mkConst ``Reference) (mkConst ``Nat)
          let apartPred := Expr.lam `entry entryTy
            (mkApp3 (mkConst `CIL.Safety.Apart) baseRef widthExpr (mkBVar 0)) .default
          for (src, dst, fp, cProof) in confinedEdges do
            unless ← withNewMCtxDepth (isDefEq src cur) do continue
            let some fCur ← findFormedAt cur | continue
            let fpReduced ← do
              let fp1 ← unfoldContractProjections fp
              let fpC := fp1.consumeMData
              if fpC.isAppOf ``List.cons || fpC.isAppOf ``List.nil then pure fpC
              else pure (← whnf fpC)
            let (fpItems, fpTail?) ← peelListPrefix fpReduced
            unless fpTail?.isNone do continue
            let mut witnesses : Array Expr := #[]
            let mut allOk := true
            for entry in fpItems do
              let some #[_, _, er, ew] := argumentsOf? (← whnfR entry) ``Prod.mk 4
                | allOk := false; break
              let apartTy ← mkAppM `CIL.Safety.Apart
                #[baseRef, widthExpr, ← mkAppM ``Prod.mk #[er, ew]]
              let some wp ← proveDisjoint baseRef widthExpr er ew apartTy
                | allOk := false; break
              witnesses := witnesses.push wp
            unless allOk do continue
            let savedC ← saveState
            try
              let apartAll ← mkForallListMem entryTy apartPred fpItems witnesses
              let cProofTyped := if fpReduced == fp then cProof
                else mkApp2 (mkConst ``id [Level.zero])
                  (mkApp3 (mkConst `CIL.Safety.Confined) fpReduced src dst) cProof
              let next ← mkAppM `CIL.Safety.Confined.read_apart
                #[cProofTyped, fCur, curProof, apartAll]
              if ← pushNext dst next then found? := some next; break
              savedC.restore
            catch _ => savedC.restore
      if let some transported := found? then
        out := out.push (transported, baseRef, fullWidth)
    return out
  -- Prefer direct/transported reads, then earliest caller `ValidCall` transported across
  -- `MemoryBelow` (keeping `.bytes caller` instead of post-entry `localValid`), then direct
  -- `ValidCall` at `memory`.
  for (readProofExpr, baseRef, fullWidth) in readEntries do
    if let some res ← emitLoadFromRead formedExpr? readProofExpr baseRef fullWidth then
      return res
  for (readProofExpr, baseRef, fullWidth) in ← transportReads earlierReads do
    if let some res ← emitLoadFromRead formedExpr? readProofExpr baseRef fullWidth then
      return res
  for (readProofExpr, baseRef, fullWidth) in ← transportReads earlierValidReads.reverse do
    if let some res ← emitLoadFromRead formedExpr? readProofExpr baseRef fullWidth then
      return res
  for (readProofExpr, baseRef, fullWidth) in validCallFallbacks do
    if let some res ← emitLoadFromRead formedExpr? readProofExpr baseRef fullWidth then
      return res
  return facts

open Lean Elab Tactic Meta in
/-- Materialize a checked eight-byte output write and `modelStep` bridge for `Math.BigMul` calls
    (`out ulong` / `out long`) targeting a `ValidCall` output, direct `access`, or `WritableHomes`
    local home. -/
private def cilPrepareCallWrite (program methodIdx instruction opcode memory : Expr)
    (stack : Array (Nat × Expr)) (facts : Array Term) : TacticM (Array Term) := do
  let calleeNameCode? : Option Nat ← match argument? opcode 0 with
    | none => pure none
    | some calleeRef => do
      let nameCode ← whnf (mkApp (mkConst ``CIL.MetadataName.code)
        (mkApp (mkConst ``CIL.Extraction.MethodRef.name) calleeRef))
      getNatValue? nameCode
  unless calleeNameCode? == some (name!"BigMul").code do return facts
  let some bodyExpr ← cilLookupBody program methodIdx instruction | return facts
  let some calleeRef := argument? opcode 0 | return facts
  let some modelFact ← stepModelFact? bodyExpr calleeRef ``CIL.CallOpcode.call facts
    | return facts
  let some (_, _, modelRhs) := (← instantiateMVars (← inferType modelFact)).eq? | return facts
  let some #[_, modelVal] := argumentsOf? (← whnf modelRhs) ``Option.some 2 | return facts
  let some #[memOp] := argumentsOf? (← whnf modelVal) ``CIL.RuntimeModel.memory 1 | return facts
  let some #[signedExpr] := argumentsOf? (← whnf memOp) ``CIL.MemoryOp.bigMul64 1 | return facts
  let isSigned := (← whnf signedExpr).isConstOf ``Bool.true
  let some (_, destVal) := stack[0]? | return facts
  let some (_, rightVal) := stack[1]? | return facts
  let some (_, leftVal) := stack[2]? | return facts
  let some reference ← extractStackRefAddr? destVal | return facts
  let some #[rightScalar] := argumentsOf? (← whnfR rightVal) ``Value.scalar 1 | return facts
  let some #[leftScalar] := argumentsOf? (← whnfR leftVal) ``Value.scalar 1 | return facts
  let some #[rightWord] := argumentsOf? (← whnfR rightScalar) ``CIL.Value.i64 1 | return facts
  let some #[leftWord] := argumentsOf? (← whnfR leftScalar) ``CIL.Value.i64 1 | return facts
  let lowWord ← mkAppM ``HMul.hMul #[leftWord, rightWord]
  let bridgeName := if isSigned then ``step_model_bigMul64_signed_of_write
    else ``step_model_bigMul64_of_write
  let env ← getEnv
  let introExpr (baseName : Name) (proofExpr : Expr) : TacticM Ident := do
    let freshName ← mkFreshUserName baseName
    let goal ← getMainGoal
    let (_, nextGoal) ← (← goal.assert freshName (← inferType proofExpr) proofExpr).intro1P
    replaceMainGoal [nextGoal]
    return mkIdent freshName
  -- Reuse an existing matching `write` in `lctx` before synthesizing a fresh one.
  let expectedBytes := mkApp2 (mkConst ``CIL.Safety.numberBytes)
    (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) lowWord) (mkNatLit 8)
  for decl in ← getLCtx do
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    let some (_, lhs, rhs) := dt.eq? | continue
    let some #[wMem, wRef, wBytes, wAlign] := argumentsOf? lhs ``CIL.Safety.write 4 | continue
    if (← whnfR rhs).isAppOfArity ``Except.ok 3 &&
        (← getNatValue? (← whnf wAlign)) == some 1 &&
        (← exprMemEq wMem memory) &&
        (← withNewMCtxDepth (isDefEq wRef reference)) &&
        (← withNewMCtxDepth (isDefEq wBytes expectedBytes)) then
      let saved ← saveState
      try
        let bridgeExpr ← mkAppM bridgeName #[decl.toExpr]
        let bridgeIdent ← introExpr `bigMulStep bridgeExpr
        return facts ++ #[mkIdent decl.userName, bridgeIdent]
      catch _ => saved.restore
  if env.contains `CIL.Safety.ValidCall.store_word then
    for (callProof, _, outputs) in ← collectValidCallsAt memory do
      for (pos, view) in ← listEntries outputs do
        let some (viewW, viewed, widthExpr) ← normalizeArgumentView? view | continue
        let some deltaExpr ← cilMatchOutputReference viewed reference | continue
        let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
        let some vwNat ← getNatValue? (← whnf widthExpr) | continue
        unless deltaNat + 8 ≤ vwNat do continue
        let saved ← saveState
        try
          let some memPrf ← mkViewMemProof outputs viewW pos | saved.restore; continue
          if deltaNat == 0 && env.contains `CIL.Safety.ValidCall.store_word_zero &&
              (viewed == reference ||
                (← withReducible (withNewMCtxDepth (isDefEq viewed reference)))) then
            let withinPrf ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit 8, mkNatLit vwNat])
            let storeExpr ← mkAppM `CIL.Safety.ValidCall.store_word_zero
              #[callProof, viewW, memPrf, withinPrf, lowWord]
            let storeIdent ← introExpr `bigMulStore storeExpr
            let bases := #["stored", "written", "readback", "storedCall"]
            let index := firstUnusedSuffix (← getLCtx) bases
            let #[after, written, readback, retained] :=
              bases.map (fun base => mkIdent (suffixedName index base))
              | throwError "cilPrepareCallWrite: expected names for {bases}"
            Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
              obtain ⟨$after, $written, $readback, $retained⟩ := $storeIdent:ident
              try dsimp only [CIL.Safety.ArgumentView.reference]
                at $written:ident $readback:ident)))
            discard <| assertLoopFact `cilOutputCall retained #[]
            let writtenExpr ← withMainContext <| Term.elabTerm written none
            let bridgeExpr ← withMainContext <| mkAppM bridgeName #[writtenExpr]
            let bridgeIdent ← introExpr `bigMulStep bridgeExpr
            return facts ++ #[written, bridgeIdent]
          else
            let withinPrf ← mkDecideProof
              (← mkAppM ``LE.le #[mkNatLit (deltaNat + 8), mkNatLit vwNat])
            let storeExpr ← mkAppM `CIL.Safety.ValidCall.store_word
              #[callProof, viewW, memPrf, mkNatLit deltaNat, withinPrf, lowWord]
            let storeIdent ← introExpr `bigMulStore storeExpr
            let bases := #["stored", "addressed", "written", "readback", "storedCall"]
            let index := firstUnusedSuffix (← getLCtx) bases
            let #[after, addressed, written, readback, retained] :=
              bases.map (fun base => mkIdent (suffixedName index base))
              | throwError "cilPrepareCallWrite: expected names for {bases}"
            Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
              obtain ⟨$after, $addressed, $written, $readback, $retained⟩ := $storeIdent:ident
              try dsimp only [CIL.Safety.ArgumentView.reference] at $addressed:ident
              try dsimp only [CIL.Safety.ArgumentView.reference]
                at $written:ident $readback:ident)))
            discard <| assertLoopFact `cilOutputCall retained #[]
            let writtenExpr ← withMainContext <| Term.elabTerm written none
            let bridgeExpr ← withMainContext <| mkAppM bridgeName #[writtenExpr]
            let bridgeIdent ← introExpr `bigMulStep bridgeExpr
            return facts ++ #[addressed, written, bridgeIdent]
        catch _ => saved.restore
  let rec findDirectAccess : MetaM (Option Expr) := do
    let lctx ← getLCtx
    let slotTy := mkConst ``CIL.Safety.LocalSlot
    let optSlotTy := mkApp (mkConst ``Option [Level.zero]) slotTy
    let rec tryWritableHomes (whProof whSlots : Expr) : MetaM (Option Expr) := do
      for (pos, slot) in ← (try listEntries whSlots catch _ => pure #[]) do
        if let some #[kExpr, hRef] :=
            argumentsOf? (← whnfR slot) ``CIL.Safety.LocalSlot.bytes 2 then
          if (← whnf kExpr).isConstOf ``CIL.LocalKind.word64 &&
              (← withNewMCtxDepth (isDefEq hRef reference)) then
            try
              let rhsOpt := mkApp2 (mkConst ``Option.some [Level.zero]) slotTy slot
              let lhsGet ← mkAppM ``GetElem?.getElem? #[whSlots, mkNatLit pos]
              let eqTy := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) optSlotTy lhsGet rhsOpt
              let slotEq := mkApp2 (mkConst ``id [Level.zero]) eqTy (← mkEqRefl rhsOpt)
              let acc ← mkAppOptM `CIL.Safety.WritableHomes.writable_at
                #[none, none, none, none, some whProof, some (mkNatLit pos),
                  some kExpr, some hRef, some slotEq]
              return some acc
            catch _ => pure ()
      return none
    for step in [:lctx.numIndices] do
      let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
      if decl.isImplementationDetail || isWalkTailAlias decl then continue
      let dt := (← instantiateMVars decl.type).consumeMData
      if let some (_, lhs, rhs) := dt.eq? then
        if let some #[aMem, aRef, aWidth, aAlign, aWr] :=
            argumentsOf? lhs ``CIL.Safety.access 5 then
          if (← whnfR rhs).isAppOfArity ``Except.ok 3 &&
              (← whnfR aWr).isConstOf ``Bool.true &&
              (← getNatValue? (← whnf aWidth)) == some 8 &&
              (← getNatValue? (← whnf aAlign)) == some 1 &&
              (← exprMemEq aMem memory) &&
              (← withNewMCtxDepth (isDefEq aRef reference)) then
            return some decl.toExpr
      if let some #[whMem, _, _, whSlots] := argumentsOf? dt `CIL.Safety.WritableHomes 4 then
        if ← exprMemEq whMem memory then
          if let some acc ← tryWritableHomes decl.toExpr whSlots then return some acc
      else if let some #[whMem, _, _, whSlots] :=
          argumentsOf? dt `CIL.Safety.CompleteWritableHomes 4 then
        if env.contains `CIL.Safety.CompleteWritableHomes.writable &&
            (← exprMemEq whMem memory) then
          try
            let wh ← mkAppM `CIL.Safety.CompleteWritableHomes.writable #[decl.toExpr]
            if let some acc ← tryWritableHomes wh whSlots then return some acc
          catch _ => pure ()
    return none
  if let some accProof ← findDirectAccess then
    let saved ← saveState
    try
      let storeExpr ← mkAppM ``CIL.Safety.store_word64 #[lowWord, accProof]
      let storeIdent ← introExpr `bigMulStore storeExpr
      let bases := #["stored", "written", "storedVal", "readback"]
      let index := firstUnusedSuffix (← getLCtx) bases
      let #[after, written, storedVal, readback] :=
        bases.map (fun base => mkIdent (suffixedName index base))
        | throwError "cilPrepareCallWrite: expected names for {bases}"
      Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
        obtain ⟨$after, $written, $storedVal, $readback⟩ := $storeIdent:ident))
      let writtenExpr ← withMainContext <| Term.elabTerm written none
      let bridgeExpr ← withMainContext <| mkAppM bridgeName #[writtenExpr]
      let bridgeIdent ← introExpr `bigMulStep bridgeExpr
      return facts ++ #[written, storedVal, bridgeIdent]
    catch _ => saved.restore
  return facts

open Lean Elab Tactic Meta in
/-- Materialize a checked `stobj` write for aggregate or vector values into a valid output view.
    Vector payloads (`v128`/`v256`/`v512`) are built directly as kernel `Expr`s via
    `ValidCall.store_numberBytes_zero` / `store_numberBytes` so large SIMD DAGs are never
    delaborated through syntax. -/
private def cilPrepareOutputStobj (memory reference scalar : Expr) (facts : Array Term) :
    TacticM (Array Term) := do
  let env ← getEnv
  unless env.contains `CIL.Safety.ValidCall.store_bytes_zero do return facts
  let scalarW ← whnfR scalar
  let vectorSpec? : Option (Expr × Nat × Name) := match scalarW.getAppFnArgs with
    | (``CIL.Value.v128, #[bits]) => some (bits, 16, ``step_store128_of_write)
    | (``CIL.Value.v256, #[bits]) => some (bits, 32, ``step_store256_of_write)
    | (``CIL.Value.v512, #[bits]) => some (bits, 64, ``step_store512_of_write)
    | _ => none
  if let some (bits, vecBytes, bridgeName) := vectorSpec? then
    if env.contains `CIL.Safety.ValidCall.store_numberBytes_zero &&
        env.contains `CIL.Safety.ValidCall.store_numberBytes then
      let numExpr := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit (8 * vecBytes)) bits
      let introExpr (baseName : Name) (proofExpr : Expr) : TacticM Ident := do
        let freshName ← mkFreshUserName baseName
        let goal ← getMainGoal
        let (_, nextGoal) ← (← goal.assert freshName (← inferType proofExpr) proofExpr).intro1P
        replaceMainGoal [nextGoal]
        return mkIdent freshName
      for (callProof, _, outputs) in ← collectValidCallsAt memory do
        for (position, view) in ← listEntries outputs do
          let some (viewW, viewed, widthExpr) ← normalizeArgumentView? view | continue
          let some deltaExpr ← cilMatchOutputReference viewed reference | continue
          let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
          let some vwNat ← getNatValue? (← whnf widthExpr) | continue
          unless deltaNat + vecBytes ≤ vwNat do continue
          let saved ← saveState
          try
            let some memPrf ← mkViewMemProof outputs viewW position | saved.restore; continue
            let nonEmptyPrf ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit vecBytes])
            if deltaNat == 0 then
              let withinPrf ← mkDecideProof
                (← mkAppM ``LE.le #[mkNatLit vecBytes, mkNatLit vwNat])
              let storeExpr ← mkAppM `CIL.Safety.ValidCall.store_numberBytes_zero
                #[callProof, viewW, memPrf, numExpr, mkNatLit vecBytes, nonEmptyPrf, withinPrf]
              let storeIdent ← introExpr `vecStobjStore storeExpr
              let bases := #["stored", "written", "readback", "storedCall"]
              let index := firstUnusedSuffix (← getLCtx) bases
              let #[after, written, readback, retained] :=
                bases.map (fun base => mkIdent (suffixedName index base))
                | throwError "cilPrepareOutputStobj: expected names for {bases}"
              Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
                obtain ⟨$after, $written, $readback, $retained⟩ := $storeIdent:ident
                try dsimp only [CIL.Safety.ArgumentView.reference]
                  at $written:ident $readback:ident)))
              discard <| assertLoopFact `cilOutputCall retained #[]
              let writtenExpr ← withMainContext <| Term.elabTerm written none
              let bridgeExpr ← withMainContext <| mkAppM bridgeName #[writtenExpr]
              let bridgeIdent ← introExpr `vecStobjStep bridgeExpr
              return #[written, bridgeIdent] ++ facts
            else
              let withinPrf ← mkDecideProof
                (← mkAppM ``LE.le #[mkNatLit (deltaNat + vecBytes), mkNatLit vwNat])
              let storeExpr ← mkAppM `CIL.Safety.ValidCall.store_numberBytes
                #[callProof, viewW, memPrf, mkNatLit deltaNat, numExpr, mkNatLit vecBytes,
                  nonEmptyPrf, withinPrf]
              let storeIdent ← introExpr `vecStobjStore storeExpr
              let bases := #["stored", "addressed", "written", "readback", "storedCall"]
              let index := firstUnusedSuffix (← getLCtx) bases
              let #[after, addressed, written, readback, retained] :=
                bases.map (fun base => mkIdent (suffixedName index base))
                | throwError "cilPrepareOutputStobj: expected names for {bases}"
              Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
                obtain ⟨$after, $addressed, $written, $readback, $retained⟩ := $storeIdent:ident
                try dsimp only [CIL.Safety.ArgumentView.reference] at $addressed:ident
                try dsimp only [CIL.Safety.ArgumentView.reference]
                  at $written:ident $readback:ident)))
              discard <| assertLoopFact `cilOutputCall retained #[]
              let writtenExpr ← withMainContext <| Term.elabTerm written none
              let bridgeExpr ← withMainContext <| mkAppM bridgeName #[writtenExpr]
              let bridgeIdent ← introExpr `vecStobjStep bridgeExpr
              return #[addressed, written, bridgeIdent] ++ facts
          catch _ => saved.restore
      return facts
  let some #[aggBytes] := argumentsOf? scalarW ``CIL.Value.aggregate 1 | return facts
  let bytesTerm ← Term.exprToSyntax aggBytes
  let mut lengthSimps : Array Term := #[
    mkCIdent ``CIL.Safety.numberBytes_length,
    mkCIdent ``List.length_append,
    mkCIdent ``List.length_replicate,
    mkCIdent ``List.length_cons,
    mkCIdent ``List.length_nil,
    mkCIdent ``Nat.reduceAdd,
    mkCIdent ``Nat.reduceMul]
  if env.contains `CIL.Safety.ArgumentView.bytes_length then
    lengthSimps := lengthSimps.push (mkCIdent `CIL.Safety.ArgumentView.bytes_length)
  if env.contains `CIL.Safety.sequentialWordBytes_length then
    lengthSimps := lengthSimps.push (mkCIdent `CIL.Safety.sequentialWordBytes_length)
  for (callProof, _, outputs) in ← collectValidCallsAt memory do
    for (position, view) in ← listEntries outputs do
      let view ← whnf view
      let some #[viewed, _] := argumentsOf? view `CIL.Safety.ArgumentView.mk 2 | continue
      let some deltaExpr ← cilMatchOutputReference viewed reference | continue
      let saved ← saveState
      try
        let call ← Term.exprToSyntax callProof
        let viewTerm ← Term.exprToSyntax view
        let lengthProof ← `(by
            try simp only [$[$lengthSimps:term],*, $[$facts:term],*]
            try dsimp only
            all_goals (first | rfl | assumption | decide | omega))
        let rbSimp : Array Term := lengthSimps ++ facts
        let isZero := (← getNatValue? deltaExpr) == some 0
        if isZero then
          let bases := #["stored", "written", "readback", "storedCall"]
          let index := firstUnusedSuffix (← getLCtx) bases
          let names := bases.map (fun base => mkIdent (suffixedName index base))
          let #[after, written, readback, retained] := names
            | throwError "cilPrepareOutputStobj: expected a name for each of {bases}"
          let store := Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.store_bytes_zero)
            #[call, viewTerm, ← `(List.mem_of_getElem? (i := $(quote position)) rfl),
              bytesTerm, lengthProof, lengthProof]
          Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
            obtain ⟨$after, $written, $readback, $retained⟩ := $store
            try dsimp only [CIL.Safety.ArgumentView.reference] at $written:ident $readback:ident
            try simp only [$[$rbSimp:term],*] at $readback:ident)))
          discard <| assertLoopFact `cilOutputCall retained #[]
          return (← prepareOperationFacts #[written]) ++ facts
        else
          let deltaTerm ← Term.exprToSyntax deltaExpr
          let bases := #["stored", "addressed", "written", "readback", "storedCall"]
          let index := firstUnusedSuffix (← getLCtx) bases
          let names := bases.map (fun base => mkIdent (suffixedName index base))
          let #[after, addressed, written, readback, retained] := names
            | throwError "cilPrepareOutputStobj: expected a name for each of {bases}"
          let store := Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.store_bytes)
            #[call, viewTerm, ← `(List.mem_of_getElem? (i := $(quote position)) rfl),
              deltaTerm, bytesTerm, lengthProof, lengthProof]
          Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
            obtain ⟨$after, $addressed, $written, $readback, $retained⟩ := $store
            try dsimp only [CIL.Safety.ArgumentView.reference] at $addressed:ident
            try dsimp only [CIL.Safety.ArgumentView.reference] at $written:ident $readback:ident
            try simp only [$[$rbSimp:term],*] at $readback:ident)))
          discard <| assertLoopFact `cilOutputCall retained #[]
          return (← prepareOperationFacts #[addressed, written]) ++ facts
      catch _ => saved.restore
  return facts

open Lean Meta in
/-- Prove `listExpr.length = n` in O(log n) kernel depth by preserving Lean's balanced `letE`
    encoding of large list literals and peeling 16-element chunks for raw `List.cons` chains. -/
private partial def proveListLength (listExpr : Expr) : MetaM (Option (Nat × Expr)) := do
  let listType ← whnf (← inferType listExpr)
  unless listType.isAppOfArity ``List 1 do return none
  let α := listType.appArg!
  let u ← getDecLevel α
  let rec unwrapHead (e : Expr) (fuel : Nat) : MetaM Expr := do
    if fuel == 0 then return e
    let e := e.consumeMData
    if e.isLet || e.isAppOfArity ``List.cons 3 || e.isAppOfArity ``List.nil 1 ||
        e.isAppOfArity ``List.replicate 3 || e.isAppOfArity ``HAppend.hAppend 6 ||
        e.isAppOfArity ``List.append 3 then
      return e
    if e.isProj then
      if let some val ← reduceProj? e then return ← unwrapHead val (fuel - 1)
    if let some #[arg] := argumentsOf? e ``CIL.StaticDescriptor.bytes 1 then
      let inner ← unwrapHead arg (fuel - 1)
      if let some #[_, _, bytesArg, _, _, _, _, _, _] :=
          argumentsOf? inner ``CIL.StaticDescriptor.mk 9 then
        return ← unwrapHead bytesArg (fuel - 1)
      if let some val ← reduceProj? (mkApp (mkConst ``CIL.StaticDescriptor.bytes) inner) then
        return ← unwrapHead val (fuel - 1)
    if let some val ← unfoldDefinition? e then return ← unwrapHead val (fuel - 1)
    return e
  let rec go (e : Expr) (envLen : FVarId → Option (Nat × Expr)) :
      MetaM (Option (Nat × Expr)) := do
    let e := e.consumeMData
    if e.isFVar then return envLen e.fvarId!
    if let .letE name ty val body nonDep := e then
      let valLen? ← do
        if (← whnf ty).isAppOfArity ``List 1 then
          match ← go val envLen with
          | some r => pure (some r)
          | none =>
            let valUnwrapped ← unwrapHead val 4
            if valUnwrapped != val then go valUnwrapped envLen else pure none
        else
          pure none
      return ← withLetDecl name ty val (nondep := nonDep) fun fvar => do
        let body' := body.instantiate1 fvar
        let envLen' := match valLen? with
          | some vl => fun id => if id == fvar.fvarId! then some vl else envLen id
          | none => envLen
        match ← go body' envLen' with
        | none => pure none
        | some (bn, bProof) =>
          let wrapped ← mkLetFVars #[fvar] bProof (generalizeNondepLet := false)
          pure (some (bn, wrapped))
    if e.isAppOfArity ``List.nil 1 then
      let eq := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
        (mkApp2 (mkConst ``List.length [u]) α e) (mkNatLit 0)
      return some (0, mkExpectedPropHint
        (mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Nat) (mkNatLit 0)) eq)
    if e.isAppOfArity ``List.cons 3 then
      let mut cur := e
      let mut chunks : Array (Array Expr × Expr) := #[]
      let mut tailElems : Array Expr := #[]
      while cur.consumeMData.isAppOfArity ``List.cons 3 do
        let args := cur.consumeMData.getAppArgs
        tailElems := tailElems.push args[1]!
        cur := args[2]!
        if tailElems.size == 16 then
          chunks := chunks.push (tailElems, cur)
          tailElems := #[]
      let some (tn, tProof) ← go cur envLen | return none
      let mut n := tn
      let mut proof := tProof
      let mut rest := cur
      for elem in tailElems.reverse do
        proof := mkApp5 (mkConst ``CIL.Safety.list_length_cons_step [u])
          α elem rest (mkNatLit n) proof
        rest := mkApp3 (mkConst ``List.cons [u]) α elem rest
        n := n + 1
      for (chunk, chunkRest) in chunks.reverse do
        proof := mkAppN (mkConst ``CIL.Safety.list_length_cons16 [u])
          (#[α] ++ chunk ++ #[chunkRest, mkNatLit n, proof])
        n := n + 16
      return some (n, proof)
    if e.isAppOfArity ``List.replicate 3 then
      let args := e.getAppArgs
      if let some count ← getNatValue? (← whnf args[1]!) then
        let prf ← mkAppOptM ``List.length_replicate #[some α, some args[1]!, some args[2]!]
        return some (count, prf)
    if let some #[_, _, _, _, l, r] := argumentsOf? e ``HAppend.hAppend 6 then
      let some (ln, lp) ← go (← unwrapHead l 4) envLen | return none
      let some (rn, rp) ← go (← unwrapHead r 4) envLen | return none
      let total := ln + rn
      let appLen ← mkAppOptM ``List.length_append #[some α, some l, some r]
      let addCongr ← mkCongr (← mkCongrArg (mkConst ``Nat.add) lp) rp
      let combined ← mkEqTrans appLen addCongr
      let finalEq := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
        (mkApp2 (mkConst ``List.length [u]) α e) (mkNatLit total)
      return some (total, mkExpectedPropHint combined finalEq)
    if let some #[_, l, r] := argumentsOf? e ``List.append 3 then
      let some (ln, lp) ← go (← unwrapHead l 4) envLen | return none
      let some (rn, rp) ← go (← unwrapHead r 4) envLen | return none
      let total := ln + rn
      let appLen ← mkAppOptM ``List.length_append #[some α, some l, some r]
      let addCongr ← mkCongr (← mkCongrArg (mkConst ``Nat.add) lp) rp
      let combined ← mkEqTrans appLen addCongr
      let finalEq := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
        (mkApp2 (mkConst ``List.length [u]) α e) (mkNatLit total)
      return some (total, mkExpectedPropHint combined finalEq)
    return none
  let head ← unwrapHead listExpr 8
  let some (n, prf) ← go head (fun _ => none) | return none
  let finalEq := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
    (mkApp2 (mkConst ``List.length [u]) α listExpr) (mkNatLit n)
  return some (n, mkExpectedPropHint prf finalEq)

open Lean Elab Tactic Meta in
/-- Materialize `staticReference_valid_result` for an `ldsflda` instruction when
    `StaticWorldValid descriptors memory` and `memory.WellFormed` are provable from the context.
    Introduces accessible static hypotheses (including `staticRead` and `staticSpanValid` at the
    concrete byte length) without traversing large static byte literals at default `maxRecDepth`. -/
private def cilPrepareStaticAddress (program methodIdx pcExpr instruction memory : Expr)
    (facts : Array Term) : TacticM (Array Term) := withMainContext do
  let env ← getEnv
  unless env.contains `CIL.Safety.staticReference_valid_result do return facts
  let worldsRef ← IO.mkRef (#[] : Array (Expr × Expr))
  let formedRef ← IO.mkRef (none : Option Expr)
  let recordWorldOrFormed (proof type : Expr) : MetaM Unit := do
    if let some #[descriptors, wMem] := argumentsOf? type `CIL.Safety.StaticWorldValid 2 then
      if ← exprMemEq wMem memory then
        worldsRef.modify (·.push (proof, descriptors))
    if (← formedRef.get).isNone then
      if type.isAppOfArity ``Memory.WellFormed 1 then
        if ← withNewMCtxDepth (isDefEq type.appArg! memory) then
          formedRef.set (some proof)
      else if let some #[callMem, inputs, outputs] := argumentsOf? type `CIL.Safety.ValidCall 3 then
        if ← exprMemEq callMem memory then
          formedRef.set (some (mkApp4 (mkConst `CIL.Safety.ValidCall.wellFormed)
            callMem inputs outputs proof))
      else if let some #[_, entryMem] := argumentsOf? type `CIL.Safety.EntryMemory 2 then
        if ← exprMemEq entryMem memory then
          formedRef.set (some (← mkAppM `CIL.Safety.EntryMemory.wellFormed #[proof]))
      else if let some #[_, _, frameMem, _, _, _] := argumentsOf? type `CIL.Safety.LoopFrame 6 then
        if ← exprMemEq frameMem memory then
          formedRef.set (some (← mkAppM `CIL.Safety.LoopFrame.wellFormed #[proof]))
  for decl in ← getLCtx do
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    let type := (← instantiateMVars decl.type).consumeMData
    recordWorldOrFormed decl.toExpr type
    -- Also unpack `And`, consumer `Prop` structures/definitions (e.g. `CallingConditions`),
    -- and `Checked.entryMemory`.
    let staticTargets := #[`CIL.Safety.StaticWorldValid, ``Memory.WellFormed,
      `CIL.Safety.ValidCall, `CIL.Safety.EntryMemory, `CIL.Safety.LoopFrame]
    if propTypeMayHaveHead env type staticTargets then
      for (_, subProof, subType) in ← extractByHeadFromProof decl.toExpr type staticTargets do
        unless subType.isForall do
          recordWorldOrFormed subProof subType
  let some formedExpr ← formedRef.get | return facts
  let worlds ← worldsRef.get
  if worlds.isEmpty then return facts
  let some bodyExpr ← cilLookupBody program methodIdx instruction | return facts
  let some (descriptorExpr, siteProof) ← resolveStaticSite? bodyExpr pcExpr | return facts
  let saved ← saveState
  try
    let memTerm ← Term.exprToSyntax memory
    let descTerm ← Term.exprToSyntax descriptorExpr
    let formedTerm ← Term.exprToSyntax formedExpr
    let siteTerm ← Term.exprToSyntax siteProof
    let selected? ← worlds.findSomeM? fun (worldProof, descriptors) => do
      for (pos, entry) in ← (try listEntries descriptors catch _ => pure #[]) do
        if entry == descriptorExpr || (← withNewMCtxDepth (isDefEq entry descriptorExpr)) then
          let member ← `(List.mem_of_getElem? (i := $(quote pos)) rfl)
          return some (worldProof, descriptors, member)
      -- Head-only index search inside `programStaticDescriptors prog` avoids unfolding 512 bytes.
      if let some #[progExpr] :=
          argumentsOf? descriptors.consumeMData `CIL.Safety.programStaticDescriptors 1 then
        let mut idx := 0
        for (_, methodExpr) in ← (try listEntries progExpr catch _ => pure #[]) do
          let mut b := methodExpr.consumeMData
          for _ in [:4] do
            if b.isAppOf ``CIL.Method.mk then break
            if let some u ← unfoldDefinition? b then b := u.consumeMData else break
          let sitesRaw := mkApp (mkConst ``CIL.Method.staticSites) b
          let sitesExpr ← match ← reduceProj? sitesRaw with
            | some v => pure v
            | none => if b.isAppOf ``CIL.Method.mk then whnf sitesRaw else pure sitesRaw
          for (_, siteEntry) in ← (try listEntries sitesExpr catch _ => pure #[]) do
            let some #[_, _, _, entryDesc] := argumentsOf? (← whnfR siteEntry) ``Prod.mk 4
              | idx := idx + 1; continue
            if entryDesc == descriptorExpr ||
                (← withNewMCtxDepth (isDefEq entryDesc descriptorExpr)) then
              let member ← `(List.mem_of_getElem? (i := $(quote idx)) rfl)
              return some (worldProof, descriptors, member)
            idx := idx + 1
      let savedMem ← saveState
      let membership ← mkAppM ``Membership.mem #[descriptors, descriptorExpr]
      if let some proof ← observing? <| Term.withoutErrToSorry <| withoutRecover <|
          Term.withSynthesize <| Term.elabTerm (← `(by first
            | assumption
            | (simp only [CIL.Safety.programStaticDescriptors, List.flatMap, List.map,
                List.append, List.nil_append, List.cons_append, List.mem_cons,
                or_true, true_or, cil_code]; first | rfl | trivial)
            | decide)) (some membership) then
        let proof ← instantiateMVars proof
        if !proof.hasMVar && !proof.hasSorry then
          return some (worldProof, descriptors, ← Term.exprToSyntax proof)
      savedMem.restore
      return none
    let some (worldProof, descriptors, selectedTerm) := selected? | do
      saved.restore
      return facts
    let descsTerm ← Term.exprToSyntax descriptors
    let worldTerm ← Term.exprToSyntax worldProof
    let opaqueVal ← do
      let raw := mkApp (mkConst ``CIL.StaticDescriptor.opaqueValue) descriptorExpr
      match ← reduceProj? raw with
      | some v => whnf v
      | none => whnf raw
    let isConcrete := opaqueVal.isConstOf ``Bool.false
    let boundTerm : Term ←
      if isConcrete then
        `(by intro h; cases h)
      else
        `(by assumption)
    let bases := #["staticMemory", "staticRef", "staticResolved", "staticWorld", "staticBinding",
      "staticAddress", "staticFormed", "staticBelow", "staticGrown", "staticRead",
      "staticSpanValid"]
    let suffixIdx := firstUnusedSuffix (← getLCtx) bases
    let names := bases.map fun base => mkIdent (suffixedName suffixIdx base)
    let #[after, ref, resolved, nextWorld, binding, addr, formedAfter, below, grown,
      staticRead, spanValid] := names
      | throwError "cilPrepareStaticAddress: expected a name for each of {bases}"
    let refFormed := mkIdent (← mkFreshUserName `staticRefFormed)
    let resTerm := Syntax.mkApp (mkCIdent `CIL.Safety.staticReference_valid_result)
      #[descTerm, descsTerm, memTerm, formedTerm, worldTerm, selectedTerm, boundTerm]
    Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
      obtain ⟨$after, $ref, $resolved, $nextWorld, $binding⟩ := $resTerm
      have $addr:ident := CIL.Safety.staticAddress_resolved $siteTerm $resolved
      have $formedAfter:ident :=
        CIL.Safety.staticReference_preserves_wellFormed _ _ _ _ $formedTerm $resolved)))
    if env.contains `CIL.Safety.staticReference_preserves_memory_below then
      Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
        have $below:ident :=
          $(mkCIdent `CIL.Safety.staticReference_preserves_memory_below) _ _ _ _ $resolved))
    if env.contains `CIL.Safety.staticReference_nextIdentity_le then
      Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
        have $grown:ident :=
          $(mkCIdent `CIL.Safety.staticReference_nextIdentity_le) _ _ _ _ $resolved))
    if env.contains `CIL.Safety.StaticBindingValid.reference_valid then
      Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
        have $refFormed:ident :=
          $(mkCIdent `CIL.Safety.StaticBindingValid.reference_valid) $binding))
      discard <| assertLoopFact `cilOutputFact refFormed #[]
    let bytesProj := mkApp (mkConst ``CIL.StaticDescriptor.bytes) descriptorExpr
    let lenInfo? ← proveListLength bytesProj
    -- Extract a clean bytes expression (preserving named table defs like `cascadeTable`).
    let cleanBytes? : Option Expr ← do
      let mut d := descriptorExpr.consumeMData
      for _ in [:4] do
        if d.isAppOf ``CIL.StaticDescriptor.mk then break
        if let some u ← unfoldDefinition? d then d := u.consumeMData else break
      if let some #[_, _, bExpr, _, _, _, _, _, _] :=
          argumentsOf? d ``CIL.StaticDescriptor.mk 9 then
        pure (some bExpr)
      else pure none
    if isConcrete && env.contains `CIL.Safety.StaticBindingValid.read_of_length then
      if let some (lenNat, lenProof) := lenInfo? then
        let savedRead ← saveState
        try
          let lenProofT ← Term.exprToSyntax lenProof
          let lenT := Syntax.mkNumLit (toString lenNat)
          -- If the goal's postcondition names a closed byte table `targetBytes` in a matching
          -- `read _ _ lenNat 1 = .ok targetBytes` clause, equate `descriptor.bytes = targetBytes`
          -- via kernel decision so `staticRead` uses the consumer's named table directly.
          let mut matchedNamed := false
          if env.contains `CIL.Safety.StaticBindingValid.read_of_bytes then
            let collectNamedReads (root : Expr) (acc : Array (Expr × Expr × Expr)) :
                Array (Expr × Expr × Expr) := Id.run do
              let mut out := acc
              let mut visited : Std.HashSet Expr := {}
              let mut stack : Array Expr := #[root]
              while !stack.isEmpty do
                let sub := stack.back!
                stack := stack.pop
                if visited.contains sub then continue
                visited := visited.insert sub
                let s := sub.consumeMData
                if let some (_, lhs, rhs) := s.eq? then
                  match argumentsOf? lhs.consumeMData ``CIL.Safety.read 4,
                        argumentsOf? rhs.consumeMData ``Except.ok 3 with
                  | some #[_, _, wExpr, alExpr], some #[_, _, tb] =>
                    let tbC := tb.consumeMData
                    if !tbC.hasFVar && !tbC.hasMVar && !tbC.hasLooseBVars &&
                        !tbC.isAppOf ``List.cons && !tbC.isAppOf ``List.nil then
                      unless out.any (fun (w, a, b) =>
                          w == wExpr && a == alExpr && b == tbC) do
                        out := out.push (wExpr, alExpr, tbC)
                  | _, _ => pure ()
                match s with
                | .app f a => stack := stack.push a; stack := stack.push f
                | .lam _ t b _ => stack := stack.push b; stack := stack.push t
                | .forallE _ t b _ => stack := stack.push b; stack := stack.push t
                | .letE _ t v b _ =>
                  stack := stack.push b; stack := stack.push v; stack := stack.push t
                | .proj _ _ e => stack := stack.push e
                | _ => pure ()
              return out
            let goalTarget ← instantiateMVars (← getMainTarget)
            let mut candidates := collectNamedReads goalTarget #[]
            -- Also inspect folded `MethodContract.Returns` or `MethodContract.post` inside the
            -- goal's continuation so named byte tables in contract postconditions are found.
            let findPostIn (expr : Expr) : Option Expr :=
              expr.find? fun sub =>
                let s := sub.consumeMData
                s.isAppOf `CIL.Safety.MethodContract.post ||
                  match s.getAppFn with
                  | .proj `CIL.Safety.MethodContract _ _ => true
                  | _ => false
            let mut postSub? := findPostIn goalTarget
            if postSub?.isNone then
              if let some retSub := goalTarget.find? (fun sub =>
                  sub.consumeMData.isAppOf `CIL.Safety.MethodContract.Returns) then
                try
                  if let some u ← unfoldDefinition? retSub.consumeMData then
                    postSub? := findPostIn u.headBeta
                catch _ => pure ()
            if let some postSub := postSub? then
              try
                let reducedPost ← reduceContractPostType postSub
                candidates := collectNamedReads reducedPost candidates
              catch _ => pure ()
            for (wExpr, alExpr, targetBytes) in candidates do
              if wExpr.hasLooseBVars || alExpr.hasLooseBVars then continue
              let widthOk ← try
                  pure ((← getNatValue? (← whnf wExpr)) == some lenNat &&
                    (← getNatValue? (← whnf alExpr)) == some 1)
                catch _ => pure false
              unless widthOk do continue
              let sameAsClean := match cleanBytes? with
                | some cb => cb == targetBytes
                | none => false
              if sameAsClean then break
              let savedNamed ← saveState
              try
                let tbT ← Term.exprToSyntax targetBytes
                Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
                  have $staticRead:ident :
                      CIL.Safety.read $after $ref $lenT 1 = .ok $tbT :=
                    $(mkCIdent `CIL.Safety.StaticBindingValid.read_of_bytes)
                      $binding rfl $lenProofT (by decide +kernel)))
                matchedNamed := true
                break
              catch _ => savedNamed.restore
          unless matchedNamed do
            match cleanBytes? with
            | some bytesExpr =>
              let bytesT ← Term.exprToSyntax bytesExpr
              Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
                have $staticRead:ident :
                    CIL.Safety.read $after $ref $lenT 1 = .ok $bytesT :=
                  $(mkCIdent `CIL.Safety.StaticBindingValid.read_of_length)
                    $binding rfl $lenProofT))
            | none =>
              Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
                have $staticRead:ident :=
                  $(mkCIdent `CIL.Safety.StaticBindingValid.read_of_length)
                    $binding rfl $lenProofT))
        catch _ => savedRead.restore
    if env.contains `CIL.Safety.StaticBindingValid.spanView_validate_of_length then
      let savedSpan ← saveState
      try
        match lenInfo? with
        | some (_, lenProof) =>
          let lenProofT ← Term.exprToSyntax lenProof
          Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
            have $spanValid:ident :=
              $(mkCIdent `CIL.Safety.StaticBindingValid.spanView_validate_of_length)
                $formedAfter $binding $lenProofT (by decide)))
          discard <| assertLoopFact `cilOutputFact spanValid #[]
        | none =>
          if env.contains `CIL.Safety.StaticBindingValid.spanView_validate then
            Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
              have $spanValid:ident :=
                $(mkCIdent `CIL.Safety.StaticBindingValid.spanView_validate)
                  $formedAfter $binding (by dsimp only [cil_code]; decide)
              try simp only [List.length_cons, List.length_nil, List.length_replicate,
                Nat.reduceAdd, cil_code] at $spanValid:ident)))
            discard <| assertLoopFact `cilOutputFact spanValid #[]
      catch _ => savedSpan.restore
    return facts.push addr
  catch _ =>
    saved.restore
    return facts

open Lean Elab Tactic Meta in
/-- Materialize a checked output store, `initobj`, static address (`ldsflda`), or output address
    computation (`ldflda` / `Unsafe.Add`) in the outer continuation. Permissions remain real
    premises. -/
def cilPrepareOutputStore (instructionFound : Term) (operation : Name)
    (facts : Array Term) : TacticM (Array Term) := withMainContext do
  unless [``CIL.Instruction.stind, ``CIL.Instruction.stobj, ``CIL.Instruction.stfld,
      ``CIL.Instruction.initobj, ``CIL.Instruction.ldflda, ``CIL.Instruction.ldobj,
      ``CIL.Instruction.ldind, ``CIL.Instruction.ldfld,
      ``CIL.Instruction.ldsflda, ``CIL.Instruction.ldarga, ``CIL.Instruction.ldloca,
      ``CIL.Instruction.call].contains operation do
    return facts
  let isSliceLoadOp := operation == ``CIL.Instruction.ldobj ||
    operation == ``CIL.Instruction.ldind || operation == ``CIL.Instruction.ldfld
  -- Return immediately with zero allocations when no `ValidCall` is in scope (except ops that
  -- can also step from local `access`/`read`/`StaticWorld`).
  let env ← getEnv
  let hasValidCall := (← getLCtx).any fun decl =>
    !decl.isImplementationDetail && !isWalkTailAlias decl &&
      (decl.type.hasMVar ||
        propTypeMayHaveHead env decl.type #[`CIL.Safety.ValidCall, ``CIL.Safety.access])
  if !hasValidCall && !isSliceLoadOp && operation != ``CIL.Instruction.initobj &&
      operation != ``CIL.Instruction.ldsflda &&
      operation != ``CIL.Instruction.ldarga && operation != ``CIL.Instruction.ldloca &&
      operation != ``CIL.Instruction.call then
    return facts
  if isSliceLoadOp && !hasValidCall then
    let hasReadOrFormed := (← getLCtx).any fun decl =>
      !decl.isImplementationDetail && !isWalkTailAlias decl &&
        (decl.type.hasMVar || decl.type.consumeMData.isAppOfArity ``Memory.WellFormed 1 ||
         decl.type.consumeMData.isAppOfArity `CIL.Safety.EntryMemory 2 ||
         decl.type.consumeMData.isAppOfArity `CIL.Safety.LoopFrame 6 ||
         decl.type.consumeMData.isAppOfArity `CIL.Safety.CallResult 9 ||
         (decl.type.consumeMData.find? (·.isConstOf ``CIL.Safety.read)).isSome)
    unless hasReadOrFormed do return facts
  let some execution := activeRunTerm? (← instantiateMVars (← getMainTarget)) | return facts
  let #[program, _, methodIdx, pcExpr, argsExpr, frameExpr, stackTerm, memory] :=
      execution.getAppArgs | return facts
  let instruction ← inferType (← Term.elabTerm instructionFound none)
  if operation == ``CIL.Instruction.ldsflda then
    return ← cilPrepareStaticAddress program methodIdx pcExpr instruction memory facts
  let stack ← listEntries stackTerm
  let some (_, _, found) := instruction.eq? | return facts
  let some fetchedOp := lastArgument? found | return facts
  let opcode ← whnf fetchedOp
  if operation == ``CIL.Instruction.ldarga || operation == ``CIL.Instruction.ldloca then
    return ← cilPrepareLocalAddress program methodIdx instruction opcode frameExpr argsExpr
      memory facts
  if operation == ``CIL.Instruction.initobj then
    return ← cilPrepareInitobj program methodIdx instruction opcode memory stack facts
  if isSliceLoadOp then
    return ← cilPrepareSliceLoad program methodIdx instruction opcode memory operation stack facts
  if operation == ``CIL.Instruction.ldflda then
    return ← cilPrepareOutputAddress program methodIdx instruction opcode memory operation stack
      facts
  if operation == ``CIL.Instruction.call then
    let addrFacts ← cilPrepareOutputAddress program methodIdx instruction opcode memory operation
      stack facts
    if addrFacts.size != facts.size then return addrFacts
    let writeFacts ← cilPrepareCallWrite program methodIdx instruction opcode memory stack facts
    if writeFacts.size != facts.size then return writeFacts
    return ← cilPrepareSliceLoad program methodIdx instruction opcode memory operation stack facts
  let some (_, value) := stack[0]? | return facts
  let some (_, address) := stack[1]? | return facts
  let value ← whnfR value
  let address ← whnfR address
  let some #[scalar] := argumentsOf? value ``Value.scalar 1 | return facts
  let some #[target] := argumentsOf? address ``Value.reference 1 | return facts
  let target ← whnfR target
  let some #[reference] := argumentsOf? target ``ManagedReference.address 1 | return facts
  if operation == ``CIL.Instruction.stobj then
    let stobjFacts ← cilPrepareOutputStobj memory reference scalar facts
    if stobjFacts.size != facts.size then return stobjFacts
  unless env.contains `CIL.Safety.ValidCall.store_word do return facts
  let calls ← collectValidCallsAt memory
  if calls.isEmpty then return facts
  let some #[wordValue] := argumentsOf? scalar ``CIL.Value.i64 1 | return facts
  let word ← Term.exprToSyntax wordValue
  let mut fieldOffsetExpr := mkNatLit 0
  if operation == ``CIL.Instruction.stobj then
    let some bodyExpr ← cilLookupBody program methodIdx instruction | return facts
    let some type := lastArgument? opcode | return facts
    let shape := mkApp2 (mkConst ``CIL.Method.valueShape) bodyExpr type
    let some (.done resolved) ← ResolutionFacts.sharedShape? ``CIL.Method.valueShape shape
      | return facts
    let some #[width, _] := argumentsOf? resolved.expr ``CIL.ValueShape.primitive 2 | return facts
    unless ← isDefEq width (mkNatLit 8) do return facts
  if operation == ``CIL.Instruction.stind then
    let some kind := lastArgument? opcode | return facts
    unless (← isDefEq kind (mkConst ``CIL.NumericKind.i8)) ||
        (← isDefEq kind (mkConst ``CIL.NumericKind.i)) do return facts
  if operation == ``CIL.Instruction.stfld then
    let some bodyExpr ← cilLookupBody program methodIdx instruction | return facts
    let some field := lastArgument? opcode | return facts
    let some (shape, _) ← fieldShapeKnown? bodyExpr field | return facts
    let some #[fieldOffset, width, _] := argumentsOf? shape ``CIL.FieldShape.value 3 | return facts
    unless ← isDefEq width (mkNatLit 8) do return facts
    fieldOffsetExpr := fieldOffset
  for (callProof, _, outputs) in calls do
    for (position, view) in ← listEntries outputs do
      let view ← whnf view
      let some #[viewed, _] := argumentsOf? view `CIL.Safety.ArgumentView.mk 2 | continue
      let some deltaExpr ← cilMatchOutputReference viewed reference | continue
      let totalOffset ← match ← getNatValue? deltaExpr, ← getNatValue? fieldOffsetExpr with
        | some d, some f => pure (mkNatLit (d + f))
        | _, _ => whnf (mkApp2 (mkConst ``Nat.add) deltaExpr fieldOffsetExpr)
      let offsetTerm ← Term.exprToSyntax totalOffset
      let saved ← saveState
      try
        let call ← Term.exprToSyntax callProof
        let view ← Term.exprToSyntax view
        let bases := #["stored", "addressed", "written", "readback", "storedCall"]
        let index := firstUnusedSuffix (← getLCtx) bases
        let names := bases.map (fun base => mkIdent (suffixedName index base))
        let #[after, addressed, written, readback, retained] := names
          | throwError "cilPrepareOutputStore: expected a name for each of {bases}"
        let store := Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.store_word)
          #[call, view, ← `(List.mem_of_getElem? (i := $(quote position)) rfl), offsetTerm,
            ← `(by dsimp only; first | decide | omega), word]
        Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
          obtain ⟨$after, $addressed, $written, $readback, $retained⟩ := $store
          try dsimp only [CIL.Safety.ArgumentView.reference] at $addressed:ident)))
        discard <| assertLoopFact `cilOutputCall retained #[]
        -- Reached symbolic values already match the stepper; literal writes need its
        -- evaluated conversions as well.
        let prepared ← prepareOperationFacts #[addressed, written]
        let prepared ← withMainContext do
          let type ← inferType (← Term.elabTerm written none)
          if hasClosedLiteralOperand type then
            normaliseStepFacts (← `(Lean.Parser.Tactic.optConfig|)) prepared
          else pure prepared
        return facts ++ prepared
      catch _ =>
        saved.restore
  return facts

open Lean Elab Tactic Meta in
/-- Whether the main goal is an equation whose right side is syntactically `Except.error`. -/
def cilGoalStatesFault : TacticM Bool := withMainContext do
  return (← instantiateMVars (← getMainTarget)).consumeMData.eq?.any
    fun (_, _, result) => result.isAppOf ``Except.error

/-- Discharge an `enterFrame body args memory = .ok (?frame, ?entered)` premise by matching any
    `enterFrame` equation in `facts` or the local context directly before falling back to
    `cil_checked_side`, avoiding bottom-up `checkedScalarConstructor` mutation of by-value scalar
    wrappers such as `valueEncoding v`. -/
syntax "cil_enter_setup" "[" term,* "]" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_enter_setup [$facts:term,*]) => withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let isEnterGoal := match target.consumeMData.eq? with
      | some (_, lhs, _) => lhs.consumeMData.isAppOf ``CIL.Safety.enterFrame
      | none => false
    if isEnterGoal then
      for fact in facts.getElems do
        let saved ← saveState
        try
          let proof ← Term.withoutErrToSorry <| Term.elabTerm fact none
          let pTy ← instantiateMVars (← inferType proof)
          if pTy.consumeMData.eq?.any (·.2.1.consumeMData.isAppOf ``CIL.Safety.enterFrame) then
            if ← isDefEq pTy target then
              goal.assign proof
              replaceMainGoal []
              return
          saved.restore
        catch _ => saved.restore
      for decl in ← getLCtx do
        if decl.isImplementationDetail || isWalkTailAlias decl then continue
        let dTy := (← instantiateMVars decl.type).consumeMData
        if dTy.eq?.any (·.2.1.consumeMData.isAppOf ``CIL.Safety.enterFrame) then
          let saved ← saveState
          if ← isDefEq dTy target then
            goal.assign decl.toExpr
            replaceMainGoal []
            return
          saved.restore
    evalTactic (← `(tactic| cil_checked_side [$facts,*]))

/-- Enters an `invoke` goal through `invoke_of_run_fault` when it states `.error`, else through
    `invoke_of_run`, and leaves the goal unchanged when entry fails. A goal already about `run`
    tries neither, since unifying an entry lemma against it costs a failed defeq check. -/
syntax "cil_checked_entry" "[" term,* "]" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_checked_entry [$facts:term,*]) => withMainContext do
    let target := (← instantiateMVars (← getMainTarget)).consumeMData
    if target.eq?.any (·.2.1.consumeMData.isAppOf ``CIL.Safety.run) then return
    let entry := mkIdent (if ← cilGoalStatesFault then ``CIL.Safety.invoke_of_run_fault
      else ``CIL.Safety.invoke_of_run)
    evalTactic (← `(tactic| try
      (cil_strict apply $entry
       · cil_lookup [$facts,*]
       · cil_checked_side [$facts,*]
       · cil_enter_setup [$facts,*]
       try cil_normalize_frame)))

/-- Whether an opcode steps to a call action: `call` without `tail.`, or `callvirt` with a
    non-null receiver. The driver has no tail-transfer step, so a tail call fails here. -/
def callsCallee (operation : Lean.Name) : Bool :=
  operation == ``CIL.Instruction.call || operation == ``CIL.Instruction.callvirt

open Lean Elab Tactic Meta in
/-- The link lookup for this instruction proves that it has no callee. -/
def unlinkedPc (body pc : Expr) (facts : Array Term := #[]) : TacticM Bool := withMainContext do
  let some fact ← stepLinkFact? body pc facts | return false
  statesNone fact

open Lean Elab Tactic Meta in
/-- The link expression proved at a fetched call or constructor, if the lookup is known. -/
private def fetchedLink? (operation : Name) (instructionFound : Term) (facts : Array Term) :
    TacticM (Option Expr) := withMainContext do
  unless operation == ``CIL.Instruction.call || operation == ``CIL.Instruction.newobj do
    return none
  let found ← instantiateMVars (← inferType (← Term.elabTerm instructionFound none))
  let some (_, lookup, _) := found.consumeMData.eq? | return none
  let some (code, pc) := indexedLookup? lookup | return none
  let some #[body] := argumentsOf? code ``CIL.Method.code 1 | return none
  let some proof ← stepLinkFact? body pc facts | return none
  return (← inferType proof).eq?.map (·.2.2)

open Lean Elab Tactic in
/-- A known empty link selects runtime model lookup for a call or constructor. -/
def unlinkedModelSite (operation : Name) (instructionFound : Term) (facts : Array Term) :
    TacticM Bool := do
  return (← fetchedLink? operation instructionFound facts).any (·.isAppOf ``Option.none)

open Lean Elab Tactic Meta in
/-- One `run` step: prove the method and instruction lookups once, then apply only the
    composition lemma for the fetched opcode. A call proves its callee and leaves the caller's
    continuation as the goal. Toward a stated fault, a step that raises it ends the run. -/
def cilRunStepNodes (facts : Array Term) : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  if target.eq?.any (fun (_, current, _) =>
      current.consumeMData.isAppOf ``CIL.Safety.invoke) then
    throwError "Invocation entry must succeed before fetching an instruction"
  -- `run_fault` can close only at the pc the stated fault names; elsewhere it only costs.
  let faulting ← match target.eq? with
    | some (_, current, result) =>
      if !result.isAppOf ``Except.error then pure false
      else
        let some located := lastArgument? result | pure true
        let located := located.consumeMData
        if let (some #[_, faultPc, _], some #[_, _, _, pc, _, _, _, _]) :=
            (argumentsOf? located ``CIL.Safety.LocatedFault.mk 3,
              argumentsOf? current ``CIL.Safety.run 8) then
          withNewMCtxDepth <| withTransparency .instances <|
            isDefEq faultPc pc
        else pure true
    | none => pure false
  let (methodSyntax, instructionSyntax, operation) ←
    cilFetchedOp ``CIL.Safety.run_next (fun e => e.eq?.map (·.2.1)) 3 facts
  -- An aggregate constructor or a zero-length String.Create can continue without a callee.
  -- Retrying a failed direct call as an ordinary step repeats the failed proof search.
  let constructs := operation == ``CIL.Instruction.newobj
  let link ← fetchedLink? operation instructionSyntax facts
  let modelled := link.any (·.isAppOf ``Option.none)
  let callback := link.any fun value =>
    match argumentsOf? value ``Option.some 2 with
    | some #[_, target] => target.consumeMData.isAppOf ``CIL.Link.indirect
    | _ => false
  -- These fault before their callee runs: a call site the link table omits, a short heap
  -- budget, a null receiver, or a receiver whose class a dispatch table omits.
  let faultsFirst := constructs || callsCallee operation
  evalTactic (← if operation == ``CIL.Instruction.ret then
      `(tactic| cil_checked_return_at $methodSyntax $instructionSyntax [$facts,*])
    else if (callsCallee operation || constructs) && !modelled then
      let call ← if constructs || callback then
        `(tactic| first
          | cil_checked_call_open_at $methodSyntax $instructionSyntax [$facts,*]
          | cil_checked_next_at $methodSyntax $instructionSyntax [$facts,*])
        else `(tactic| cil_checked_call_open_at $methodSyntax $instructionSyntax [$facts,*])
      if faulting && faultsFirst then
        `(tactic| first
          | cil_checked_fault_at $methodSyntax $instructionSyntax [$facts,*]
          | $call:tactic)
      else pure call
    else if faulting then
      `(tactic| first
        | cil_checked_fault_at $methodSyntax $instructionSyntax [$facts,*]
        | cil_checked_next_at $methodSyntax $instructionSyntax [$facts,*])
    else
      `(tactic| cil_checked_next_at $methodSyntax $instructionSyntax [$facts,*]))

open Lean Elab Tactic in
/-- `cilRunStepNodes` on the record of normal-form nodes of the running driver, so that a
    simplification leaves alone what earlier steps visited and left unchanged. -/
def cilRunStep (facts : Array Term) : TacticM Unit :=
  withNormalNodes facts (cilRunStepNodes facts)

/-- One `run` step of the goal, chosen by the fetched opcode; at a call it proves the callee and
    leaves the caller's continuation. -/
syntax "cil_checked_run_step" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| cil_checked_run_step [$facts:term,*]) => cilRunStep facts.getElems

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cil_checked_steps_normalized $[child%$child]? [$facts:term,*]) => do
    evalTactic (← `(tactic| (
      try (conv => lhs; arg 2; cil_reduce_fuel)
      cil_checked_entry [$facts,*])))
    let walk := evalTactic (← `(tactic|
      cil_steps_from "cil_checked_steps took no step: the method or instruction lookup, or the \
        first step, did not close; pass the lookup hypothesis, feature facts or step facts"
        cil_checked_run_step [$facts,*]))
    if child.isSome && (← getNormalNodes).active then walk else withNormalRun walk

/-- Proves an `invoke` or `run` goal, returning or stating a located fault, by checked
    stepping with `facts` and the object evidence facts of the context, such as `live.formed` of
    a `LiveObject` and the load a scalar field's `Readable` gives, normalised once at entry. A goal
    `∃ fuel, invoke ..` takes the execution bound of its method as the fuel, and the projections
    of a defined contract are unfolded. Stops at the first step it cannot take, leaving that
    goal; fails if it takes none. -/
syntax "cil_checked_steps" "[" term,* "]" : tactic

open Lean Elab Tactic Meta in
/-- States the goal without `let` terms, as the simplifications of a step leave it. Lean writes a
    list literal of 64 or more entries with `let`, and the kernel would compare the two forms. -/
private def expandLets : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if (target.find? (·.isLet)).isSome then
    let expanded ← zetaReduce target (zetaDelta := false) (beta := false)
    replaceMainGoal [← goal.replaceTargetDefEq (ShareCommon.shareCommon' expanded)]

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cil_checked_steps [$facts:term,*]) => do
    evalTactic (← `(tactic| (cil_supply_fuel; cil_unfold_contracts)))
    expandLets
    let prepared ← prepareStepFacts facts.getElems
    withMainContext <| evalTactic (← `(tactic| cil_checked_steps_normalized [$[$prepared:term],*]))

/-- `cil_checked_steps` with no facts. -/
macro "cil_checked_steps" : tactic => `(tactic| cil_checked_steps [])

/-- Exactly `n` fetched steps of the left-hand `run`, for run-to-run goals whose target state
    is not syntactically the stepped one; unbounded stepping would run past it when the fuel is
    a literal. -/
syntax "cil_checked_steps " num " [" term,* "]" : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cil_checked_steps $count:num [$facts:term,*]) => do
    let prepared ← prepareStepFacts facts.getElems
    -- Focus the original goal: an early close must error, not step into an unrelated pending goal.
    focus do
      withNormalRun do
        for taken in [:count.getNat] do
          if (← getGoals).isEmpty then
            throwError "cil_checked_steps {count.getNat}: the goal closed after {taken} steps"
          cilRunStep prepared
      -- Fold the stepped pc (`2 + 1`) so the residual matches a target stated with a numeral.
      unless (← getGoals).isEmpty do
        evalTactic (← `(tactic| try (conv => lhs; arg 4; simp only [Nat.reduceAdd])))

/-- `cil_checked_steps n` with no facts. -/
macro "cil_checked_steps " count:num : tactic => `(tactic| cil_checked_steps $count [])

end CIL.Safety
