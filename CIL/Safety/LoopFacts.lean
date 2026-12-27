import CIL.Safety.Execution
import CIL.TermAccess

/-!
# Loop facts from the proof context

The facts a proof's context already determines, gathered for the stepping tactics. The loop
tactics in `CIL.Safety.LoopAutomation` take the definitions `bind_entry` and `bind_cutpoint`
generated in scope, hypotheses that state checked steps, loads, stores and span checks, and the
facts that follow from checked spans, numeric entry homes, entry memory and object evidence. The
straight-line tactics in `CIL.Safety.SymbolicExecution` take the object evidence alone
(`gatherEvidenceFacts`). Hypotheses are selected by the head of their type, so a context of
unrelated hypotheses adds nothing to simp.
-/

namespace CIL.Safety

open Lean in
/-- The structures `bind_entry` generates as the evidence of an allocating entry. -/
initialize entryEvidence : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NameSet.insert
    addImportedFn := fun modules => modules.foldl (fun names added =>
      added.foldl NameSet.insert names) {} }

open Lean Meta in
/-- The facts of `proof`, entry evidence stated by `type`: each field's name, proof and
    statement. Empty for any other statement, so the loop tactics read an entry's `setup` and
    `frame` from its evidence as they read hypotheses. -/
def entryEvidenceFields (proof type : Expr) : MetaM (Array (Name × Expr × Expr)) := do
  let .const name _ := type.getAppFn | return #[]
  unless (entryEvidence.getState (← getEnv)).contains name do return #[]
  (getStructureFields (← getEnv) name).mapM fun field => do
    let selected ← mkAppM (name ++ field) #[proof]
    return (field, selected, (← instantiateMVars (← inferType selected)).consumeMData)

/-- Heads of the equations the loop tactics take from the context: checked steps, local, memory
    and static field loads and stores, span element, slice, validity, width and mode checks, array
    validity and element type, formed references, `Unsafe.Add` results, shared-pool operations
    and span field assignments, types and loads. -/
def loopFactHeads : List Lean.Name :=
  [``CIL.Safety.step, ``CIL.Safety.instruction, ``CIL.Safety.memoryInstruction,
    ``CIL.Safety.staticInstruction, ``CIL.Safety.staticLoad, ``CIL.Safety.staticAddress,
    ``CIL.Safety.loadLocal, ``CIL.Safety.storeLocal,
    ``CIL.Safety.loadValue, ``CIL.Safety.loadSlot, ``CIL.Safety.storeValue,
    ``CIL.Safety.SpanView.element,
    ``CIL.Safety.SpanView.slice, ``CIL.Safety.SpanView.validate, ``CIL.Safety.SpanView.width,
    ``CIL.Safety.SpanView.writable, ``CIL.Safety.ArrayView.validate,
    ``CIL.Safety.ArrayView.elementType, ``CIL.Safety.form,
    ``CIL.Safety.add, ``CIL.Safety.sharedPool, ``CIL.Safety.poolReceiver,
    ``CIL.Safety.rentArray, ``CIL.Safety.returnArray, ``CIL.Safety.storeSpanField,
    ``CIL.Safety.spanFieldTyped, ``CIL.Safety.loadSpanField]

/-- The facts about caller storage that read only allocations, so a loop frame carries them from
    its caller's memory to its own (`CIL.Safety.LoopCallerFacts`), with the lemma that does. -/
def loopCallerFacts : List (Lean.Name × Lean.Name) :=
  [(``CIL.Safety.form, `LoopFrame.caller_form), (``CIL.Safety.add, `LoopFrame.caller_add),
    (``CIL.Safety.SpanView.validate, `LoopFrame.caller_valid),
    (``CIL.Safety.ArrayView.validate, `LoopFrame.caller_array_valid),
    (``CIL.Safety.SpanView.element, `LoopFrame.caller_element),
    (``CIL.Safety.SpanView.slice, `LoopFrame.caller_slice)]

/-- Evidence about a class instance, a field of one or an array of them, read from the context by
    the head of its statement. -/
structure ObjectEvidence where
  /-- The predicate. -/
  head : Lean.Name
  arity : Nat
  /-- The position of its memory; the object or array it describes follows. -/
  memory : Nat
  /-- The facts a hypothesis gives with no further premise, each a path of projections. -/
  facts : List Lean.Name

/-- The evidence whose facts stepping reads: that an object forms, where a field lies in it, and
    what a load of a scalar field pushes, the last conjunct of its `facts`. Each is a fact of its
    own, so a step that checks an object rewrites with no load's proof. A `Holds` gives those of
    the `Owned` it carries. -/
def objectEvidence : List ObjectEvidence := [
  { head := `CIL.Safety.LiveObject, arity := 2, memory := 0, facts := [`formed] },
  { head := `CIL.Safety.WordField.Readable, arity := 4, memory := 2,
    facts := [`live.formed, `located, `facts.right.right] },
  { head := `CIL.Safety.WordField.Owned, arity := 4, memory := 2,
    facts := [`live.formed, `located, `facts.right.right] },
  { head := `CIL.Safety.WordField.Holds, arity := 5, memory := 2,
    facts := [`left.live.formed, `left.located, `left.facts.right.right] },
  { head := `CIL.Safety.ReferenceField.Readable, arity := 3, memory := 1,
    facts := [`live.formed, `located] },
  { head := `CIL.Safety.ReferenceField.Owned, arity := 3, memory := 1,
    facts := [`live.formed, `located] },
  { head := `CIL.Safety.ReferenceField.Holds, arity := 4, memory := 1,
    facts := [`left.live.formed, `left.located] },
  { head := `CIL.Safety.ArrayField.Readable, arity := 4, memory := 2,
    facts := [`live.formed, `located] },
  { head := `CIL.Safety.ArrayField.Owned, arity := 4, memory := 2,
    facts := [`live.formed, `located] },
  { head := `CIL.Safety.ArrayField.Holds, arity := 5, memory := 2,
    facts := [`left.live.formed, `left.located] },
  { head := `CIL.Safety.ReferenceArray.Live, arity := 4, memory := 0,
    facts := [`formed, `located] },
  { head := `CIL.Safety.ReferenceArray.Readable, arity := 5, memory := 0,
    facts := [`formed, `located] },
  { head := `CIL.Safety.ReferenceArray.Owned, arity := 5, memory := 0,
    facts := [`formed, `located] },
  { head := `CIL.Safety.ReferenceArray.Holds, arity := 6, memory := 0,
    facts := [`left.formed, `left.located] }]

/-- The object evidence `type` states: itself or, through conjunctions, its sides, each with the
    path that selects it from a proof of `type` and its statement. -/
partial def objectEvidenceIn (type : Lean.Expr) (path : Lean.Name := .anonymous) :
    Array (Lean.Name × ObjectEvidence × Lean.Expr) :=
  let type := type.consumeMData
  if let some #[left, right] := argumentsOf? type ``And 2 then
    objectEvidenceIn left (path ++ `left) ++
      objectEvidenceIn right (path ++ `right)
  else
    let stated := objectEvidence.find? fun evidence =>
      type.isAppOfArity evidence.head evidence.arity
    match stated with
    | some evidence => #[(path, evidence, type)]
    | none => #[]


open Lean Meta in
/-- For an equation `f memory ... = .ok result` with `f` among `loopCallerFacts`, the carrying
    lemma, the memory and the reference `form` of the result would state, when the result is a
    reference that forms: an `add` or `element` result, or a formed reference. -/
def loopCallerFact? (type : Expr) : MetaM (Option (Lean.Name × Expr × Option Expr)) := do
  let some (_, lhs, rhs) := type.consumeMData.eq? | return none
  let some head := lhs.getAppFn.constName? | return none
  let some (_, carry) := loopCallerFacts.find? (·.1 == head) | return none
  let memory? ← lhs.getAppArgs.findM? fun argument => do
    return (← instantiateMVars (← inferType argument)).isConstOf ``Memory
  let some memory := memory? | return none
  let rhs := rhs.consumeMData
  let result := if rhs.isAppOfArity ``Except.ok 3 then lastArgument? rhs else none
  let formed := if [``CIL.Safety.form, ``CIL.Safety.add, ``CIL.Safety.SpanView.element].contains
    head then result else none
  return some (carry, memory, formed)

open Lean Meta in
/-- For an equation, possibly quantified, whose left side has a head in `loopFactHeads`, or a
    conjunction of such equations: the free variables of its left and of its right sides. -/
partial def loopFactSides? (type : Expr) : MetaM (Option (Array FVarId × Array FVarId)) :=
  forallTelescope type fun bound body => do
    let outer (e : Expr) := (collectFVars {} e).fvarIds.filter fun id => !bound.contains (.fvar id)
    let body := body.consumeMData
    if let some #[left, right] := argumentsOf? body ``And 2 then
      let some (leftL, leftR) ← loopFactSides? left | return none
      let some (rightL, rightR) ← loopFactSides? right | return none
      return some (leftL ++ rightL, leftR ++ rightR)
    let some (_, lhs, rhs) := body.eq? | return none
    unless lhs.getAppFn.constName?.any loopFactHeads.contains do return none
    return some (outer lhs, outer rhs)

open Lean Meta in
/-- A case split's negative side, `a ≠ b` or `¬a = b` over data: it decides a branch the loop
    tactics reach, and as a rewrite to `False` it cannot loop. -/
def isCaseDisequality (type : Expr) : MetaM Bool := do
  let type := type.consumeMData
  if let some #[carrier, _, _] := argumentsOf? type ``Ne 3 then return !(← isProp carrier)
  let some #[negated] := argumentsOf? type ``Not 1 | return false
  let some (carrier, _, _) := negated.consumeMData.eq? | return false
  return !(← isProp carrier)

open Lean Meta in
/-- The memories the left sides of a `loopFactSides?` fact read: their arguments of type `Memory`
    that do not depend on its quantifiers. -/
partial def loopFactMemories (type : Expr) : MetaM (Array Expr) :=
  forallTelescope type fun bound body => do
    let body := body.consumeMData
    if let some #[left, right] := argumentsOf? body ``And 2 then
      return (← loopFactMemories left) ++ (← loopFactMemories right)
    let some (_, lhs, _) := body.eq? | return #[]
    lhs.getAppArgs.filterM fun argument => do
      if argument.hasAnyFVar (bound.contains <| .fvar ·) then return false
      return (← instantiateMVars (← inferType argument)).isConstOf ``Memory

open Lean Elab Tactic Meta in
/-- The declarations in scope with `cil_loop_unfold`, sorted by name: the loop states, entry
    frames and slot facts that `bind_cutpoint` and `bind_entry` generated for this proof. -/
def loopUnfoldNames : TacticM (Array Name) := do
  let some extension ← getSimpExtension? `cil_loop_unfold | return #[]
  let theorems ← extension.getTheorems
  let equations := theorems.toUnfoldThms.foldl (fun found _ names => found ++ names) #[]
  let mut names := theorems.toUnfold.fold (·.push ·) #[]
  names := theorems.toUnfoldThms.foldl (fun found name _ => found.push name) names
  names := theorems.lemmaNames.fold (init := names) fun found origin => match origin with
    | .decl name .. => if equations.contains name then found else found.push name
    | _ => found
  let kept := names.filter fun name => !theorems.erased.contains (.decl name)
  return kept.toList.eraseDups.toArray.qsort Name.lt

open Lean Elab Tactic Meta in
/-- The `cil_loop_unfold` declarations a goal can meet: each theorem, and each definition that
    `seed` names or that the value of an included definition names. -/
def reachableLoopUnfolds (seed : Array Lean.Name) : TacticM (Array Lean.Name) := do
  let registered ← loopUnfoldNames
  let mut included : Array Lean.Name := #[]
  let mut mentioned : NameSet := seed.foldl (·.insert ·) {}
  let mut changed := true
  while changed do
    changed := false
    for name in registered do
      if included.contains name then continue
      let info ← getConstInfo name
      unless (← isProp info.type) || mentioned.contains name do continue
      included := included.push name
      changed := true
      if let some value := info.value? then
        mentioned := value.getUsedConstants.foldl (·.insert ·) mentioned
  return registered.filter included.contains

open Lean in
/-- Reduce `ArgumentView.reference`/`ArgumentView.width` projections on a literal
    `ArgumentView.mk` so derived facts name the underlying reference and width directly. -/
partial def cleanArgumentViewRef (expression : Lean.Expr) : Lean.Expr :=
  Lean.Expr.replace (fun sub =>
    match sub.consumeMData with
    | .proj `CIL.Safety.ArgumentView 0 inner =>
      match argumentsOf? inner.consumeMData `CIL.Safety.ArgumentView.mk 2 with
      | some #[ref, _] => some (cleanArgumentViewRef ref)
      | _ => none
    | .proj `CIL.Safety.ArgumentView 1 inner =>
      match argumentsOf? inner.consumeMData `CIL.Safety.ArgumentView.mk 2 with
      | some #[_, width] => some (cleanArgumentViewRef width)
      | _ => none
    | e =>
      if let some #[inner] := argumentsOf? e `CIL.Safety.ArgumentView.reference 1 then
        match argumentsOf? inner.consumeMData `CIL.Safety.ArgumentView.mk 2 with
        | some #[ref, _] => some (cleanArgumentViewRef ref)
        | _ => none
      else if let some #[inner] := argumentsOf? e `CIL.Safety.ArgumentView.width 1 then
        match argumentsOf? inner.consumeMData `CIL.Safety.ArgumentView.mk 2 with
        | some #[_, width] => some (cleanArgumentViewRef width)
        | _ => none
      else none) expression

open Lean Elab Tactic Meta in
/-- Assert the proof `fact` elaborates to as a hygienic hypothesis named after `base`, returning
    it and its statement; nothing when it does not elaborate to a proof without metavariables or
    states one of `known`. -/
def assertLoopFact (base : Name) (fact : Term) (known : Array Expr) :
    TacticM (Option (Term × Expr)) := withMainContext do
  let saved ← saveState
  try
    let proof ← Term.withoutErrToSorry <| Term.elabTerm fact none
    Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    let rawType ← instantiateMVars (← inferType proof)
    let type := if base == `argumentForm then cleanArgumentViewRef rawType else rawType
    let proof := if type != rawType then
      mkApp2 (mkConst ``id [Level.zero]) type proof else proof
    if proof.hasMVar || type.hasMVar || !(← isProp type) || known.contains type then
      saved.restore
      return none
    let name ← mkFreshUserName base
    replaceMainGoal [(← addFact (← getMainGoal) name type proof).2]
    return some (mkIdent name, type)
  catch _ =>
    saved.restore
    return none

open Lean Meta in
/-- Whether code that `program` reaches through definitions in its own root namespace, or
    through methods and programs, reads a method argument; true when `program` is not a
    constant. -/
def readsArguments (program : Expr) : MetaM Bool := do
  let some root := program.getAppFn.constName? | return true
  let code (type : Expr) : Bool := type.isConstOf ``CIL.Method || type.isConstOf ``CIL.Program
  let mut pending := #[root]
  let mut seen : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some value := ((← getEnv).find? name).bind (·.value?) | continue
    for used in value.getUsedConstants do
      if used == ``CIL.Instruction.ldarg then return true
      if seen.contains used then continue
      let follow := used.getRoot == root.getRoot ||
        (((← getEnv).find? used).any fun info => code info.type)
      if follow then pending := pending.push used
  return false

/-- What a loop goal lets stepping read. -/
structure LoopGoalScope where
  /-- The terms whose variables stepping can meet. -/
  parts : Array Lean.Expr
  /-- The memories the goal's states hold, when every state reduces to a literal. -/
  memories : Option (Array Lean.Expr)
  /-- Whether the goal can be closed by returning from the method. -/
  returns : Bool

/-- Memories named by checked execution goals, including executions inside a postcondition.
    This keeps evidence for an unrelated memory out of straight-line stepping. -/
partial def executionMemories (expression : Lean.Expr) : Array Lean.Expr :=
  let expression := expression.consumeMData
  if expression.isAppOfArity ``run 8 || expression.isAppOfArity ``invoke 5 ||
      expression.isAppOfArity ``step 7 then (lastArgument? expression).toArray
  else match expression with
    | .app function argument => executionMemories function ++ executionMemories argument
    | .lam _ _ body _ | .forallE _ _ body _ => executionMemories body
    | .letE _ _ value body _ => executionMemories value ++ executionMemories body
    | _ => #[]

open Lean Meta in
/-- The scope of a loop goal: for `LoopReaches`, `LoopTerminates` or `LoopUnwinds`, its states,
    any postcondition or predicate of the unwound memory and, only when the program reads an
    argument, the arguments; for any other goal, all of it. -/
def loopGoalScope (target : Expr) : MetaM LoopGoalScope := do
  let arguments := target.getAppArgs
  let (states, post) :=
    if let some #[_, _, _, source, reached] := argumentsOf? target `CIL.Safety.LoopReaches 5 then
      (#[source, reached], #[])
    else if let some #[_, _, _, post, source] :=
        argumentsOf? target `CIL.Safety.LoopTerminates 5 then
      (#[source], #[post])
    else if let some #[_, _, _, _, after, source] :=
        argumentsOf? target `CIL.Safety.LoopUnwinds 6 then
      (#[source], #[after])
    else (#[], #[])
  if states.isEmpty then
    let memories := executionMemories target
    let memories := if memories.isEmpty then none else some memories
    return { parts := #[target], memories, returns := true }
  -- Non-empty `states` means `target` is one of the loop goals above, whose first three
  -- arguments are the program, the method and its arguments.
  let some program := arguments[0]?
    | throwError "loopGoalScope: expected a loop goal, but found{indentExpr target}"
  let some methodArguments := arguments[2]?
    | throwError "loopGoalScope: expected a loop goal, but found{indentExpr target}"
  let read := if ← readsArguments program then #[methodArguments] else #[]
  let parts := states ++ post ++ read
  let returns := !post.isEmpty
  let mut memories := #[]
  for state in states do
    let state ← whnf state
    let some #[_, _, _, memory] := argumentsOf? state `CIL.Safety.LoopState.mk 4
      | return { parts, memories := none, returns }
    memories := memories.push (← whnfR memory)
  return { parts, memories := some memories, returns }

/-- Whether `type` is a `LoopFrame` whose footprint is empty, so the caller's memory is kept. -/
def confinedToNone (type : Lean.Expr) : Bool :=
  type.isAppOfArity `CIL.Safety.LoopFrame 6 &&
    (argument? type 0).any (·.isAppOfArity ``List.nil 1)

open Lean Meta in
/-- The entries of `list` up to reduction with their positions, reading cons cells until one is
    not. -/
def listEntries (list : Lean.Expr) (index : Nat := 0) :
    MetaM (Array (Nat × Lean.Expr)) := do
  let mut remaining := list
  let mut position := index
  let mut entries := #[]
  repeat
    let cell ← whnf remaining
    let some #[_, head, tail] := argumentsOf? cell ``List.cons 3 | return entries
    entries := entries.push (position, head)
    remaining := tail
    position := position + 1

open Lean Meta in
/-- The positions of the `some` entries of `list` up to reduction, reading cons cells until one is
    not: the locals a `knownLocals` list remembers. -/
def rememberedIndices (list : Lean.Expr) (index : Nat := 0) : MetaM (Array Nat) := do
  let entries ← listEntries list index
  let mut positions := #[]
  -- Head reductions follow the complete spine traversal, from last to first.
  for (position, head) in entries.reverse do
    if (← whnf head).isAppOfArity ``Option.some 2 then
      positions := positions.push position
  return positions.reverse

open Lean Elab Tactic Meta in
/-- Return `false` only when `target` is a concrete `run`/`invoke` goal whose method body is a
    closed `CIL.Method.mk` with a literal instruction list that can no longer reach any
    `CIL.Instruction.ldfld` from the current `pc`. In that case `ValidCall.input_word_step` /
    `input_word_step_after_below` (which match only `.ldfld`) can never fire. -/
private def goalMethodMayHaveLdfld (target : Expr) (facts : Array Term) : TacticM Bool := do
  let exec? := target.find? fun expr =>
    expr.isAppOfArity `CIL.Safety.run 8 || expr.isAppOfArity `CIL.Safety.invoke 5
  let some exec := exec? | return true
  let args := exec.getAppArgs
  let program := args[0]!
  let methodIdx := args[2]!
  let currentPc : Nat ← if exec.isAppOfArity `CIL.Safety.run 8 then
      pure ((← getNatValue? (← whnfR args[3]!)).getD 0)
    else pure 0
  let some methodIndex ← getNatValue? (← whnfR methodIdx) | return true
  let body? : Option Expr ← do
    let mut remaining := program.consumeMData
    let mut located : Option Expr := none
    for index in [:methodIndex + 1] do
      if !remaining.isAppOfArity ``List.cons 3 then
        remaining := (← whnf remaining).consumeMData
      if let some #[_, head, tail] := argumentsOf? remaining ``List.cons 3 then
        if index == methodIndex then located := some head
        else remaining := tail.consumeMData
      else break
    if located.isSome then pure located
    else
      let lctx ← getLCtx
      let lookup ← mkAppM ``GetElem?.getElem? #[program, methodIdx]
      let mut found : Option Expr := none
      for fact in facts do
        if !fact.raw.isIdent then continue
        let some decl := lctx.findFromUserName? fact.raw.getId | continue
        if let some (_, lhs, rhs) := (← instantiateMVars decl.type).consumeMData.eq? then
          if ← withNewMCtxDepth (isDefEq lhs lookup) then
            if let some #[_, entry] := argumentsOf? (← whnfR rhs) ``Option.some 2 then
              found := some entry; break
      pure found
  let some body := body? | return true
  let bodyReduced := (← whnf body).consumeMData
  unless bodyReduced.isAppOf ``CIL.Method.mk && bodyReduced.getAppNumArgs > 1 do return true
  let env ← getEnv
  let mut code := bodyReduced.getAppArgs[1]!.consumeMData
  let mut pc : Nat := 0
  let mut hasLdfldBefore := false
  let mut canReachBefore := false
  let branchTargetOp (op : Name) : Bool :=
    op == ``CIL.Instruction.br || op == ``CIL.Instruction.brfalse ||
    op == ``CIL.Instruction.brtrue || op == ``CIL.Instruction.beq ||
    op == ``CIL.Instruction.bne_un || op == ``CIL.Instruction.bge ||
    op == ``CIL.Instruction.bge_un || op == ``CIL.Instruction.bgt ||
    op == ``CIL.Instruction.bgt_un || op == ``CIL.Instruction.ble ||
    op == ``CIL.Instruction.ble_un || op == ``CIL.Instruction.blt ||
    op == ``CIL.Instruction.blt_un || op == ``CIL.Instruction.leave
  while true do
    if !code.isAppOfArity ``List.cons 3 && !code.isAppOfArity ``List.nil 1 then
      code := (← whnf code).consumeMData
    if let some #[_, head, tail] := argumentsOf? code ``List.cons 3 then
      let headOp := (← whnfR head).consumeMData
      let some constName := headOp.getAppFn.constName? | return true
      if !env.isConstructor constName then return true
      if constName == ``CIL.Instruction.ldfld then
        if pc ≥ currentPc then return true
        hasLdfldBefore := true
      else if pc ≥ currentPc && hasLdfldBefore && !canReachBefore then
        if branchTargetOp constName then
          match headOp.getAppArgs[0]? with
          | some targetExpr =>
            match ← getNatValue? (← whnfR targetExpr) with
            | some targetPc => if targetPc < currentPc then canReachBefore := true
            | none => canReachBefore := true
          | none => canReachBefore := true
        else if constName == ``CIL.Instruction.switch ||
            constName == ``CIL.Instruction.endfinally then
          canReachBefore := true
      pc := pc + 1
      code := tail.consumeMData
    else if code.isAppOfArity ``List.nil 1 then
      return hasLdfldBefore && canReachBefore
    else
      return true
  return true

open Lean Elab Tactic Meta in
/-- Checked argument facts with their source views, shared by entry gathering and write
    continuations. The caller retains memory and reachability filtering. -/
def validCallArgumentFacts (call : Term) (type : Expr) (includeWordSteps : Bool := true) :
    TacticM (Array (Name × Term × Expr)) := do
  let some #[_, inputs, outputs] := argumentsOf? type `CIL.Safety.ValidCall 3 | return #[]
  let mut facts := #[]
  for (position, view) in ← listEntries inputs do
    let viewTerm ← Term.exprToSyntax (← withTransparency .default <| whnf view)
    let member ← `(List.mem_of_getElem? (i := $(quote position)) rfl)
    facts := facts.push (`argumentForm,
      Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.input_formed) #[call, viewTerm, member], view)
    if includeWordSteps then
      facts := facts.push (`argumentRead,
        Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.input_word_step) #[call, viewTerm, member],
        view)
  for (position, view) in ← listEntries outputs do
    let viewTerm ← Term.exprToSyntax (← withTransparency .default <| whnf view)
    let member ← `(List.mem_of_getElem? (i := $(quote position)) rfl)
    facts := facts.push (`argumentForm,
      Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.output_formed) #[call, viewTerm, member], view)
  return facts

open Lean Meta in
/-- The layout and field values of a remembered struct, `some (.aggregate (layout.encode
    values))`, reading the entry only through reducible definitions. -/
def encodedStruct? (entry : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let entry ← whnfR (← instantiateMVars entry)
  let some #[_, value] := argumentsOf? entry ``Option.some 2 | return none
  let value ← whnfR value
  let some #[encoded] := argumentsOf? value ``CIL.Value.aggregate 1 | return none
  let bytes := encoded.headBeta.consumeMData
  let some #[layout, values] := argumentsOf? bytes `CIL.AggregateLayout.encode 2 | return none
  return some (layout, values)

open Lean Elab Meta in
/-- A proof of `layout.Valid`: the extraction's `<layout>_valid` theorem when `layout` is a
    constant that has one, else a kernel decision. -/
def layoutValidity (layout : Lean.Expr) : MetaM Term := do
  if let some name := layout.constName? then
    let theoremName := name.appendAfter "_valid"
    if let some info := (← getEnv).find? theoremName then
      if ← isDefEq info.type (mkApp (mkConst `CIL.AggregateLayout.Valid) layout) then
        return mkCIdent theoremName
  `(by decide +kernel)

open Lean Meta in
/-- Whether `type` mentions `numericOfWidth` at a literal width, which unfolds to one value. -/
def loadsAtLiteralWidth (type : Expr) : Bool :=
  (type.find? fun e => e.isAppOfArity `CIL.Safety.numericOfWidth 2 &&
    (argument? e 0).any fun width => (width.nat? <|> width.rawNatLit?).isSome).isSome

/-- Facts used by loop stepping: `core` applies at every instruction, while the other groups
    apply to specific instructions. Each step's simp set includes only applicable facts. -/
structure LoopFacts where
  /-- The explicit facts, unfolds and gathered facts for every instruction. -/
  core : Array Lean.Syntax.Term
  /-- Each byte home's `form` with `localAddress`, which only taking a local's address reads;
      derived facts are proof terms, asserted by `assertLoopFacts` when first read. -/
  addresses : Array Lean.Syntax.Term := #[]
  /-- The field reads of remembered structs, used by `ldfld`, as proof terms. -/
  fields : Array Lean.Syntax.Term := #[]
  /-- The negative sides of case splits, which only instructions testing or computing on data
      read. -/
  cases : Array Lean.Syntax.Term := #[]
  /-- The `form`, `add`, element and slice facts a frame carries from its caller, the `form` of
      each reference they or an `access` check give, and the facts of a span only a step
      produces, which only instructions using references or spans read, as proof terms. -/
  references : Array Lean.Syntax.Term := #[]
  /-- The statements of the explicit and gathered facts, which no group asserts again. -/
  known : Array Lean.Expr := #[]

/-- Every fact, for a tactic that does not step instruction by instruction. -/
def LoopFacts.all (facts : LoopFacts) : Array Lean.Syntax.Term :=
  facts.core ++ facts.addresses ++ facts.fields ++ facts.cases ++ facts.references

open Lean in
/-- Return every field name of non-CIL structure `structName` whose projection returns one of
    `targetHeads`, inspected purely from the environment without elaboration. -/
def findStructFieldsByHeads (env : Environment) (structName : Name) (targetHeads : Array Name) :
    Array Name :=
  if structName.getRoot == `CIL || structName == ``Eq || structName == ``And then #[]
  else match getStructureInfo? env structName with
    | none => #[]
    | some info =>
      info.fieldNames.filter fun fieldName =>
        match env.find? (structName ++ fieldName) with
        | some cinfo =>
          let rec body : Expr → Expr
            | .forallE _ _ b _ => body b
            | .mdata _ e => body e
            | e => e
          match (body cinfo.type).getAppFn.constName? with
          | some head => targetHeads.contains head
          | none => false
        | none => false

open Lean in
/-- Return the first field name of non-CIL structure `structName` whose projection returns
    `targetHead`, inspected purely from the environment without elaboration. -/
def findStructFieldByHead? (env : Environment) (structName targetHead : Name) : Option Name :=
  if structName.getRoot == `CIL || structName == ``Eq || structName == ``And ||
      structName == ``LE.le || structName == ``LT.lt then none
  else match getStructureInfo? env structName with
    | none => none
    | some info =>
      info.fieldNames.find? fun fieldName =>
        match env.find? (structName ++ fieldName) with
        | some cinfo =>
          let rec body : Expr → Expr
            | .forallE _ _ b _ => body b
            | .mdata _ e => body e
            | e => e
          (body cinfo.type).getAppFn.isConstOf targetHead
        | none => false

open Lean Meta in
/-- Return all field names of non-CIL structure `structName` whose projection returns an equality
    whose left-hand side has head `lhsHead` (such as `enterFrame` on an entry bundle without an
    `EntryMemory` field). -/
def findStructFieldsByEqLhsHead (env : Environment) (structName lhsHead : Name) : Array Name :=
  if structName.getRoot == `CIL || structName == ``Eq || structName == ``And ||
      structName == ``LE.le || structName == ``LT.lt then #[]
  else match getStructureInfo? env structName with
    | none => #[]
    | some info =>
      info.fieldNames.filter fun fieldName =>
        match env.find? (structName ++ fieldName) with
        | some cinfo =>
          let rec body : Expr → Expr
            | .forallE _ _ b _ => body b
            | .mdata _ e => body e
            | e => e
          match (body cinfo.type).eq? with
          | some (_, lhs, _) => lhs.consumeMData.getAppFn.isConstOf lhsHead
          | none => false
        | none => false

open Lean Meta in
/-- Reduce an `ArgumentView` expression (such as `wordView r`) to its `ArgumentView.mk` form,
    returning `(viewW, reference, width)` when it exposes a literal constructor. -/
def normalizeArgumentView? (view : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let viewC := view.consumeMData
  let viewW ← if viewC.isAppOfArity `CIL.Safety.ArgumentView.mk 2 then pure viewC
    else pure (← withTransparency .default (whnf viewC)).consumeMData
  let some #[viewed, widthExpr] := argumentsOf? viewW `CIL.Safety.ArgumentView.mk 2 | return none
  return some (viewW, viewed.consumeMData, widthExpr.consumeMData)

open Lean Meta in
/-- Build a kernel proof of `viewW ∈ viewsExpr` at index `pos`, supporting `List.map` wrappers
    such as `List.map wordView [...]` where `viewsExpr[pos]?` reduces definitionally to
    `some viewW`. -/
def mkViewMemProof (viewsExpr viewW : Expr) (pos : Nat) : MetaM (Option Expr) := do
  let some viewTy ← try pure (some (← inferType viewW)) catch _ => pure none | return none
  try
    let getElem ← mkAppM ``GetElem?.getElem? #[viewsExpr, mkNatLit pos]
    let someView ← mkAppOptM ``Option.some #[some viewTy, some viewW]
    unless ← withNewMCtxDepth (isDefEq getElem someView) do return none
    let eqTy ← mkEq getElem someView
    let eqProof := mkApp2 (mkConst ``id [Level.zero]) eqTy (← mkEqRefl someView)
    let memProof ← mkAppOptM ``List.mem_of_getElem?
      #[some viewTy, some viewsExpr, some (mkNatLit pos), some viewW, some eqProof]
    return some memProof
  catch _ => return none

open Lean in
/-- Memoized worker for `propTypeMayHaveHead`: tracks visited `(expr, fuel)` pairs so shared
    `And` DAGs scan in linear time, and beta-reduces wrapper definitions against their applied
    arguments before scanning their bodies. -/
private partial def propTypeMayHaveHeadMemo (env : Environment) (targetHeads : Array Name) :
    Expr → Nat → StateM (Std.HashSet (Expr × Nat)) Bool := fun type fuel => do
  let clean := type.consumeMData
  let key := (clean, fuel)
  if (← get).contains key then return false
  modify (·.insert key)
  match clean.getAppFn.constName? with
  | none => return false
  | some head =>
    if targetHeads.contains head then return true
    else if head == ``And && clean.getAppNumArgs == 2 then
      let lhs := clean.getAppArgs[0]!
      let rhs := clean.getAppArgs[1]!
      if ← propTypeMayHaveHeadMemo env targetHeads lhs fuel then return true
      if lhs == rhs then return false
      propTypeMayHaveHeadMemo env targetHeads rhs fuel
    else if head == ``Eq && clean.getAppNumArgs == 3 then
      return match clean.getAppArgs[1]!.consumeMData.getAppFn.constName? with
        | some lhsHead => targetHeads.contains lhsHead
        | none => false
    else if head.getRoot == `CIL || head == ``LE.le || head == ``LT.lt then
      return false
    else if !(findStructFieldsByHeads env head targetHeads).isEmpty then
      return true
    else if fuel == 0 then
      return false
    else
      match env.find? head with
      | some (.defnInfo info) =>
        let applied := info.value.beta clean.getAppArgs
        let rec body : Expr → Expr
          | .lam _ _ b _ => body b
          | .mdata _ e => body e
          | e => e
        propTypeMayHaveHeadMemo env targetHeads (body applied) (fuel - 1)
      | _ => return false

open Lean in
/-- Pure environment check for whether `type` (directly, through `And`, through a consumer
    structure's fields, or through a non-CIL `Prop` definition such as `CallingConditions` or
    `Bundle p q`) mentions any head in `targetHeads` (including on the LHS of an equality for
    `access`). Memoizes `(expr, fuel)` on recursive walks so shared `And` DAGs stay linear. -/
def propTypeMayHaveHead (env : Environment) (type : Expr) (targetHeads : Array Name)
    (fuel : Nat := 3) : Bool :=
  let clean := type.consumeMData
  match clean.getAppFn.constName? with
  | none => false
  | some head =>
    if targetHeads.contains head then true
    else if head == ``Eq && clean.getAppNumArgs == 3 then
      match clean.getAppArgs[1]!.consumeMData.getAppFn.constName? with
      | some lhsHead => targetHeads.contains lhsHead
      | none => false
    else if head.getRoot == `CIL || head == ``LE.le || head == ``LT.lt then
      false
    else if head == ``And && clean.getAppNumArgs == 2 then
      (propTypeMayHaveHeadMemo env targetHeads clean fuel).run' {}
    else if !(findStructFieldsByHeads env head targetHeads).isEmpty then
      true
    else if fuel == 0 then
      false
    else
      match env.find? head with
      | some (.defnInfo info) =>
        let applied := info.value.beta clean.getAppArgs
        let rec body : Expr → Expr
          | .lam _ _ b _ => body b
          | .mdata _ e => body e
          | e => e
        (propTypeMayHaveHeadMemo env targetHeads (body applied) (fuel - 1)).run' {}
      | _ => false

open Lean Meta in
/-- Extract every sub-proof from `proof : type` whose type has a head (or equality LHS head) in
    `targetHeads`, traversing `And`, consumer structures, and non-CIL `Prop` definitions such as
    `CallingConditions`. Gated by `propTypeMayHaveHead` so unrelated hypotheses cost O(1), and
    tracks visited `(expr, fuel)` pairs so shared `And` DAGs yield each proposition once. -/
partial def extractByHeadFromProof (proof type : Expr) (targetHeads : Array Name)
    (fuel : Nat := 3) : MetaM (Array (Name × Expr × Expr)) := do
  unless propTypeMayHaveHead (← getEnv) type targetHeads fuel do return #[]
  go proof type fuel |>.run' {}
where
  go (proof type : Expr) (fuel : Nat) :
      StateRefT (Std.HashSet (Expr × Nat)) MetaM (Array (Name × Expr × Expr)) := do
    let clean := type.consumeMData
    let key := (clean, fuel)
    if (← get).contains key then return #[]
    modify (·.insert key)
    let env ← getEnv
    unless propTypeMayHaveHead env clean targetHeads fuel do return #[]
    let some head := clean.getAppFn.constName? | return #[]
    if targetHeads.contains head then
      return #[(head, proof, clean)]
    if head == ``Eq && clean.getAppNumArgs == 3 then
      if let some lhsHead := clean.getAppArgs[1]!.consumeMData.getAppFn.constName? then
        if targetHeads.contains lhsHead then
          return #[(lhsHead, proof, clean)]
      return #[]
    if head == ``And && clean.getAppNumArgs == 2 then
      let lhs := clean.getAppArgs[0]!
      let rhs := clean.getAppArgs[1]!
      let mut out : Array (Name × Expr × Expr) := #[]
      if !(← get).contains (lhs.consumeMData, fuel) &&
          propTypeMayHaveHead env lhs targetHeads fuel then
        let leftP := mkApp3 (mkConst ``And.left) lhs rhs proof
        out := out ++ (← go leftP lhs fuel)
      if lhs != rhs && !(← get).contains (rhs.consumeMData, fuel) &&
          propTypeMayHaveHead env rhs targetHeads fuel then
        let rightP := mkApp3 (mkConst ``And.right) lhs rhs proof
        out := out ++ (← go rightP rhs fuel)
      return out
    if head.getRoot == `CIL || head == ``LE.le || head == ``LT.lt then
      return #[]
    let structFields := findStructFieldsByHeads env head targetHeads
    if !structFields.isEmpty then
      let mut out : Array (Name × Expr × Expr) := #[]
      for fieldName in structFields do
        try
          let proj ← mkProjection proof fieldName
          let pType := (← instantiateMVars (← inferType proj)).consumeMData
          out := out ++ (← go proj pType fuel)
        catch _ => pure ()
      return out
    if fuel > 0 then
      if let some (.defnInfo _) := env.find? head then
        if let some unfolded ← unfoldDefinition? clean then
          let unfolded := unfolded.headBeta.consumeMData
          let typedProof := mkApp2 (mkConst ``id [Level.zero]) unfolded proof
          return ← go typedProof unfolded (fuel - 1)
    return #[]

/-- Universal quantification over an empty list holds vacuously. -/
theorem forall_mem_nil {α : Type _} {p : α → Prop} : ∀ x ∈ ([] : List α), p x :=
  fun _ h => nomatch h

/-- Universal quantification over a cons list splits into head and tail obligations. -/
theorem forall_mem_cons {α : Type _} {p : α → Prop} {a : α} {l : List α}
    (head : p a) (tail : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x := by
  intro x member
  rcases List.mem_cons.mp member with rfl | rest
  · exact head
  · exact tail x rest

#print axioms forall_mem_nil
#print axioms forall_mem_cons

open Lean Meta in
/-- Peel explicit cons cells from a list expression, unfolding consumer list `def`s, `++`,
    `List.map`, and `MethodContract.footprint` up to a small depth. Returns
    `(prefixElements, tail?)` where `tail?` is `none` for a closed concrete list. -/
partial def peelListPrefix (e : Expr) (fuel : Nat := 16) :
    MetaM (Array Expr × Option Expr) := do
  let mut cur := e.consumeMData
  let mut acc : Array Expr := #[]
  while true do
    if cur.isAppOf ``List.nil then return (acc, none)
    if let some #[_, hd, tl] := argumentsOf? cur ``List.cons 3 then
      acc := acc.push hd
      cur := tl.consumeMData
    else break
  if fuel == 0 then return (acc, some cur)
  let curR := (← withTransparency .reducible (whnf cur)).consumeMData
  if curR.isAppOf ``List.nil then return (acc, none)
  if let some #[_, hd, tl] := argumentsOf? curR ``List.cons 3 then
    let (rest, tail?) ← peelListPrefix tl (fuel - 1)
    return (acc.push hd ++ rest, tail?)
  if let some #[_, _, _, _, xs, ys] := argumentsOf? curR ``HAppend.hAppend 6 then
    let (p1, t1?) ← peelListPrefix xs (fuel - 1)
    if t1?.isNone then
      let (p2, t2?) ← peelListPrefix ys (fuel - 1)
      return (acc ++ p1 ++ p2, t2?)
    return (acc, some curR)
  if let some #[_, xs, ys] := argumentsOf? curR ``List.append 3 then
    let (p1, t1?) ← peelListPrefix xs (fuel - 1)
    if t1?.isNone then
      let (p2, t2?) ← peelListPrefix ys (fuel - 1)
      return (acc ++ p1 ++ p2, t2?)
    return (acc, some curR)
  if let some #[_, _, f, xs] := argumentsOf? curR ``List.map 4 then
    let (p1, t1?) ← peelListPrefix xs (fuel - 1)
    if t1?.isNone then
      return (acc ++ p1.map fun x => (mkApp f x).headBeta, none)
    return (acc, some curR)
  if let .const nm _ := curR.getAppFn then
    if nm.getRoot != `CIL || nm == `CIL.Safety.MethodContract.footprint then
      if let some u ← unfoldDefinition? curR then
        let u := u.headBeta.consumeMData
        if u != curR then
          let (rest, tail?) ← peelListPrefix u (fuel - 1)
          return (acc ++ rest, tail?)
  return (acc, some curR)

open Lean Meta in
/-- Build a closed cons-list `Expr` of element type `elemTy` from `items` and optional `tail?`. -/
def mkListExpr (elemTy : Expr) (items : Array Expr) (tail? : Option Expr := none) : Expr :=
  let init := tail?.getD (mkApp (mkConst ``List.nil [Level.zero]) elemTy)
  items.foldr (init := init) fun hd tl =>
    mkApp3 (mkConst ``List.cons [Level.zero]) elemTy hd tl

open Lean Meta in
/-- Build a kernel proof of `elem ∈ listExpr` at position `pos` without tactic elaboration. -/
partial def mkListMemProof (elemTy listExpr : Expr) (pos : Nat) : MetaM (Option Expr) := do
  let (items, tail?) ← peelListPrefix listExpr
  unless pos < items.size do return none
  let mut curTail := mkListExpr elemTy (items.extract (pos + 1) items.size) tail?
  let mut curProof ← mkAppOptM ``List.mem_cons_self
    #[some elemTy, some items[pos]!, some curTail]
  curTail := mkApp3 (mkConst ``List.cons [Level.zero]) elemTy items[pos]! curTail
  for rev in [:pos] do
    let i := pos - 1 - rev
    curProof ← mkAppM ``List.mem_cons_of_mem #[items[i]!, curProof]
    curTail := mkApp3 (mkConst ``List.cons [Level.zero]) elemTy items[i]! curTail
  return some curProof

open Lean Meta in
/-- Build a kernel proof of `∀ x ∈ listExpr, pred x` from per-element witnesses (and optional
    proof for an abstract tail), with zero tactic elaboration. -/
def mkForallListMem (elemTy pred : Expr) (items witnesses : Array Expr)
    (tail? : Option (Expr × Expr) := none) : MetaM Expr := do
  let (initList, initProof) := match tail? with
    | some (tExpr, tProof) => (tExpr, tProof)
    | none =>
      (mkApp (mkConst ``List.nil [Level.zero]) elemTy,
        mkApp2 (mkConst ``CIL.Safety.forall_mem_nil [Level.zero]) elemTy pred)
  let mut accList := initList
  let mut accProof := initProof
  for revIdx in [:items.size] do
    let i := items.size - 1 - revIdx
    let a := items[i]!
    let w := witnesses[i]!
    accProof := mkApp6 (mkConst ``CIL.Safety.forall_mem_cons [Level.zero])
      elemTy pred a accList w accProof
    accList := mkApp3 (mkConst ``List.cons [Level.zero]) elemTy a accList
  return accProof

open Lean Meta in
/-- Unpack a `List.Pairwise` or `List.Nodup` hypothesis over a concrete list (up to 16 elements)
    into pairwise `(proof, type)` relation facts without tactic elaboration. -/
def unpackPairwiseExprs (proof dt : Expr) : MetaM (Array (Expr × Expr)) := do
  let pairwiseArgs? : Option (Expr × Expr × Expr × Expr) :=
    if let some #[elemTy, rel, xs] := argumentsOf? dt ``List.Pairwise 3 then
      some (elemTy, rel, xs, proof)
    else if let some #[elemTy, xs] := argumentsOf? dt ``List.Nodup 2 then
      let neRel := Expr.lam `a elemTy
        (Expr.lam `b elemTy
          (mkApp3 (mkConst ``Ne [Level.succ Level.zero]) elemTy (mkBVar 1) (mkBVar 0))
          .default) .default
      let pwTy := mkApp3 (mkConst ``List.Pairwise [Level.zero]) elemTy neRel xs
      some (elemTy, neRel, xs, mkApp2 (mkConst ``id [Level.zero]) pwTy proof)
    else none
  let some (elemTy, rel, xs, pwRoot) := pairwiseArgs? | return #[]
  let (items, tail?) ← peelListPrefix xs
  unless tail?.isNone && items.size ≥ 2 && items.size ≤ 16 do return #[]
  let mut out : Array (Expr × Expr) := #[]
  let mut curList := mkListExpr elemTy items none
  let mut curItems := items
  let pwTyInit := mkApp3 (mkConst ``List.Pairwise [Level.zero]) elemTy rel curList
  let mut curPw := mkApp2 (mkConst ``id [Level.zero]) pwTyInit pwRoot
  for _ in [:items.size - 1] do
    let hd := curItems[0]!
    let tlItems := curItems[1:].toArray
    let tlList := mkListExpr elemTy tlItems none
    try
      let consPair ← mkAppM ``Iff.mp
        #[← mkAppOptM ``List.pairwise_cons #[some elemTy, some rel, some hd, some tlList], curPw]
      let allHd ← mkAppM ``And.left #[consPair]
      let restPw ← mkAppM ``And.right #[consPair]
      for j in [:tlItems.size] do
        if let some memPrf ← mkListMemProof elemTy tlList j then
          let y := tlItems[j]!
          let rawPair := mkApp2 allHd y memPrf
          let pairTy := (mkApp2 rel hd y).headBeta.consumeMData
          let typedPair := mkApp2 (mkConst ``id [Level.zero]) pairTy rawPair
          out := out.push (typedPair, pairTy)
      curPw := restPw
      curList := tlList
      curItems := tlItems
    catch _ => break
  return out

open Lean in
/-- Registry of `@[cil_input_below]` transport lemmas indexed by the head constant of their
    left-hand side (`f ... after = f ... before` from `MemoryBelow watermark before after`), used
    to transport callee postconditions from entered memory back to caller memory. -/
initialize inputBelowLemmas :
    SimplePersistentEnvExtension (Name × Name) (Std.HashMap Name (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun map (head, decl) =>
      let existing := map.getD head #[]
      if existing.contains decl then map else map.insert head (existing.push decl)
    addImportedFn := fun modules =>
      modules.foldl (fun acc entries =>
        entries.foldl (fun map (head, decl) =>
          let existing := map.getD head #[]
          if existing.contains decl then map else map.insert head (existing.push decl)) acc) {} }

open Lean Meta in
/-- Marks an equality theorem `f ... after = f ... before` (from `MemoryBelow watermark before
    after` and allocation bounds) for automatic post-call input transport back to caller memory. -/
initialize registerBuiltinAttribute {
  name := `cil_input_below
  descr := "Register a MemoryBelow input-value transport lemma for post-call rewriting"
  add := fun declName _ kind => do
    unless kind == .global do
      throwError "@[cil_input_below] must be a global attribute"
    let env ← getEnv
    let some cinfo := env.find? declName | throwError "Unknown declaration {declName}"
    let rec concl : Expr → Expr
      | .forallE _ _ body _ => concl body
      | .mdata _ e => concl e
      | e => e
    let body := concl cinfo.type
    let some (_, lhs, _) := body.eq?
      | throwError "@[cil_input_below] expects an equality theorem `f ... after = f ... before`"
    let some head := lhs.consumeMData.getAppFn.constName?
      | throwError "@[cil_input_below] expects a constant-headed left-hand side"
    setEnv (inputBelowLemmas.addEntry env (head, declName))
}

open Lean in
/-- `MData` key tagging `have`-bound `Prop` aliases created by `exposeWalkTailNames` so scanners
    and alias refreshes recognize them without reverting `let` proof bodies under `generalize`. -/
def walkTailAliasTag : Name := `cilWalkTailAlias

open Lean in
/-- `MData` key recording the source `CallResult` local-declaration index on a `lastCall` alias. -/
def walkTailCallIdxTag : Name := `cilWalkTailCallIdx

open Lean in
/-- Whether `decl` is a walk-tail alias exposed by `exposeWalkTailNames` so scanners and alias
    refreshes recognize generated aliases without colliding with user `let` or `have` bindings. -/
def isWalkTailAlias (decl : LocalDecl) : Bool :=
  match decl.type with
  | .mdata kv _ => kv.getBool walkTailAliasTag false
  | _ => false

open Lean in
/-- Extract the source `CallResult` local-context index recorded on a `lastCall` walk-tail alias,
    if present. -/
def walkTailCallIdx? (decl : LocalDecl) : Option Nat :=
  match decl.type with
  | .mdata kv _ =>
    match kv.find walkTailCallIdxTag with
    | some (.ofNat n) => some n
    | _ => none
  | _ => none

open Lean in
/-- `memory` followed by each memory it entered an activation from, innermost last. -/
partial def enteredFrom (memory : Expr) (found : Array Expr := #[]) : Array Expr :=
  let found := found.push memory.consumeMData
  match argumentsOf? memory.consumeMData ``CIL.Safety.Memory.enterActivation 1 with
  | some #[inner] => enteredFrom inner found
  | _ => found

open Lean in
/-- `memory` without its outer `Memory.enterActivation` applications, and how many it had. -/
def peelActivations (memory : Expr) : Expr × Nat := Id.run do
  let mut base := memory.consumeMData
  let mut layers := 0
  while base.isAppOfArity ``CIL.Safety.Memory.enterActivation 1 do
    base := base.appArg!.consumeMData
    layers := layers + 1
  return (base, layers)

open Lean Meta in
/-- Whether two memories provably differ without unfolding either: one enters more activations
    over the same base, so its next identity is larger, or one is a variable without a value that
    the other neither mentions nor can unfold into through a metavariable or let-bound variable.
    Comparing such a pair by `isDefEq` would only unfold the other side to fail. -/
def memoriesApart (a b : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  let unbound (free : FVarId) := (lctx.find? free).any (!·.isLet)
  -- A walk compares its fresh memory variable with the variables from earlier calls.
  if let (.fvar left, .fvar right) := (a, b) then
    return left != right && unbound left && unbound right
  let (aBase, aLayers) := peelActivations a
  let (bBase, bLayers) := peelActivations b
  if aLayers != bLayers && aBase == bBase then return true
  let apart (memory other : Expr) :=
    memory.isFVar && unbound memory.fvarId! && !other.hasMVar &&
      !other.containsFVar memory.fvarId! &&
      !other.hasAnyFVar fun free => (lctx.find? free).any (·.isLet)
  return apart a b || apart b a

open Lean Meta in
/-- Whether `a` and `b` can be the same memory: `true` on syntactic equality, `false` on
    memories `memoriesApart` separates, and `isDefEq` otherwise. Unifying two distinct memories
    unfolds the reads, writes and activations that build them, at a cost that grows with every
    memory a walk has passed. -/
def exprMemEq (a b : Expr) : MetaM Bool := do
  if a == b then return true
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then return true
  if ← memoriesApart a b then return false
  withNewMCtxDepth (isDefEq a b)

open Lean Elab Tactic Meta in
/-- `facts`, followed by the facts a loop proof's context determines, each at most once:
    * the declarations in scope with `cil_loop_unfold` that `reachableLoopUnfolds` finds from
      the goal and the facts;
    * hypotheses `loopFactSides?` recognizes;
    * for `span : CheckedSpan`, `span.facts`, `span.length_nil` or `span.length_cons` when its
      values are `[]` or a cons, and `span.valid_within wellFormed frame` for each
      `frame : LoopFrame` from its memory with that memory's `wellFormed` in context; the same for
      `span : WritableSpan` when its count is `0` or a successor;
    * for a formed reference, `Unsafe.Add` result, or span validity, element or slice equation at
      the caller memory of a `frame : LoopFrame` with that memory's `wellFormed` in context, the
      equation at the frame's memory (`LoopFrame.caller_form` and its kind), and for an `add`
      result or an `access` check, the `form` of the reference it gives; these, and the facts of
      a span only a kept equation produces, are read only by instructions that use a reference
      or span (`loopReadsReferences`);
    * for a hypothesis stating an entry of `objectEvidence`, or a conjunction with one, each
      fact the entry lists, such as `live.formed` and a scalar field's load, when the goal
      reaches the object; with `evidenceOnly`, as outside a loop, these are the only facts
      gathered, and an explicit projection that states one is not derived again;
    * for `contents : SpanContents`, `contents.elementWidth`;
    * for `frame : LoopFrame` over `knownLocals` of a list, the load of each remembered local, with
      `localResult`;
    * for `frame : LoopFrame []` and the entry's `setup` equation, `frame.leave_kept setup` when
      the goal can return;
    * `numericOfWidth` and `BitVec.ofNat_toNat` when a gathered fact loads at a literal width.
    Only hypotheses reachable by name are read, so shadowed and hygienic ones are skipped. A
    fact is kept only when the goal reaches every variable it is about: those of the scope
    `loopGoalScope` gives and of the explicit facts, then the right side of each kept equation;
    object evidence also follows references produced by kept equations. An equation is kept only
    at a memory that a state of the goal holds or a kept equation or explicit fact mentions, and
    a derived fact only at a state's memory. Derived facts are asserted as hygienic hypotheses,
    skipping any statement already gathered. Home forms, field reads and the negative sides of
    case splits are grouped apart from the rest, for the instructions that read them. -/
def gatherLoopFactGroups (facts : Array Term) (evidenceOnly : Bool := false) :
    TacticM LoopFacts := withMainContext do
  let context ← getLCtx
  let env ← getEnv
  -- Most straight-line goals hold no object evidence, and step with the facts as given.
  if evidenceOnly then
    let stated ← context.anyM fun declaration => do
      let type := (← instantiateMVars declaration.type).consumeMData
      if !(objectEvidenceIn type).isEmpty ||
          propTypeMayHaveHead env type #[`CIL.Safety.ValidCall, ``CIL.Safety.access] then
        return true
      return false
    unless stated do return { core := facts }
  let explicitName? (fact : Term) : TacticM (Option Lean.Name) := do
    unless fact.raw.isIdent do return none
    if (context.findFromUserName? fact.raw.getId).isSome then return some fact.raw.getId
    try return some (← resolveGlobalConstNoOverload fact.raw) catch _ => return none
  let explicitNames ← facts.filterMapM explicitName?
  let mut gathered : Array Term := #[]
  let target ← instantiateMVars (← getMainTarget)
  let mut constants := target.getUsedConstants
  for name in explicitNames do
    if let some value := ((← getEnv).find? name).bind (·.value?) then
      constants := constants ++ value.getUsedConstants
  -- Each fact by the name and term that prove it: a hypothesis, or a field of an entry's evidence.
  let mut typed : Array (Lean.Name × Term × Expr) := #[]
  for declaration in context do
    if declaration.isImplementationDetail || isWalkTailAlias declaration then continue
    let isMacroScoped := declaration.userName.hasMacroScopes
    if !isMacroScoped then
      unless (context.findFromUserName? declaration.userName).any
        (·.fvarId == declaration.fvarId) do continue
    let type ← instantiateMVars declaration.type
    if ← isProp type then
      let cleanType := type.consumeMData
      let entryFields ← entryEvidenceFields declaration.toExpr cleanType
      let isForallLoopFrame := match cleanType with
        | .forallE _ _ body _ => body.isAppOfArity `CIL.Safety.LoopFrame 6
        | _ => false
      let isSnapshotAccess := declaration.userName.eraseMacroScopes == `snapshotAccess
      let keepMacroScoped :=
        explicitNames.contains declaration.userName ||
        propTypeMayHaveHead env cleanType #[`CIL.Safety.ValidCall] ||
        (!isSnapshotAccess && propTypeMayHaveHead env cleanType #[``CIL.Safety.access]) ||
        cleanType.isAppOfArity `CIL.Safety.EntryMemory 2 ||
        cleanType.isAppOfArity ``MemoryBelow 3 ||
        cleanType.isAppOfArity ``Memory.WellFormed 1 ||
        cleanType.isAppOfArity `CIL.Safety.CheckedSpan 5 ||
        cleanType.isAppOfArity `CIL.Safety.WritableSpan 5 ||
        cleanType.isAppOfArity `CIL.Safety.LoopFrame 6 ||
        isForallLoopFrame ||
        !entryFields.isEmpty ||
        !(objectEvidenceIn cleanType).isEmpty
      if isMacroScoped && !keepMacroScoped then continue
      let factTerm ← if isMacroScoped then Term.exprToSyntax declaration.toExpr
        else pure (mkIdent declaration.userName)
      typed := typed.push (declaration.userName, factTerm, cleanType)
      for (field, fieldProof, stated) in entryFields do
        let fieldTerm ← if isMacroScoped then Term.exprToSyntax fieldProof
          else pure (mkIdent (declaration.userName ++ field))
        typed := typed.push (declaration.userName ++ field, fieldTerm, stated)
  let variables (terms : Array Expr) : Array FVarId :=
    (terms.foldl (fun found term => collectFVars found term) {}).fvarIds
  let named (name : Lean.Name) : Term := mkIdent name
  -- Hygienic constant names make every step's simp measurably slower than `_root_` names.
  let global (name : Lean.Name) : Term := mkIdent (`_root_ ++ name)
  -- Lemmas are named canonically: they live in modules this one does not import.
  let applied (name : Lean.Name) (arguments : Array Term) : Term :=
    Syntax.mkApp (mkCIdent (`CIL.Safety ++ name)) arguments
  -- Each candidate: its base name, term, the variables it is about, the memories it reads
  -- and the variables it produces.
  let mut candidates :
    Array (Lean.Name × Term × Array FVarId × Array Expr × Array FVarId) := #[]
  let scope ← loopGoalScope target
  let mut live := scope.memories
  let asTerms (ids : Array FVarId) : Array Expr := ids.map .fvar
  let mut reached := variables scope.parts
  let mut known : Array Expr := #[]
  -- An explicit proof term's statement is not derived again from the frames in scope.
  for fact in facts do
    -- Outside a loop a projection such as `owned.facts` is read too, so it is not derived again.
    if fact.raw.isIdent && !(evidenceOnly && (← explicitName? fact).isNone) then continue
    let saved ← saveState
    let type? ← try
        let proof ← Term.withoutErrToSorry <| Term.elabTerm fact none
        Term.synthesizeSyntheticMVarsNoPostponing
        pure (some (← instantiateMVars (← inferType proof)))
      catch _ => pure none
    saved.restore
    if let some type := type? then
      unless type.hasMVar do
        known := known.push type.consumeMData
        reached := reached ++ variables #[type]
        let memories ← loopFactMemories type
        live := live.map (· ++ asTerms (variables #[type]) ++ memories)
  -- Pre-record explicit named hypotheses into `live`, `reached`, `known`, and `constants`, and
  -- index `WellFormed` proofs by target memory so `ValidCall` transport filters to live targets
  -- in O(1) without scanning dead historical memories.
  for (name, _, type) in typed do
    if explicitNames.contains name then
      reached := reached ++ variables #[type]
      let memories ← loopFactMemories type
      live := live.map (· ++ asTerms (variables #[type]) ++ memories)
      known := known.push type
      constants := constants ++ type.getUsedConstants
  -- Facts at a memory neither the goal nor an explicit fact names describe memory no step reads.
  -- Before frame entry (`invoke` goals), explicit facts such as `enter.setup` name the entered
  -- memory; once in `run`, `scope.memories` already holds the active memory and ignores stale
  -- memories from uncarried explicit facts.
  let isLive (memory : Expr) : Bool := scope.memories.all (·.contains memory)
  let isInvokeGoal := (target.find? (·.isConstOf ``CIL.Safety.run)).isNone
  let isLiveNow (memory : Expr) : Bool :=
    if isInvokeGoal then !evidenceOnly || live.all (·.contains memory)
    else isLive memory
  let mut formedByMem : Std.HashMap Expr Term := {}
  let mut accessEntries : Array (Expr × Expr × Expr × Bool × Term) := #[]
  for (fName, fTerm, fType) in typed do
    if propTypeMayHaveHead env fType #[``Memory.WellFormed, ``CIL.Safety.access] then
      try
        let fExpr ← Term.elabTerm fTerm none
        for (head, subProof, subType) in
            ← extractByHeadFromProof fExpr fType #[``Memory.WellFormed, ``CIL.Safety.access] do
          if head == ``Memory.WellFormed then
            if let some m := lastArgument? subType then
              unless formedByMem.contains m do
                let subTerm ← if subProof == fExpr then pure fTerm else Term.exprToSyntax subProof
                formedByMem := formedByMem.insert m subTerm
          else if head == ``CIL.Safety.access && fName.eraseMacroScopes != `snapshotAccess then
            if let some (_, lhs, rhs) := subType.eq? then
              if let some #[accMem, accRef, accWidth, _, accWriting] :=
                  argumentsOf? lhs ``CIL.Safety.access 5 then
                if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
                  let isWritable := (← whnfR accWriting).isConstOf ``Bool.true
                  let subTerm ← if subProof == fExpr then pure fTerm else Term.exprToSyntax subProof
                  accessEntries :=
                    accessEntries.push (accMem, accRef, accWidth, isWritable, subTerm)
      catch _ => pure ()
    if let some #[_, _, fMem, _, _, _] := argumentsOf? fType `CIL.Safety.LoopFrame 6 then
      if env.contains `CIL.Safety.LoopFrame.wellFormed && !formedByMem.contains fMem then
        formedByMem := formedByMem.insert fMem
          (Syntax.mkApp (mkCIdent `CIL.Safety.LoopFrame.wellFormed) #[fTerm])
    else if let some #[_, eMem] := argumentsOf? fType `CIL.Safety.EntryMemory 2 then
      if env.contains `CIL.Safety.EntryMemory.wellFormed && !formedByMem.contains eMem then
        formedByMem := formedByMem.insert eMem
          (Syntax.mkApp (mkCIdent `CIL.Safety.EntryMemory.wellFormed) #[fTerm])
    else if let .const sName levels := fType.getAppFn then
      let wfName := sName ++ `wellFormed
      if env.contains wfName then
        try
          let fExpr ← Term.elabTerm fTerm none
          let wfExpr := mkAppN (mkConst wfName levels) (fType.getAppArgs.push fExpr)
          let wfType := (← instantiateMVars (← inferType wfExpr)).consumeMData
          if wfType.isAppOfArity ``Memory.WellFormed 1 then
            if let some m := lastArgument? wfType then
              unless formedByMem.contains m do
                formedByMem := formedByMem.insert m (← Term.exprToSyntax wfExpr)
        catch _ => pure ()
  let mut validCallEntries : Array (Term × Expr × Expr × Expr × Expr) := #[]
  let mut coveredValidTargets : Array (Expr × Expr × Expr) := #[]
  let hasCoveredTarget (covered : Array (Expr × Expr × Expr)) (m ins outs : Expr) : Bool :=
    covered.any fun (cm, ci, co) => cm == m && ci == ins && co == outs
  for (name, fact, type) in typed do
    if explicitNames.contains name then
      pure ()
    else if evidenceOnly then
      if let some (_, lhs, _) := type.eq? then
        if lhs.isAppOf ``CIL.Safety.loadSlot then
          if let some (subject, produced) ← loopFactSides? type then
            candidates := candidates.push (.anonymous, fact, subject,
              ← loopFactMemories type, produced)
    else if let some (subject, produced) ← loopFactSides? type then
      let memories ← loopFactMemories type
      candidates := candidates.push (.anonymous, fact, subject, memories, produced)
    else if ← isCaseDisequality type then
      candidates := candidates.push (`caseSplit, fact, variables #[type], #[], #[])
    -- Collect `ValidCall` directly, from `And`, or from consumer `Prop` structures/definitions.
    if propTypeMayHaveHead env type #[`CIL.Safety.ValidCall] then
      try
        let factExpr ← Term.elabTerm fact none
        for (_, vcProof, vcType) in
            ← extractByHeadFromProof factExpr type #[`CIL.Safety.ValidCall] do
          if let some #[memory, inputs, outputs] := argumentsOf? vcType `CIL.Safety.ValidCall 3 then
            let vcTerm ← if vcProof == factExpr then pure fact else Term.exprToSyntax vcProof
            validCallEntries := validCallEntries.push (vcTerm, vcType, memory, inputs, outputs)
      catch _ => pure ()
    for (side, evidence, stated) in objectEvidenceIn type do
      -- A straight-line goal names the object but not each memory its steps pass through.
      let some memory := argument? stated evidence.memory | continue
      let some object := argument? stated (evidence.memory + 1) | continue
      let subject := variables #[object]
      for path in evidence.facts do
        let objFact ← if name.hasMacroScopes then do
            let mut projected := fact
            for comp in (side ++ path).components do
              projected ← `(($projected).$(mkIdent comp))
            pure projected
          else pure (named (name ++ side ++ path))
        candidates := candidates.push (`objectFact, objFact, subject, #[memory], #[])
    if evidenceOnly then continue
    if let some #[spanMemory, view, _, _, values] :=
        argumentsOf? type `CIL.Safety.CheckedSpan 5 then
      let subject := variables #[spanMemory, view]
      if isLive spanMemory then
        candidates := candidates.push
          (`spanFacts, applied `CheckedSpan.facts #[fact], subject, #[], #[])
      let values := values.consumeMData
      if values.isAppOfArity ``List.nil 1 then
        candidates := candidates.push
          (`spanLength, applied `CheckedSpan.length_nil #[fact], subject, #[], #[])
      else if values.isAppOfArity ``List.cons 3 then
        candidates := candidates.push
          (`spanLength, applied `CheckedSpan.length_cons #[fact], subject, #[], #[])
      -- A frame's memory may be one only a kept step produces, such as a local store's.
      for (_, frameTerm, frameType) in typed do
        let some #[_, caller, framed, _, _, _] := argumentsOf? frameType `CIL.Safety.LoopFrame 6
          | continue
        unless caller == spanMemory do continue
        for (_, formedTerm, formedType) in typed do
          unless formedType.isAppOfArity ``Memory.WellFormed 1 &&
            lastArgument? formedType == some spanMemory do continue
          candidates := candidates.push (`spanFacts,
            applied `CheckedSpan.valid_within #[fact, formedTerm, frameTerm],
            variables #[framed, view], #[framed], #[])
    if let some #[spanMemory, _, view, _, count] :=
        argumentsOf? type `CIL.Safety.WritableSpan 5 then
      let subject := variables #[spanMemory, view]
      if isLive spanMemory then
        candidates := candidates.push
          (`spanFacts, applied `WritableSpan.facts #[fact], subject, #[], #[])
      let count := count.consumeMData
      let literal (term : Expr) (value : Nat) : Bool := term.rawNatLit? == some value ||
        (term.isAppOfArity ``OfNat.ofNat 3 && (argument? term 1).bind (·.rawNatLit?) == some value)
      if count.isConstOf ``Nat.zero || literal count 0 then
        candidates := candidates.push
          (`spanLength, applied `WritableSpan.length_nil #[fact], subject, #[], #[])
      else if count.isAppOfArity ``Nat.succ 1 ||
          (count.isAppOfArity ``HAdd.hAdd 6 && (lastArgument? count).any (literal · 1)) then
        candidates := candidates.push
          (`spanLength, applied `WritableSpan.length_cons #[fact], subject, #[], #[])
      for (_, frameTerm, frameType) in typed do
        let some #[_, caller, framed, _, _, _] := argumentsOf? frameType `CIL.Safety.LoopFrame 6
          | continue
        unless caller == spanMemory do continue
        for (_, formedTerm, formedType) in typed do
          unless formedType.isAppOfArity ``Memory.WellFormed 1 &&
            lastArgument? formedType == some spanMemory do continue
          candidates := candidates.push (`spanFacts,
            applied `WritableSpan.valid_within #[fact, formedTerm, frameTerm],
            variables #[framed, view], #[framed], #[])
    -- A reference check or address, or a caller fact a frame carries to its own memory. The
    -- caller's memory can be live too, since a frame's activation names its watermark.
    let hole : Term ← `(_)
    -- Each frame from `memory` with its well-formedness, and the frame's memory, which is kept
    -- once a state holds it or a kept step, such as a local store, produces it.
    let carriers (memory : Expr) : Array (Term × Term × Expr) := Id.run do
      let mut found := #[]
      for (_, frameTerm, frameType) in typed do
        let some #[_, caller, framed, _, _, _] := argumentsOf? frameType `CIL.Safety.LoopFrame 6
          | continue
        unless caller == memory && framed != memory do continue
        for (_, formedTerm, formedType) in typed do
          if formedType.isAppOfArity ``Memory.WellFormed 1 &&
              lastArgument? formedType == some memory then
            found := found.push (frameTerm, formedTerm, framed)
      return found
    let formTerms (memory : Expr) (proof : Term) : Array (Term × Array Expr) :=
      (if isLive memory then #[(proof, #[])] else #[]) ++
        (carriers memory).map fun (frameTerm, formedTerm, framed) =>
          (applied `LoopFrame.caller_form #[frameTerm, formedTerm, proof], #[framed])
    if let some (_, checked, _) := type.eq? then
      if let some #[accessed, _, _, _, _] := argumentsOf? checked `CIL.Safety.access 5 then
        for (proof, memories) in formTerms accessed (applied `access_reference_valid
            #[hole, hole, hole, hole, hole, fact]) do
          candidates := candidates.push (`referenceFact, proof, #[], memories, #[])
    if let some (carry, memory, formedResult) ← loopCallerFact? type then
      -- An `Unsafe.Add` result forms; a span element's load needs no `form` of its own.
      if formedResult.isSome && (type.consumeMData.eq?.any fun (_, lhs, _) =>
          lhs.isAppOf ``CIL.Safety.add) then
        for (proof, memories) in formTerms memory (applied `add_formed #[fact]) do
          candidates := candidates.push (`referenceFact, proof, #[], memories, #[])
      -- A span fact is carried only for a span the goal names; each produces its result.
      if let some (_, lhs, rhs) := type.consumeMData.eq? then
        let subject := if formedResult.isSome then #[]
          else (variables lhs.getAppArgs).filter (some · != memory.fvarId?)
        -- A span's or array's validity stays with every step, since loading either reads it.
        let viewValid := carry == `LoopFrame.caller_valid || carry == `LoopFrame.caller_array_valid
        let base := if viewValid then `callerFact else `referenceFact
        for (frameTerm, formedTerm, framed) in carriers memory do
          candidates := candidates.push (base,
            applied carry #[frameTerm, formedTerm, fact], subject, #[framed], variables #[rhs])
    if let some #[_, view, _, _] := argumentsOf? type `CIL.Safety.SpanContents 4 then
      candidates := candidates.push (`elementWidth, applied `SpanContents.elementWidth #[fact],
        variables #[view], #[], #[])
    -- An entry frame for every footprint gives the frame facts at the empty one.
    let entered ← match type with
      | .forallE _ domain body _ =>
        if body.isAppOfArity `CIL.Safety.LoopFrame 6 && argument? body 0 == some (.bvar 0) then
          let some element := lastArgument? domain | pure none
          let empty ← mkAppOptM ``List.nil #[element]
          pure (some (← `(($fact [])), body.instantiate1 empty))
        else pure none
      | _ => pure none
    let framed := if type.isAppOfArity `CIL.Safety.LoopFrame 6 then some (fact, type) else entered
    if let some (frameTerm, frameType) := framed then
      -- Both sources of `framed` state a `LoopFrame` applied to all six arguments.
      let #[_, _, frameMemory, _, slots, remembered] := frameType.getAppArgs
        | throwError "gatherLoopFactGroups: expected a loop frame, but found\
            {indentExpr frameType}"
      -- Facts at a frame's memory are kept once a state holds it or a kept step produces it.
      let memory := #[frameMemory]
      let subject := variables #[slots]
      let numeral (index : Nat) : Term := ⟨Syntax.mkNumLit (toString index)⟩
      -- Each byte home forms, so `ldloca` of it steps.
      for (index, slot) in ← listEntries slots do
        if (← whnf slot).isAppOfArity ``LocalSlot.bytes 2 then
          candidates := candidates.push (`homeForm,
            applied `LoopFrame.form_home #[frameTerm, numeral index], subject, memory, #[])
      let remembered := remembered.consumeMData
      if let some #[locals] := argumentsOf? remembered `CIL.Safety.knownLocals 1 then
        for (index, entry) in ← listEntries locals do
          unless (← whnf entry).isAppOfArity ``Option.some 2 do continue
          candidates := candidates.push (`homeLoad,
            applied `LoopFrame.load #[frameTerm, numeral index], subject, memory, #[])
          -- A struct remembered by its field values reads each field by value and by address.
          let some (layout, values) ← encodedStruct? entry | continue
          let valid ← layoutValidity layout
          -- The literal list after the simprocs, such as a nested `List.replicate` spelled out, is
          -- the form stepping leaves on the stack.
          let entries ← listEntries values
          let literal ← mkListLit (mkConst ``CIL.Value) (entries.toList.map (·.2))
          let (spelled, _) ← simp literal (← Simp.mkContext) #[← Simp.getSimprocs]
          let valuesTerm ← Term.exprToSyntax spelled.expr
          let fields ← listEntries (mkApp (mkConst `CIL.AggregateLayout.fields) layout)
          for (field, fieldLayout) in fields do
            -- A 1- or 2-byte field reads back truncated, through `narrowLoad`.
            let width ← whnf (mkApp (mkConst `CIL.FieldLayout.width) fieldLayout)
            let narrow := (← getNatValue? width) matches some 1 | some 2
            let (base, read, load) := if narrow then
                (`narrowRead, `step_ldfld_encode_narrow, `LoopFrame.load_narrow_field)
              else (`fieldRead, `step_ldfld_encode, `LoopFrame.load_field)
            candidates := candidates.push (base, applied read
              #[valid, numeral field, valuesTerm], subject, memory, #[])
            candidates := candidates.push (base, applied load
              #[frameTerm, numeral index, valid, numeral field], subject, memory, #[])
    if let some #[_, caller, frameMemory, _, _, _] :=
        argumentsOf? type `CIL.Safety.LoopFrame 6 then
      if isLive frameMemory && confinedToNone type && scope.returns then
        for (_, setupTerm, setupType) in typed do
          let some (_, entry, _) := setupType.eq? | continue
          unless entry.isAppOfArity ``enterFrame 3 && lastArgument? entry == some caller do
            continue
          candidates := candidates.push (`frameLeave,
            applied `LoopFrame.leave_kept #[setupTerm, fact], variables #[frameMemory], #[],
            #[])
  -- Synthesize single-output `ValidCall` entries from `WellFormed` + writable `access`, and expose
  -- `access_reference_valid` directly under `evidenceOnly` when the reference appears in the goal
  -- scope, so constructor walks step without a manual `ValidCall` while local-home `access`
  -- hypotheses do not generate redundant facts.
  let goalVars := variables scope.parts
  let hole : Term ← `(_)
  for (accMem, accRef, accWidth, isWritable, accTerm) in accessEntries do
    let accVars := variables #[accRef]
    if evidenceOnly && !accVars.isEmpty && !accVars.all goalVars.contains then continue
    if isWritable && env.contains `CIL.Safety.ValidCall.of_writable then
      if let some wfTerm := formedByMem[accMem]? then
        let viewTy := mkConst `CIL.Safety.ArgumentView
        let nilViews := mkApp (mkConst ``List.nil [Level.zero]) viewTy
        let oneView := mkApp2 (mkConst `CIL.Safety.ArgumentView.mk) accRef accWidth
        let outsExpr := mkApp3 (mkConst ``List.cons [Level.zero]) viewTy oneView nilViews
        let vcType := mkApp3 (mkConst `CIL.Safety.ValidCall) accMem nilViews outsExpr
        let vcTerm := Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.of_writable) #[wfTerm, accTerm]
        validCallEntries := validCallEntries.push (vcTerm, vcType, accMem, nilViews, outsExpr)
    else if evidenceOnly && isLiveNow accMem then
      candidates := candidates.push (`argumentForm,
        applied `access_reference_valid #[hole, hole, hole, hole, hole, accTerm],
        variables #[accRef], #[accMem], #[])
  let includeWordSteps ← if validCallEntries.isEmpty then pure true
    else if !evidenceOnly then pure true
    else goalMethodMayHaveLdfld target facts
  -- Fall back to `ValidCall.wellFormed` when no standalone `Memory.WellFormed` hypothesis names a
  -- target memory, so carried `ValidCall` reads never drop behind a direct `ValidCall`.
  if includeWordSteps && env.contains `CIL.Safety.ValidCall.wellFormed then
    for (validFact, _, memory, _, _) in validCallEntries do
      unless formedByMem.contains memory do
        formedByMem := formedByMem.insert memory
          (Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.wellFormed) #[validFact])
  -- Carry caller-reference formation and reads across frame entry (`MemoryBelow`, `EntryMemory`,
  -- `Checked.entryMemory`, or direct `enterFrame`) before emitting direct `ValidCall` facts, so
  -- rereads after private stores stay stated at the caller's memory and later direct `ValidCall`s
  -- at the same live `(memory, inputs, outputs)` are skipped without duplicating lemmas.
  if env.contains `CIL.Safety.ValidCall.input_formed_after_below then
    for (validFact, _, memory, inputs, outputs) in validCallEntries do
      let expectedWatermark := mkApp (mkConst ``Memory.nextIdentity) memory
      let mut belowProofs : Array (Term × Expr × Option Term) := #[]
      let pushBelow (arr : Array (Term × Expr × Option Term))
          (entry : Term × Expr × Option Term) : Array (Term × Expr × Option Term) :=
        if hasCoveredTarget coveredValidTargets entry.2.1 inputs outputs ||
            arr.any (fun (_, after, _) => after == entry.2.1) then
          arr
        else arr.push entry
      for (_, otherTerm, otherType) in typed do
        if let some #[watermark, before, after] := argumentsOf? otherType ``MemoryBelow 3 then
          if before == memory && isLiveNow after &&
              !hasCoveredTarget coveredValidTargets after inputs outputs then
            let wmOk ← do
              if watermark == expectedWatermark then pure true
              else
                let wC := watermark.consumeMData
                if wC.rawNatLit?.isSome || wC.isConstOf ``Nat.zero ||
                    wC.isAppOf ``OfNat.ofNat then pure false
                else if let some #[wmMem] := argumentsOf? wC ``Memory.nextIdentity 1 then
                  exprMemEq wmMem memory
                else withNewMCtxDepth (isDefEq watermark expectedWatermark)
            if wmOk then
              belowProofs := pushBelow belowProofs (otherTerm, after, formedByMem[after]?)
        else if let some #[before, after] := argumentsOf? otherType `CIL.Safety.EntryMemory 2 then
          if before == memory && isLiveNow after &&
              !hasCoveredTarget coveredValidTargets after inputs outputs then
            belowProofs := pushBelow belowProofs (← `(($otherTerm).kept), after,
              some (← `(($otherTerm).wellFormed)))
        else if let .const sName _ := otherType.getAppFn then
          if let some fieldName := findStructFieldByHead? env sName `CIL.Safety.EntryMemory then
            try
              let oExpr ← Term.elabTerm otherTerm none
              let eProj ← mkProjection oExpr fieldName
              let eType := (← instantiateMVars (← inferType eProj)).consumeMData
              if let some #[before, after] :=
                  argumentsOf? eType `CIL.Safety.EntryMemory 2 then
                if before == memory && isLiveNow after &&
                    !hasCoveredTarget coveredValidTargets after inputs outputs then
                  let keptExpr ← mkAppM `CIL.Safety.EntryMemory.kept #[eProj]
                  let wfExpr ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[eProj]
                  belowProofs := pushBelow belowProofs (← Term.exprToSyntax keptExpr, after,
                    some (← Term.exprToSyntax wfExpr))
            catch _ => pure ()
      if env.contains `CIL.Safety.enterFrame_preserves_caller_memory then
        let recordEnterSetup (setupTerm : Term) (setupType : Expr)
            (current : Array (Term × Expr × Option Term)) :
            TacticM (Array (Term × Expr × Option Term)) := do
          let some (_, elhs, erhs) := setupType.eq? | return current
          let some #[_, _, before] := argumentsOf? elhs `CIL.Safety.enterFrame 3 | return current
          unless before == memory do return current
          let some #[_, _, pair] := argumentsOf? (← whnfR erhs) ``Except.ok 3 | return current
          let some #[_, _, _, after] := argumentsOf? (← whnfR pair) ``Prod.mk 4 | return current
          if isLiveNow after &&
              !hasCoveredTarget coveredValidTargets after inputs outputs &&
              !current.any (fun (_, a, _) => a == after) then
            let keptTerm ← `($(mkCIdent `CIL.Safety.enterFrame_preserves_caller_memory)
              _ _ _ _ _ $setupTerm)
            let afterFormed? ← match formedByMem[after]? with
              | some wf => pure (some wf)
              | none =>
                if env.contains `CIL.Safety.enterFrame_preserves_wellFormed &&
                    env.contains `CIL.Safety.ValidCall.wellFormed then
                  let callerWf := Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.wellFormed)
                    #[validFact]
                  pure (some (← `($(mkCIdent `CIL.Safety.enterFrame_preserves_wellFormed)
                    _ _ _ _ _ $callerWf $setupTerm)))
                else pure none
            return current.push (keptTerm, after, afterFormed?)
          return current
        for (_, otherTerm, otherType) in typed do
          if otherType.eq?.isSome then
            belowProofs ← recordEnterSetup otherTerm otherType belowProofs
          else if let .const sName _ := otherType.getAppFn then
            for fieldName in findStructFieldsByEqLhsHead env sName `CIL.Safety.enterFrame do
              try
                let oExpr ← Term.elabTerm otherTerm none
                let setupProj ← mkProjection oExpr fieldName
                let setupType := (← instantiateMVars (← inferType setupProj)).consumeMData
                belowProofs ← recordEnterSetup (← Term.exprToSyntax setupProj) setupType
                  belowProofs
              catch _ => pure ()
      if !belowProofs.isEmpty then
        let inputViewTerms ← (← listEntries inputs).mapM fun (position, view) => do
          let viewTerm ← Term.exprToSyntax (← withTransparency .default <| whnf view)
          let member ← `(List.mem_of_getElem? (i := $(quote position)) rfl)
          return (viewTerm, member, variables #[view])
        let outputViewTerms ← (← listEntries outputs).mapM fun (position, view) => do
          let viewTerm ← Term.exprToSyntax (← withTransparency .default <| whnf view)
          let member ← `(List.mem_of_getElem? (i := $(quote position)) rfl)
          return (viewTerm, member, variables #[view])
        for (belowTerm, after, formed?) in belowProofs do
          if !includeWordSteps || formed?.isSome || inputViewTerms.isEmpty then
            coveredValidTargets := coveredValidTargets.push (after, inputs, outputs)
          if includeWordSteps then
            if let some formedTerm := formed? then
              if env.contains `CIL.Safety.ValidCall.input_word_step_after_below then
                for (viewTerm, member, viewVars) in inputViewTerms do
                  candidates := candidates.push (`argumentRead,
                    Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.input_word_step_after_below)
                      #[validFact, belowTerm, formedTerm, viewTerm, member],
                    viewVars, #[after], #[])
          for (viewTerm, member, viewVars) in inputViewTerms do
            candidates := candidates.push (`argumentForm,
              Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.input_formed_after_below)
                #[validFact, belowTerm, viewTerm, member],
              viewVars, #[after], #[])
          for (viewTerm, member, viewVars) in outputViewTerms do
            candidates := candidates.push (`argumentForm,
              Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.output_formed_after_below)
                #[validFact, belowTerm, viewTerm, member],
              viewVars, #[after], #[])
  -- Emit direct `ValidCall` facts for live memories not already covered by an earlier carry.
  for (validFact, validType, memory, inputs, outputs) in validCallEntries do
    if isLiveNow memory && !hasCoveredTarget coveredValidTargets memory inputs outputs then
      coveredValidTargets := coveredValidTargets.push (memory, inputs, outputs)
      for (base, derived, view) in
          ← validCallArgumentFacts validFact validType includeWordSteps do
        candidates := candidates.push (base, derived, variables #[view], #[memory], #[])
  -- Checked loads extend object reachability; unrelated objects and memories stay excluded.
  let direct := reached
  let mut kept : Array Bool := candidates.map fun _ => false
  let mut changed := true
  while changed do
    changed := false
    for h : index in [:candidates.size] do
      let (base, _, subject, memories, produced) := candidates[index]
      -- A span's validity is read where a kept equation, such as a slice, produced the span.
      let visible := if base.isAnonymous || base == `caseSplit || base == `spanFacts ||
          base == `objectFact then reached
        else direct
      if kept[index]? == some false && subject.all visible.contains &&
          memories.all fun memory => live.all (·.contains memory) then
        kept := kept.set! index true
        reached := reached ++ produced
        live := live.map (· ++ asTerms produced)
        changed := changed || !produced.isEmpty
  let mut literalWidth := false
  let mut homeLoads := false
  let mut addresses : Array Term := #[]
  let mut fields : Array Term := #[]
  let mut cases : Array Term := #[]
  let mut references : Array Term := #[]
  let mut narrowReads := false
  for ((base, fact, _, _, _), keep) in candidates.zip kept do
    if keep && base == `caseSplit then cases := cases.push fact
    unless keep && base.isAnonymous do continue
    gathered := gathered.push fact
    if let some declaration := context.findFromUserName? fact.raw.getId then
      let type ← instantiateMVars declaration.type
      literalWidth := literalWidth || loadsAtLiteralWidth type
      constants := constants ++ type.getUsedConstants
      known := known.push type.consumeMData
  for ((base, fact, subject, _, _), keep) in candidates.zip kept do
    unless keep && !base.isAnonymous && base != `caseSplit do continue
    -- Home forms and field reads are asserted only once an instruction reads them.
    if base == `homeForm then addresses := addresses.push fact; continue
    -- A span only a step produces, such as a slice, is read by the instructions that use it.
    if base == `spanFacts && !subject.all direct.contains then
      references := references.push fact; continue
    if base == `fieldRead then fields := fields.push fact; continue
    if base == `narrowRead then fields := fields.push fact; narrowReads := true; continue
    if base == `referenceFact then references := references.push fact; continue
    if let some (asserted, type) ← assertLoopFact base fact known then
      -- A derived fact can name a frame the goal no longer does, such as the entry frame's owner.
      constants := constants ++ type.getUsedConstants
      known := known.push type
      gathered := gathered.push asserted
      homeLoads := homeLoads || base == `homeLoad
  if homeLoads && !explicitNames.contains ``localResult then
    gathered := gathered.push (global ``localResult)
  if !addresses.isEmpty && !explicitNames.contains ``localAddress then
    addresses := addresses.push (global ``localAddress)
  -- A narrow read leaves `narrowLoad` on the stack; it must reduce to a literal for a later
  -- branch or return to compare it.
  if narrowReads then
    for name in [`CIL.Safety.narrowLoad, ``BitVec.reduceSetWidth, ``BitVec.reduceSignExtend] do
      unless explicitNames.contains name do gathered := gathered.push (global name)
  if literalWidth then
    for name in [`CIL.Safety.numericOfWidth, ``BitVec.ofNat_toNat] do
      unless explicitNames.contains name do gathered := gathered.push (global name)
  let unfolds ← if evidenceOnly then pure #[] else reachableLoopUnfolds constants
  let unfolds := unfolds.filter (!explicitNames.contains ·)
  let core := facts ++ unfolds.map global ++ gathered
  return { core, addresses, fields, cases, references, known }

open Lean Elab Tactic in
/-- `terms` with each proof term asserted as a hygienic hypothesis named from `base`, skipping
    any that do not elaborate to a closed proposition or state one of `known`; names stay as
    given. -/
def assertLoopFacts (base : Name) (terms : Array Term) (known : Array Expr := #[]) :
    TacticM (Array Term) := do
  let mut asserted := #[]
  let mut known := known
  for term in terms do
    if term.raw.isIdent then asserted := asserted.push term; continue
    if let some (name, type) ← assertLoopFact base term known then
      asserted := asserted.push name
      known := known.push type
  return asserted

open Lean Elab Tactic in
/-- `gatherLoopFactGroups` as one list, for a tactic that does not step instruction by
    instruction. -/
def gatherLoopFacts (facts : Array Term) : TacticM (Array Term) :=
  return (← gatherLoopFactGroups facts).all

open Lean Elab Tactic in
/-- Explicit facts and the object, argument and frame evidence available to straight-line
    stepping. A frame supplies storage and snapshots through the same rules as loop stepping. -/
def gatherEvidenceFacts (facts : Array Term) : TacticM (Array Term) :=
  withMainContext do
    let framed ← (← getLCtx).anyM fun declaration => do
      return (← instantiateMVars declaration.type).isAppOfArity `CIL.Safety.LoopFrame 6
    return (← gatherLoopFactGroups facts (evidenceOnly := !framed)).all

open Lean Elab Tactic in
/-- Explicit facts and caller/object evidence without regenerating per-slot `LoopFrame` loads or
    `cil_loop_unfold` lemmas, used by snapshot-mode walks that track locals through
    `LocalSnapshots`. -/
def gatherStraightLineEvidenceFacts (facts : Array Term) : TacticM (Array Term) :=
  withMainContext do
    return (← gatherLoopFactGroups facts (evidenceOnly := true)).all

end CIL.Safety
