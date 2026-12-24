import CIL.Safety.LoopFrameFields
import CIL.Safety.LoopCallerFacts
import CIL.Safety.LoopContract
import CIL.Safety.Unwinding
import CIL.Safety.PoolFrames
import CIL.Safety.StructHomes
import CIL.Safety.ObjectFields
import CIL.TermAccess

/-!
# Loop tactics that carry frame facts

The tactics that walk a loop's `LoopTerminates` goals while keeping its `LoopFrame` current:
`cil_loop_advance` steps to a linked call or return, `cil_loop_finish` through a return,
`cil_loop_call` crosses a call through the callee's contract and continues with the frame after
it, and `cil_loop_recurse` steps to a loop head and applies the head's hypothesis there. Each walk
takes the struct zeroings, field stores and numeric local stores on its way through the frame's
lemmas. A memory a store or call produces is named in the context with its frame, so the next
step reads it like any other fact, and the caller-buffer facts (`Contents`, `Filled`, `Writable`)
are re-stated at it under their names. At a return `cil_loop_finish` names what leaving the frame
keeps and closes the postcondition's conjuncts those facts prove.
-/

namespace CIL.Safety

open Lean Elab Tactic Meta


/-- The frame facts in scope, latest first, each as its proof and its `LoopFrame` type; an entry
    frame proved for every footprint, as a hypothesis or as the `frame` field of an entry's
    evidence, is taken at `footprint`. -/
def loopFrameFacts (footprint : Expr) : TacticM (Array (Expr × Expr)) := withMainContext do
  let context ← getLCtx
  let mut found : Array (Expr × Expr) := #[]
  for declaration in context do
    if declaration.isImplementationDetail then continue
    if !declaration.userName.hasMacroScopes then
      unless (context.findFromUserName? declaration.userName).any
        (·.fvarId == declaration.fvarId) do continue
    let stated := (← instantiateMVars declaration.type).consumeMData
    let fields ← entryEvidenceFields declaration.toExpr stated
    let (proof, type) := ((fields.find? (·.1 == `frame)).map (·.2)).getD
      (declaration.toExpr, stated)
    if type.isAppOfArity ``LoopFrame 6 then
      found := found.push (proof, type)
    else if let .forallE _ domain body _ := type then
      unless body.isAppOfArity ``LoopFrame 6 do continue
      unless ← isDefEq domain (← inferType footprint) do continue
      found := found.push (mkApp proof footprint, body.instantiate1 footprint)
  return found.reverse

/-- The frame fact at `memory` whose byte slot holds `home`: its proof, type and the slot's
    index. -/
def loopFrameHome? (footprint memory home : Expr) :
    TacticM (Option (Expr × Expr × Nat)) := withMainContext do
  for (proof, type) in ← loopFrameFacts footprint do
    let #[_, _, current, _, slots, _] := type.getAppArgs | continue
    unless ← exprMemEq current memory do continue
    for (index, slot) in ← listEntries slots do
      let slot ← whnf slot
      unless slot.isAppOfArity ``LocalSlot.bytes 2 do continue
      let some slotHome := lastArgument? slot | continue
      if ← withNewMCtxDepth (isDefEq slotHome home) then return some (proof, type, index)
  return none

/-- The remembered value of slot `index` in a `LoopFrame` type over `knownLocals`. -/
def loopFrameEntry? (type : Expr) (index : Nat) : MetaM (Option Expr) := do
  let some remembered := argument? type 5 | return none
  let remembered := remembered.consumeMData
  unless remembered.isAppOfArity ``knownLocals 1 do return none
  let some entries := lastArgument? remembered | return none
  return (← listEntries entries)[index]?.map (·.2)

/-- The address a stack value refers to, `.reference (.address home)`. -/
def loopAddressOf? (value : Expr) : MetaM (Option Expr) := do
  let value ← whnf value
  unless value.isAppOfArity ``Value.reference 1 do return none
  let some referenced := lastArgument? value | return none
  let reference ← whnf referenced
  unless reference.isAppOfArity ``ManagedReference.address 1 do return none
  return lastArgument? reference

/-- The layout's `AggregateLayout.zeros` as literal values, one per field, in the form a proof
    writes them, such as `.i32 0`; none when a field's kind does not reduce to a value. -/
def loopZeroFields? (layout : Expr) : TermElabM (Option (Array Term)) := do
  let mut zeros : Array Term := #[]
  for (_, field) in ← listEntries (mkApp (mkConst ``CIL.AggregateLayout.fields) layout) do
    let zero ← whnf (mkApp (mkConst ``CIL.FieldLayout.zero) field)
    unless zero.getAppFn.constName?.any (·.getPrefix == ``CIL.Value) do return none
    -- Projections of the literal field, such as its width in a nested zero, are reduced.
    let zero := (← dsimp zero (← Simp.mkContext)).1
    zeros := zeros.push (← Term.exprToSyntax zero)
  return some zeros

/-- The position of the field of `layout` at `offset`. -/
def loopFieldAt? (layout : Expr) (offset : Nat) : MetaM (Option Nat) := do
  for (index, field) in ← listEntries (mkApp (mkConst ``CIL.AggregateLayout.fields) layout) do
    if (← literalNat? (mkApp (mkConst ``CIL.FieldLayout.offset) field)) == some offset then
      return some index
  return none

/-- An unused hypothesis name starting with `base`. -/
def loopFreshName (base : Name) : TacticM Ident := withMainContext do
  return mkIdent ((← getLCtx).getUnusedName base)

/-- A caller predicate whose facts follow the walk from memory to memory: its name and arity, the
    position of its memory argument, whether crossing a confined call takes the caller's
    well-formedness and apartness from the call's footprint, and whether crossing a store below
    the caller's watermark takes the growth of memory up to it, as a class instance's facts do. -/
structure LoopCarried where
  head : Name
  arity : Nat
  memory : Nat := 0
  wellFormed : Bool := true
  apart : Bool := true
  grows : Bool := false

/-- The caller-buffer and class-instance predicates whose facts follow the walk. -/
def loopCarriedHeads : List LoopCarried := [
  { head := ``Contents, arity := 4 }, { head := ``Filled, arity := 5 },
  { head := ``Writable, arity := 5, apart := false },
  { head := ``LiveObject, arity := 2, wellFormed := false, apart := false, grows := true },
  { head := ``WordField.Readable, arity := 4, memory := 2, wellFormed := false, grows := true },
  { head := ``WordField.Owned, arity := 4, memory := 2, wellFormed := false, grows := true },
  { head := ``WordField.Holds, arity := 5, memory := 2, wellFormed := false, grows := true },
  { head := ``ReferenceField.Readable, arity := 3, memory := 1, wellFormed := false,
    grows := true },
  { head := ``ReferenceField.Owned, arity := 3, memory := 1, wellFormed := false, grows := true },
  { head := ``ReferenceField.Holds, arity := 4, memory := 1, wellFormed := false, grows := true }]

/-- Prove that memory after a store or a frame's exit has allocated up to the caller's watermark,
    from a `Confined` or `LoopFrame` fact from the caller's memory to it. -/
macro "cil_caller_grows" : tactic => `(tactic| first
  | exact Nat.le_refl _
  | (apply CIL.Safety.Confined.grows; with_reducible assumption)
  | (apply CIL.Safety.Confined.grows; apply CIL.Safety.LoopFrame.confined
     with_reducible assumption))

/-- The variables stepping walks introduced: the memory each store or call produced and the
    home each snapshot store found. It lives in the environment, so a backtracked step forgets
    the variables it introduced. -/
initialize walkVariablesExtension : EnvExtension (PersistentHashSet FVarId) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- Record `introduced` as a variable a stepping walk introduced. -/
def recordWalkVariable (introduced : FVarId) : CoreM Unit :=
  modifyEnv fun env => walkVariablesExtension.modifyState env (·.insert introduced)

/-- Whether `term` is a variable a stepping walk introduced, such as the memory a store
    produced. A fact at any other memory belongs to the caller, whatever its name. -/
def producedByWalk (term : Expr) : CoreM Bool := do
  let .fvar introduced := term | return false
  return (walkVariablesExtension.getState (← getEnv)).contains introduced

/-- Where the facts about `memory` can start in the context: at the variable itself when it has
    no value, since every fact that mentions it follows it, and at the start otherwise, since a
    fact may state a let variable's value or another term equal to `memory`. A store that reads
    only the facts from there reads a number that does not grow with the walk. -/
def memoryWindowStart (memory : Expr) : MetaM Nat := do
  let .fvar memoryVariable := memory | return 0
  let declaration ← memoryVariable.getDecl
  return if declaration.isLet then 0 else declaration.index

/-- The declarations of `context` from position `start` on, without the implementation details. -/
def declarationsFrom (context : LocalContext) (start : Nat) : Array LocalDecl := Id.run do
  let mut found := #[]
  for position in [start:context.numIndices] do
    if let some declaration := context.decls[position]! then
      unless declaration.isImplementationDetail do found := found.push declaration
  return found

/-- The declarations of `context` from position `start` that a user name reaches: the last
    declaration of each name, in context order, found in one pass. -/
def accessibleDeclarations (context : LocalContext) (start : Nat := 0) : Array LocalDecl :=
  Id.run do
  let declarations := declarationsFrom context start
  let mut latest : Std.HashMap Name FVarId := {}
  for declaration in declarations do
    latest := latest.insert declaration.userName declaration.fvarId
  return declarations.filter fun declaration =>
    latest[declaration.userName]? == some declaration.fvarId

/-- Clear from the main goal each hypothesis of `superseded` that neither the goal nor a remaining
    hypothesis mentions, by its type or its value. Only a hypothesis after the earliest of them can
    mention one, so the pass reads the context from there and not the whole walk's. -/
def clearSuperseded (superseded : Array FVarId) : TacticM Unit := withMainContext do
  let context ← getLCtx
  let mut doomed : Std.HashSet FVarId := {}
  let mut earliest := context.numIndices
  for free in superseded do
    if let some declaration := context.find? free then
      doomed := doomed.insert free
      earliest := min earliest declaration.index
  if doomed.isEmpty then return
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let mentions (expression : Expr) : Array FVarId := (CollectFVars.main expression {}).fvarIds
  for free in mentions target do doomed := doomed.erase free
  -- Latest first, so a hypothesis that stays keeps what it mentions, which may itself be doomed.
  for step in [:context.numIndices - earliest] do
    let some declaration := context.decls[context.numIndices - 1 - step]! | continue
    if declaration.isImplementationDetail || doomed.contains declaration.fvarId then continue
    -- Looking for a doomed variable allocates nothing; the variables are collected only on a hit.
    let type ← instantiateMVars declaration.type
    if type.hasAnyFVar doomed.contains then
      for free in mentions type do doomed := doomed.erase free
    if let some value := declaration.value? then
      let value ← instantiateMVars value
      if value.hasAnyFVar doomed.contains then
        for free in mentions value do doomed := doomed.erase free
  if doomed.isEmpty then return
  let declaration ← goal.getDecl
  let replacement ← mkFreshExprMVarAt (doomed.fold (·.erase ·) declaration.lctx)
    declaration.localInstances target MetavarKind.syntheticOpaque declaration.userName
  goal.assign replacement
  replaceMainGoal [replacement.mvarId!]

/-- Re-state each named hypothesis about a caller buffer or class instance at `memory` through
    `carry`, a term from its predicate and name, under the same name; a fact `carry` gives nothing
    for, or whose term does not elaborate, stays as it is. A restated fact at a memory the walk
    introduced supersedes the earlier one, which is added to `superseded` for the caller to clear,
    or cleared here when no list is given. -/
def loopCarryFacts (memory : Expr) (carry : LoopCarried → Ident → TacticM (Option Term))
    (superseded : Option (IO.Ref (Array FVarId)) := none) : TacticM Unit := do
  let carried ← withMainContext do
    let mut found : Array (LoopCarried × LocalDecl) := #[]
    for declaration in accessibleDeclarations (← getLCtx) (← memoryWindowStart memory) do
      if declaration.userName.hasMacroScopes then continue
      let type := (← instantiateMVars declaration.type).consumeMData
      let some head := type.getAppFn.constName? | continue
      let some carried := loopCarriedHeads.find? fun carried =>
        carried.head == head && carried.arity == type.getAppNumArgs | continue
      let some carriedMemory := argument? type carried.memory | continue
      unless ← exprMemEq carriedMemory memory do continue
      found := found.push (carried, declaration)
    return found
  let produced ← producedByWalk memory
  let pending ← match superseded with
    | some pending => pure pending
    | none => IO.mkRef #[]
  for (head, earlier) in carried do
    let some term ← carry head (mkIdent earlier.userName) | continue
    let saved ← saveState
    -- A failed side proof inside `term` is logged, not thrown; `cil_strict` makes it fail here.
    try
      evalTactic (← `(tactic| cil_strict cil_have_by $(mkIdent earlier.userName):ident := $term))
      -- A fact at a memory the walk made is out of reach once restated, and clearing it keeps the
      -- context from growing with each store. A fact at the caller's memory stays, since the
      -- restatement does not give it back.
      if produced then pending.modify (·.push earlier.fvarId)
    catch _ => saved.restore
  if superseded.isNone then clearSuperseded (← pending.get)

/-- Carry the caller-buffer facts at `memory` across `below`, a store that keeps everything below
    the caller's watermark. -/
def loopCarryBelow (memory : Expr) (below : Ident)
    (superseded : Option (IO.Ref (Array FVarId)) := none) : TacticM Unit :=
  loopCarryFacts memory (superseded := superseded) fun carried fact => do
    if carried.grows then
      return some (← `(($fact).after_below $below (by cil_caller_allocation)
        (by cil_caller_grows)))
    return some (← `(($fact).after_below $below (by cil_caller_allocation)))

/-- Carry the caller-buffer facts at `memory` across `confined`, a call confined to a footprint
    that the `unfold` definitions spell out: write authority and live objects always, contents
    and fields when `omega` shows them apart from the footprint. -/
def loopCarryConfined (memory : Expr) (confined formed : Term) (unfold : Array Ident) :
    TacticM Unit :=
  loopCarryFacts memory fun carried fact => do
    unless carried.apart do
      if carried.wellFormed then return some (← `(($fact).after_confined $confined $formed))
      return some (← `(($fact).after_confined $confined))
    unless carried.wellFormed do
      return some (← `(($fact).after_confined $confined (by
        simp only [$[$unfold:ident],*, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true, Apart, WordField.entry, ReferenceField.entry,
          WordField.address_allocation, WordField.address_offset,
          ReferenceField.address_allocation, ReferenceField.address_offset,
          ne_eq, not_true_eq_false, false_or] <;> (try and_intros) <;> omega)))
    return some (← `(($fact).after_confined $confined $formed (by
      simp only [$[$unfold:ident],*, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, Apart, Reference.element_allocation, Reference.element_offset,
        ne_eq, not_true_eq_false, false_or] <;> (try and_intros) <;> omega)))

/-- `known`, the remembered locals of a frame, as `knownLocals` of a literal list padded with
    unknown locals through `index`, with the count added, when that list is shorter. -/
def loopPaddedLocals? (known : Expr) (index : Nat) : MetaM (Option (Nat × Expr)) := do
  let some #[values] := argumentsOf? known ``knownLocals 1 | return none
  let mut remaining ← whnfR values
  let mut entries : Array Expr := #[]
  while remaining.isAppOfArity ``List.cons 3 do
    entries := entries.push remaining.appFn!.appArg!
    remaining ← whnfR remaining.appArg!
  unless remaining.isAppOfArity ``List.nil 1 && entries.size ≤ index do return none
  let count := index + 1 - entries.size
  let unknown ← mkAppOptM ``Option.none #[mkConst ``CIL.Value]
  let entry ← mkAppM ``Option #[mkConst ``CIL.Value]
  return some (count, ← mkListLit entry (entries ++ Array.replicate count unknown).toList)

/-- Take the struct zeroing, field store or numeric local store at the goal's pc through the frame
    fact of its home, naming the memory it produces, the step and the frame after it, and carry
    the caller-buffer facts to that memory; `facts` fetch the instruction and `layouts` are the
    layouts a zeroed struct may have. A numeric store to a local past the frame's literal list of
    remembered locals pads the list first. Returns whether a store was taken. -/
def loopFrameStore (facts : Array Term) (layouts : Array Expr) (footprint : Expr) :
    TacticM Bool := withMainContext do
  let saved ← saveState
  let some (source, _) ← loopGoalStates (← getMainTarget) | return false
  let some parts ← loopStateParts? source | return false
  let fetched ← observing? (loopFetch facts)
  saved.restore
  let some { op, valueField, found, instruction, .. } := fetched | return false
  let op ← whnfR op
  let #[_, _, stackList, memory] := parts | return false
  let stack ← listEntries stackList
  let after ← loopFreshName `stored
  let stepped ← loopFreshName `storing
  let framed ← loopFreshName `storedFrame
  let below ← loopFreshName `storedBelow
  -- A local store is a `storeLocal` fact the next step reads; a struct store is a whole step.
  let mut takesStep := true
  let store ← if op.isAppOfArity ``CIL.Instruction.stfld 1 then do
      let some (offsetTerm, _) := valueField | return false
      let some offset ← literalNat? offsetTerm | return false
      let some (_, top) := stack[0]? | return false
      let some (_, address) := stack[1]? | return false
      let top ← whnf top
      unless top.isAppOfArity ``Value.scalar 1 do return false
      let some home ← loopAddressOf? address | return false
      let some (proof, type, index) ← loopFrameHome? footprint memory home | return false
      let some entry ← loopFrameEntry? type index | return false
      let some (layout, _) ← encodedStruct? entry | return false
      let some field ← loopFieldAt? layout offset | return false
      let valid ← layoutValidity layout
      let frame ← Term.exprToSyntax proof
      let some payload := lastArgument? top | return false
      let value ← Term.exprToSyntax payload
      `(tactic| obtain ⟨$after, $stepped, $framed, $below⟩ := CIL.Safety.LoopFrame.store_field
        $frame $(quote index) $valid $(quote field) $value)
    else if op.isAppOfArity ``CIL.Instruction.initobj 1 then do
      let some operand := lastArgument? op | return false
      let some (_, _, result) := (← instantiateMVars (← inferType found)).consumeMData.eq?
        | return false
      let some body := lastArgument? result | return false
      let shape := mkApp2 (mkConst ``CIL.Method.valueShape) body operand
      let resolved ← match ← ResolutionFacts.sharedShape? ``CIL.Method.valueShape shape with
        | some (.done result) => pure result.expr
        | _ => whnfD shape
      let widthTerm := mkApp (mkConst ``CIL.ValueShape.size?) resolved
      let .app (.app (.const ``Option.some _) _) widthTerm ← whnfD widthTerm | return false
      let some width ← literalNat? widthTerm | return false
      let some (_, top) := stack[0]? | return false
      let some home ← loopAddressOf? top | return false
      let some (proof, _, index) ← loopFrameHome? footprint memory home | return false
      let sized ← layouts.filterM fun layout => do
        return (← literalNat? (mkApp (mkConst ``CIL.AggregateLayout.size) layout)) == some width
      let some layout := sized[0]? | return false
      let some zeros ← loopZeroFields? layout | return false
      let valid ← layoutValidity layout
      let frame ← Term.exprToSyntax proof
      let layoutTerm ← Term.exprToSyntax layout
      `(tactic| obtain ⟨$after, $stepped, $framed, $below⟩ := CIL.Safety.LoopFrame.zero_aggregate
        $frame $(quote index) $layoutTerm [$zeros,*] (valid := $valid))
    else if op.isAppOfArity ``CIL.Instruction.stloc 1 then do
      let #[slotIndex] := op.getAppArgs | return false
      let some index ← literalNat? slotIndex | return false
      let some (_, top) := stack[0]? | return false
      let top ← whnf top
      unless top.isAppOfArity ``Value.scalar 1 do return false
      let frames ← loopFrameFacts footprint
      let some (proof, type) ← frames.findM? fun (_, type) => do
          let #[_, _, current, _, slots, _] := type.getAppArgs | return false
          unless ← exprMemEq current memory do return false
          let some slot := (← listEntries slots)[index]? | return false
          return (← whnf slot.2).isAppOfArity ``LocalSlot.bytes 2
        | return false
      takesStep := false
      let some known := lastArgument? (← instantiateMVars type) | return false
      let frame ← match ← loopPaddedLocals? known index with
        | some (count, padded) => do
          let frame ← Term.exprToSyntax proof
          let padded ← Term.exprToSyntax padded
          `(CIL.Safety.LoopFrame.pad $frame $(quote count) (padded := $padded))
        | none => Term.exprToSyntax proof
      let some payload := lastArgument? top | return false
      let value ← Term.exprToSyntax payload
      `(tactic| obtain ⟨$after, $stepped, $framed, $below⟩ := CIL.Safety.LoopFrame.store
        $frame $(quote index) $value rfl)
    else return false
  try
    Term.withoutErrToSorry <| withoutRecover <| evalTactic store
  catch _ =>
    saved.restore
    return false
  withMainContext do
    if let some produced := (← getLCtx).findFromUserName? after.getId then
      recordWalkVariable produced.fvarId
  -- The slots stay literal, as the next step's frame states them, so the next gathering finds it.
  evalTactic (← `(tactic| try dsimp only at $framed:ident))
  loopCarryBelow memory below
  -- Facts still at the caller's memory, such as a buffer the entry was handed, follow the frame.
  let caller ← withMainContext do
    return (← instantiateMVars (← inferType (← Term.elabTerm framed none))).getAppArgs[1]?
  if let some caller := caller then
    unless caller == memory do
      loopCarryConfined caller (← `(($framed).confined)) (← `((by assumption))) #[]
  unless takesStep do return true
  -- Taking the store's step puts its memory in the goal, so the regathered facts are about it.
  let taken ← saveState
  try
    let found ← Term.exprToSyntax found
    let instruction ← Term.exprToSyntax instruction
    let storing ← match valueField with
      | some (_, proof) => do
        let shape ← Term.exprToSyntax proof
        `($stepped _ _ _ $shape _ _ _ _)
      | none =>
        if op.isAppOfArity ``CIL.Instruction.initobj 1 then
          `($stepped _ _ (by
              first
              | cil_step_value_size
              | rfl
              | simp only [cil_code, CIL.ValueShape.size?]) _ _ _ _)
        else `($stepped _ _ _ _ _)
    let unwinding ← withMainContext do return loopUnwinding (← getMainTarget)
    let next ← if unwinding then
        `(tactic| refine CIL.Safety.loop_unwinds_next $found $instruction $storing ?_)
      else `(tactic| refine CIL.Safety.loop_terminates_next $found $instruction $storing ?_)
    Term.withoutErrToSorry <| withoutRecover <| evalTactic next
  catch _ => taken.restore
  return true

/-- The layouts each `AggregateLayout.encode` in `expression` names. -/
partial def encodedLayouts (expression : Expr) (found : Array Expr := #[]) : Array Expr :=
  let found := match argumentsOf? expression ``AggregateLayout.encode 2 with
    | some #[layout, _] => if found.contains layout then found else found.push layout
    | _ => found
  match expression with
  | .app function argument => encodedLayouts argument (encodedLayouts function found)
  | .lam _ domain body _ | .forallE _ domain body _ =>
    encodedLayouts body (encodedLayouts domain found)
  | .letE _ type value body _ =>
    encodedLayouts body (encodedLayouts value (encodedLayouts type found))
  | .mdata _ inner | .proj _ _ inner => encodedLayouts inner found
  | _ => found

/-- The layouts each `AggregateLayout.encode` in the goal or a hypothesis names. -/
def contextLayouts : TacticM (Array Expr) := withMainContext do
  let mut found := encodedLayouts (← instantiateMVars (← getMainTarget))
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    found := encodedLayouts (← instantiateMVars declaration.type) found
  return found

/-- A frame fact at `memory` for any footprint, with its type, latest first. -/
def loopFrameAt? (memory : Expr) : TacticM (Option (Expr × Expr)) := withMainContext do
  let footprint ← mkFreshExprMVar (some (← mkAppM ``List
    #[← mkAppM ``Prod #[mkConst ``Reference, mkConst ``Nat]]))
  let frames ← loopFrameFacts footprint
  let found ← frames.findM? fun (_, type) => do
    let some current := argument? type 2 | return false
    exprMemEq current memory
  found.mapM fun (proof, type) => return (← instantiateMVars proof, ← instantiateMVars type)

/-- The empty footprint, at which an entry frame proved for every footprint is taken. -/
def noFootprint : MetaM Expr := do
  mkAppOptM ``List.nil #[← mkAppM ``Prod #[mkConst ``Reference, mkConst ``Nat]]

/-- Run `rule`. When it fails, restore the state and fail with `failure` and the errors the rule's
    elaboration logged, since an aborted elaboration carries none in its exception. -/
def loopApplyRule (rule : TSyntax `tactic) (failure : MessageData) : TacticM Unit := do
  let before ← saveState
  let logged := (← Core.getMessageLog).toArray.size
  try Term.withoutErrToSorry <| withoutRecover <| withMainContext <| evalTactic rule
  catch error =>
    let errors := ((← Core.getMessageLog).toArray.extract logged).filter
      (·.severity == .error)
    let details := if errors.isEmpty then error.toMessageData
      else .joinSep (errors.toList.map (·.data)) "\n"
    before.restore
    throwError "{failure}{indentD details}"

/-- A frame fact at `memory`, with a footprint nothing fixes taken as the empty one. -/
def loopFrameClosed? (memory : Expr) : TacticM (Option (Expr × Expr)) := withMainContext do
  let some (proof, type) ← loopFrameAt? memory | return none
  for open_ in ← getMVars proof do
    unless ← open_.isAssigned do
      discard <| isDefEq (.mvar open_) (← noFootprint)
  return some (← instantiateMVars proof, ← instantiateMVars type)

/-- The entry's `setup` equation for frames entered from `caller`, in scope by any name or as a
    field of the entry's evidence. -/
def loopEntrySetup? (caller : Expr) : TacticM (Option Expr) := withMainContext do
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let type := (← instantiateMVars declaration.type).consumeMData
    let fields ← entryEvidenceFields declaration.toExpr type
    for (proof, stated) in #[(declaration.toExpr, type)] ++ fields.map (·.2) do
      let some (_, entry, _) := stated.eq? | continue
      if entry.isAppOfArity ``enterFrame 3 && lastArgument? entry == some caller then
        return some proof
  return none

/-- The conjuncts of `goal`, a conjunction split as its `And`s nest, in order. -/
partial def loopConjuncts (goal : MVarId) : MetaM (Array MVarId) := do
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless target.isAppOfArity ``And 2 do return #[goal]
  let [left, right] ← goal.apply (mkConst ``And.intro) | return #[goal]
  return (← loopConjuncts left) ++ (← loopConjuncts right)

/-- Split a postcondition goal into its conjuncts, closing each that `close` proves and leaving
    the rest in order, each tagged by its place among all the conjuncts: `postcondition` when
    there is one, else `postcondition.part2` for the second, whichever others close. -/
def loopCloseConjuncts (close : TacticM Unit) : TacticM Unit := do
  let conjuncts ← loopConjuncts (← getMainGoal)
  tagNumbered `postcondition conjuncts
  let mut open_ := #[]
  for conjunct in conjuncts do
    setGoals [conjunct]
    let saved ← saveState
    try
      Term.withoutErrToSorry <| withoutRecover close
      unless (← getGoals).isEmpty do throwError "open"
    catch _ => saved.restore
    open_ := open_ ++ (← getGoals)
  setGoals open_.toList

/-- Close a `Contents` goal with the contents of a `Filled` hypothesis stating them. -/
def loopFilledContents : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    unless (← instantiateMVars decl.type).isAppOfArity ``Filled 5 do continue
    let contents ← mkAppM ``And.left #[decl.toExpr]
    if ← isDefEq (← inferType contents) (← goal.getType) then
      goal.assign contents
      replaceMainGoal []
      return
  throwError "no `Filled` hypothesis states these contents"

/-- The pool operation a hypothesis states the result of, from `memory` to `after`: `true` for a
    `rentArray`, `false` for a `returnArray`. -/
def loopPoolEffect? (memory after type : Expr) : MetaM (Option Bool) := do
  let some (_, lhs, rhs) := (← instantiateMVars type).consumeMData.eq? | return none
  let some result := lastArgument? rhs | return none
  if let some #[source, _, _, _] := argumentsOf? lhs ``rentArray 4 then
    let some produced := lastArgument? result | return none
    if (← exprMemEq source memory) && (← exprMemEq produced after) then return some true
  if let some #[source, _, _, _, _] := argumentsOf? lhs ``returnArray 5 then
    if (← exprMemEq source memory) && (← exprMemEq result after) then return some false
  return none

/-- Carry a frame fact to `memory` across the pool operation that produced it, a rent or return
    whose result a hypothesis states from a memory with a frame fact (`LoopFrame.after_rent`,
    `LoopFrame.after_return`), with the caller-buffer facts. A rent also names what a store of
    the rental reads, its validity `rentalValid` and element type `rentalElement`, and what a
    return of it reads: its reference `rentalAt`, `rentalFresh`, that it lies above the caller's
    storage, and `rentalAbove`, that the frame's homes lie below it. A source memory without a
    frame fact is carried to first. Returns whether a frame was carried; fails naming the side
    conditions when a return's are not in the context. -/
def loopPoolCarry (memory : Expr) (carrySource : Expr → TacticM Bool) : TacticM Bool := do
  let candidates ← withMainContext do
    let mut found : Array (Expr × Expr × Bool) := #[]
    for declaration in ← getLCtx do
      if declaration.isImplementationDetail then continue
      let type ← instantiateMVars declaration.type
      let some (_, lhs, _) := type.consumeMData.eq? | continue
      unless lhs.isAppOf ``rentArray || lhs.isAppOf ``returnArray do continue
      let some source := lhs.getAppArgs[0]? | continue
      if let some rent ← loopPoolEffect? source memory type then
        found := found.push (declaration.toExpr, source, rent)
    return found
  -- The context is searched first, since a walk without pool operations asks at every stop.
  if candidates.isEmpty || (← loopFrameAt? memory).isSome then return false
  for (fact, source, rent) in candidates do
    discard <| carrySource source
    let some (proof, _) ← loopFrameClosed? source | continue
    let frame ← withMainContext do Term.exprToSyntax proof
    let fact ← withMainContext do Term.exprToSyntax fact
    let below ← loopFreshName `poolBelow
    if rent then
      let framed ← loopFreshName `rentedFrame
      let at_ ← loopFreshName `rentalAt
      let fresh ← loopFreshName `rentalFresh
      let above ← loopFreshName `rentalAbove
      let valid ← loopFreshName `rentalValid
      let element ← loopFreshName `rentalElement
      evalTactic (← `(tactic| (
        have $framed := CIL.Safety.LoopFrame.after_rent $frame $fact
        have $at_ := (CIL.Safety.rentArray_obligation $fact).1
        have $fresh := ($frame).confined.grows
        have $above := ($frame).homes_below
        have $valid := (CIL.Safety.rentArray_effect $fact).2
        have $element := (CIL.Safety.rentArray_capacity $fact).2
        have $below := (CIL.Safety.rentArray_below $fact).weaken ($frame).confined.grows)))
    else
      let framed ← loopFreshName `returnedFrame
      loopApplyRule (← `(tactic| (
          have $framed := CIL.Safety.LoopFrame.after_return $frame $fact
            (by assumption) (by assumption) (by assumption)
          have $below := (CIL.Safety.returnArray_below $fact (by assumption)).1.weaken
            (by assumption))))
        m!"the frame after the return of a rental needs its reference, that it lies above the \
          caller's storage and that the frame's homes lie below it, as the walk names them at \
          the rent (`rentalAt`, `rentalFresh`, `rentalAbove`):"
    loopCarryBelow source below
    return true
  return false

/-- The struct homes in scope, as hypotheses or as fields of an entry's evidence. -/
def loopStructHomes : TacticM (Array Expr) := withMainContext do
  let mut found := #[]
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let type := (← instantiateMVars declaration.type).consumeMData
    if type.isAppOf ``StructEntryHome then found := found.push declaration.toExpr
    for (_, proof, stated) in ← entryEvidenceFields declaration.toExpr type do
      if stated.isAppOf ``StructEntryHome then found := found.push proof
  return found

/-- The proofs of each `≠` between allocations that `proof` states, alone or as a conjunct. -/
partial def loopSeparated (proof statement : Expr) : MetaM (Array Expr) := do
  if let some #[_, left, right] := argumentsOf? statement ``Ne 3 then
    if left.isAppOf ``Reference.allocation && right.isAppOf ``Reference.allocation then
      return #[proof]
    return #[]
  if let some #[first, rest] := argumentsOf? statement ``And 2 then
    return (← loopSeparated (← mkAppM ``And.left #[proof]) first) ++
      (← loopSeparated (← mkAppM ``And.right #[proof]) rest)
  return #[]

/-- The allocations in scope stated apart, as hypotheses or fields of an entry's evidence. -/
def loopSeparations : TacticM (Array Expr) := withMainContext do
  let mut found := #[]
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let type := (← instantiateMVars declaration.type).consumeMData
    found := found ++ (← loopSeparated declaration.toExpr type)
    for (_, proof, stated) in ← entryEvidenceFields declaration.toExpr type do
      found := found ++ (← loopSeparated proof stated)
  return found

/-- Carry a frame fact to `memory` across the span field assignment that produced it.
    A hypothesis states the assignment from a memory with a frame (`LoopFrame.after_spanField`).
    The caller-buffer facts are restated too, unless `restate` is off, as at a prepared exit.
    The field must lie in a struct home in scope (`fieldAbove`), apart from every remembered home.
    An `≠` in scope, such as an entry's `apartN`, separates it from a home.
    A source memory without a frame fact is carried to first.
    Returns whether a frame was carried, and fails naming the side conditions it cannot meet. -/
def loopSpanFieldCarry (memory : Expr) (restate : Bool)
    (carrySource : Expr → TacticM Bool) : TacticM Bool := do
  let candidates ← withMainContext do
    let mut found : Array (Expr × Expr × Expr) := #[]
    for declaration in ← getLCtx do
      if declaration.isImplementationDetail then continue
      let type := (← instantiateMVars declaration.type).consumeMData
      let some (_, lhs, rhs) := type.eq? | continue
      let some #[source, field, _] := argumentsOf? lhs ``storeSpanField 3 | continue
      let some result := lastArgument? rhs | continue
      if ← exprMemEq result memory then found := found.push (declaration.toExpr, source, field)
    return found
  if candidates.isEmpty || (← loopFrameAt? memory).isSome then return false
  for (fact, source, field) in candidates do
    discard <| carrySource source
    let some (proof, type) ← loopFrameClosed? source | continue
    let some caller := argument? type 1 | continue
    let (frame, factTerm, callerTerm, fieldTerm) ← withMainContext do
      return (← Term.exprToSyntax proof, ← Term.exprToSyntax fact, ← Term.exprToSyntax caller,
        ← Term.exprToSyntax field)
    let mut fresh : Array (TSyntax `tactic) := #[← `(tactic| assumption)]
    for home in ← loopStructHomes do
      let homeTerm ← withMainContext do Term.exprToSyntax home
      fresh := fresh.push (← `(tactic| exact ($homeTerm).fresh))
    let mut separate : Array (TSyntax `tactic) := #[← `(tactic| assumption)]
    for separation in ← loopSeparations do
      let separationTerm ← withMainContext do Term.exprToSyntax separation
      separate := separate ++
        #[← `(tactic| exact $separationTerm), ← `(tactic| exact Ne.symm $separationTerm)]
    let above ← loopFreshName `fieldAbove
    let carried ← loopFreshName `fieldFrame
    let below ← loopFreshName `fieldBelow
    loopApplyRule (← `(tactic| (
        have $above : ($callerTerm).nextIdentity ≤ ($fieldTerm).allocation := by
          first $[| $fresh:tactic]*
        have $carried := CIL.Safety.LoopFrame.after_spanField $frame $factTerm $above
          fun _ _ _ _ _ slot => by
            have listed := List.mem_of_getElem? slot
            simp at listed
            -- Each remembered byte home the slot may be is rewritten to and separated in turn.
            repeat' (first
              | (obtain ⟨-, same⟩ | listed := listed; rw [same])
              | (obtain ⟨-, same⟩ := listed; rw [same]))
            all_goals first $[| $separate:tactic]*
        have $below := CIL.Safety.storeSpanField_below $factTerm $above)))
      m!"the frame after a span field assignment needs the field to lie in a struct home above \
        the caller's storage and apart from every remembered home:"
    if restate then loopCarryBelow source below
    return true
  return false

/-- Follow any interleaving of pool operations and span field stores back to a known frame. -/
partial def loopCarryFrame (memory : Expr) (restate : Bool := true)
    (path : List Expr := []) : TacticM Bool := do
  if path.contains memory then return false
  let carrySource := fun source => loopCarryFrame source restate (memory :: path)
  if ← loopPoolCarry memory carrySource then return true
  loopSpanFieldCarry memory restate carrySource

/-- Close the postcondition of a method exit at `memory` through the frame `exited`, a goal about
    `leaveFrame exited memory`, with `reading`, the facts the exit reads. A postcondition those
    facts prove is closed. Otherwise, with a frame fact at `memory` and the entry's `setup`, name
    what leaving the frame keeps (`exitConfined`, `exitBelow`), carry the caller-buffer facts to
    the exit memory, and close each conjunct that a hypothesis, a carried `Filled` fact or the
    facts prove; the rest is left as the goal. -/
def loopCloseExit (memory exited : Expr) (reading : Array Term) : TacticM Unit := do
  withMainContext do
  -- Frame cleanup only after the facts fail, since unfolding `leaveFrame` first would hide it
  -- from a supplied fact about the exited frame's memory.
  let closed ← `(tactic| first
    | (simp [$[$reading:term],*]; done)
    | (simp [CIL.Safety.leaveFrame, CIL.NarrowKind.extend, $[$reading:term],*]; done))
  let saved ← saveState
  try
    Term.withoutErrToSorry <| withoutRecover <| evalTactic closed
    return
  catch _ => saved.restore
  evalTactic (← `(tactic| try dsimp only))
  -- The caller may own the rental or struct. Keep the exit goals available in that case.
  try discard <| loopCarryFrame memory (restate := false)
  catch _ => pure ()
  -- A carried frame is a hypothesis of the goal the carry left, so terms are built in its context.
  withMainContext do
  let mut extra : Array Term := #[]
  if let some (frame, frameType) ← loopFrameAt? memory then
    if let some setup ← (argument? frameType 1).bindM loopEntrySetup? then
      let exitConfined ← loopFreshName `exitConfined
      let exitBelow ← loopFreshName `exitBelow
      let frameTerm ← Term.exprToSyntax frame
      let setupTerm ← Term.exprToSyntax setup
      let exited ← Term.exprToSyntax exited
      let left ← saveState
      try
        Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
          obtain ⟨$exitConfined, $exitBelow⟩ :=
            CIL.Safety.LoopFrame.leave $frameTerm $setupTerm $exited))
        loopCarryBelow memory exitBelow
        extra := extra.push exitConfined
      catch _ => left.restore
  withMainContext do
  let simplified ← `(tactic| first
    | (simp [$[$extra:term],*, $[$reading:term],*]; done)
    | (simp [CIL.Safety.leaveFrame, CIL.NarrowKind.extend, $[$extra:term],*,
        $[$reading:term],*]; done))
  -- A carried `Filled` fact proves the contents it starts with.
  loopCloseConjuncts (evalTactic (← `(tactic| with_reducible assumption)) <|>
    loopFilledContents <|> evalTactic simplified)

/-- Take the `ret` a finishing walk fetched, stepping it with `reading`, the facts it reads, and
    close its postcondition through `loopCloseExit`. -/
def loopFinishReturn (fetched : LoopFetched) (reading : Array Term) : TacticM Unit := do
  let some (source, _) ← withMainContext do loopGoalStates (← getMainTarget) | return
  let some parts ← withMainContext do loopStateParts? source | return
  withMainContext do
  let found ← Term.exprToSyntax fetched.found
  let instruction ← Term.exprToSyntax fetched.instruction
  evalTactic (← `(tactic| (
    apply CIL.Safety.loop_terminates_return $found $instruction
    · cil_checked_step_normalized [$[$reading:term],*]
    · rfl)))
  if (← getGoals).isEmpty then return
  loopCloseExit (← entryAt "cil_loop_finish" parts 3) (← entryAt "cil_loop_finish" parts 1)
    reading

/-- Walk a `LoopTerminates` goal as `mode` directs, with the `explicit` facts and those
    `gatherLoopFacts` finds, taking each struct zeroing, field store and numeric local store no
    fact steps through the frame lemmas and regathering the facts after it; a zeroed struct takes
    the first of `layouts` of its size. A finishing walk takes the return through
    `loopFinishReturn`. Fails as `tactic` naming the pc where it cannot go on, unless `raising`,
    when the goal is handed back there. -/
partial def loopWalk (tactic : String) (mode : LoopStepping) (explicit : Array Term)
    (layouts : Array Expr) (footprint : Expr) (stepped : Bool := false) (raising : Bool := false) :
    TacticM Unit := do
  let facts ← gatherLoopFactGroups explicit
  let prepared ← normaliseStepFacts (← `(Lean.Parser.Tactic.optConfig|))
    (#[← `(CIL.truth)] ++ facts.core)
  let stopped ← loopSteps tactic mode facts prepared stepped
    (finishReturn := some loopFinishReturn)
  if (← getGoals).isEmpty then return
  let position ← withMainContext do
    let some (source, _) ← loopGoalStates (← getMainTarget) | return none
    let some parts ← loopStateParts? source | return none
    let some pc := parts[0]? | return none
    literalNat? pc
  -- A goal the walk hands back is not a loop path, or shows its pc as a literal.
  let some _ := position | return
  loopLiteralGoal
  let unwinding ← withMainContext do return loopUnwinding (← getMainTarget)
  let advanceStops : Lean.Name → Bool := fun op =>
    callsCallee op || op == ``CIL.Instruction.ret || (unwinding && loopRaisesOut op)
  let ended := match mode with
    | .resume target => position == some target
    | .advance => stopped.any advanceStops
    | _ => false
  -- The next tactic needs the frame even when the last step reached the stop.
  if let some memory ← withMainContext do
      let some (source, _) ← loopGoalStates (← getMainTarget) | return none
      let some parts ← loopStateParts? source | return none
      return parts[3]? then
    let carried ← try loopCarryFrame memory
      catch error => if ended then pure false else throw error
    if carried && !ended then
      return ← loopWalk tactic mode explicit layouts footprint true raising
  if ended then return
  if ← loopFrameStore facts.core layouts footprint then
    return ← loopWalk tactic mode explicit layouts footprint true raising
  -- A raising walk hands back the instruction it cannot step, which may fault.
  if raising then return
  -- Where the walk stopped is the mode's stop, or a store no frame lemma takes.
  let stops : Lean.Name → Bool := match mode with
    | .finish => (· == ``CIL.Instruction.ret)
    | .advance => advanceStops
    | _ => fun _ => false
  loopStuck tactic facts.all prepared stops

/-- Step a `LoopTerminates` goal through fetched instructions up to the next linked call or return,
    with the optional facts and those `gatherLoopFacts` finds, taking each struct zeroing, field
    store and numeric local store on the way through the frame lemmas. Any other instruction it
    cannot step fails, naming the pc, the instruction, the residual step and the fact missing. -/
syntax "cil_loop_advance" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| cil_loop_advance $[[$facts:term,*]]?) => keepingTag do
    loopWalk "cil_loop_advance" .advance (facts.map (·.getElems) |>.getD #[])
      (← contextLayouts) (← noFootprint)

/-- Establish an exit path and its postcondition without choosing a fuel bound, taking each
    struct zeroing, field store and numeric local store on the way through the frame lemmas. The
    facts are the optional list and those `gatherLoopFacts` finds. At the return it names what
    leaving the frame keeps, `exitConfined` and `exitBelow`, carries the caller-buffer facts to the
    exit memory, closes each conjunct of the postcondition those facts prove, and leaves the
    rest as goals; any other step that cannot be taken fails, naming the pc, the instruction and
    the residual step. -/
syntax "cil_loop_finish" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| cil_loop_finish $[[$facts:term,*]]?) => keepingTag do
    loopWalk "cil_loop_finish" .finish (facts.map (·.getElems) |>.getD #[])
      (← contextLayouts) (← noFootprint)

/-- The tactic that proves a frame side condition after a call: that each callee footprint entry
    lies inside the frame's footprint, or below the caller's watermark, from the `unfold`
    definitions, `facts`, arithmetic and `form` facts of the caller's memory, a hypothesis
    placing a single entry in the frame's footprint, or one stating the condition itself, such
    as `WritableSpan.covered` for a lent span. -/
def loopCallSide (unfold : Array Ident) (facts : Array Term) : TacticM Unit := do
  evalTactic (← `(tactic| first
    | with_reducible assumption
    | (intro _ member
       simp only [List.mem_cons, List.not_mem_nil, or_false] at member
       subst member
       with_reducible assumption)
    | (simp only [$[$unfold:ident],*, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.mem_cons, exists_eq_or_imp, exists_eq_left, forall_eq_or_imp,
        forall_eq, Within, WordField.entry, WordField.address_allocation, WordField.address_offset,
        ReferenceField.entry, ReferenceField.address_allocation, ReferenceField.address_offset,
        Reference.element_allocation, Reference.element_offset, true_and, or_false,
        $[$facts:term],*]
       all_goals first
         | done
         | (and_intros <;> omega)
         | omega
         | exact CIL.Safety.Memory.WellFormed.form_bound (by with_reducible assumption)
             (by with_reducible assumption)
         | cil_caller_allocation)))

/-- Carry the frame fact `frame` at `memory` across a callee confined to its footprint by
    `confined`, whose final memory `formed` proves well formed: carry the caller-buffer facts and
    name the frame at the final memory `framedBase`. Fails as `tactic`, naming the side
    condition, when the callee's footprint is not shown inside the frame's footprint or below the
    caller's watermark. -/
def loopFrameAcross (tactic : String) (memory : Expr) (frame : Term) (confined formed : Ident)
    (unfold : Array Ident) (facts : Array Term) (framedBase : Name) : TacticM Unit := do
  -- Facts about caller buffers at the call's memory follow it across the call.
  loopCarryConfined memory confined (← `(($frame).wellFormed)) unfold
  let framed ← loopFreshName framedBase
  let [main] ← getGoals | throwError "{tactic}: expected one continuation"
  let sides ← Tactic.run main <| Term.withoutErrToSorry <| withoutRecover <| evalTactic
    (← `(tactic| have $framed := CIL.Safety.LoopFrame.after_confined $frame $confined $formed
      ?_ ?_))
  let continued :: conditions := sides | throwError "{tactic}: no continuation"
  let names := #["inside the frame's footprint", "below the caller's watermark"]
  for (side, index) in conditions.zipIdx do
    let open_ ← try Tactic.run side <| Term.withoutErrToSorry <| withoutRecover <|
        loopCallSide unfold facts
      catch _ => pure [side]
    unless open_.isEmpty do
      let goal ← instantiateMVars (← side.getType)
      let condition ← entryAt tactic names index
      throwError "{tactic}: the frame after the call needs each callee footprint entry \
        {condition}, which the facts do not prove:{indentExpr goal}\nState the arithmetic \
        it needs, or a `form` fact of the caller's memory for its reference, in the context or \
        the fact list."
  setGoals [continued]
  evalTactic (← `(tactic| try simp only [List.set, CIL.Safety.localResult] at $framed:ident))

/-- Continue a call's `LoopTerminates` continuation with its results and the frame after it:
    names the returned memory, the contract's output (substituted where the postcondition states
    it, unless `keep`), the callee's `WellFormed` (`calledFormed`) and, when the call's memory
    has a frame fact, the frame at the returned memory
    (`calledFrame`), carrying the caller-buffer facts across the call. Fails naming the side
    condition when the callee's footprint is not shown inside the frame's. -/
def loopCallContinue (contract : Expr) (memory : Expr) (facts : Array Term)
    (keep : Bool := false) : TacticM Unit := withMainContext do
  let called ← loopFreshName `called
  let invoked ← loopFreshName `invoked
  let confined ← loopFreshName `confined
  let output ← loopFreshName `output
  let returned ← loopFreshName `returned
  -- The call's facts are selected from its `CallResult` by name and stated under their own.
  evalTactic (← `(tactic| (
    intro $called:ident $output:ident call
    obtain ⟨_, $invoked:ident⟩ := CIL.Safety.CallResult.invoked call
    have $confined:ident := CIL.Safety.CallResult.framed call
    have $returned:ident := CIL.Safety.CallResult.post call
    clear call)))
  withMainContext do
    if let some produced := (← getLCtx).findFromUserName? called.getId then
      recordWalkVariable produced.fvarId
  let unfold : Array Ident := match contract.getAppFn.constName? with
    | some name => #[mkIdent (`_root_ ++ name)]
    | none => #[]
  unless unfold.isEmpty do
    evalTactic (← `(tactic|
      try dsimp only [$[$unfold:ident],*] at $returned:ident $confined:ident ⊢))
  unless keep do evalTactic (← `(tactic| try subst $output:ident))
  let some (proof, _) ← loopFrameAt? memory | return
  let frame ← Term.exprToSyntax proof
  let formed ← loopFreshName `calledFormed
  evalTactic (← `(tactic| have $formed := CIL.Safety.invoke_preserves_wellFormed _ _ _ _ _ _ _
    ($frame).wellFormed $invoked))
  loopFrameAcross "cil_loop_call" memory frame confined formed unfold facts `calledFrame

/-- Apply `holds`, the callee's contract at `input`, at the fetched loop call or at a
    `bind_call` site, with the optional facts and those `gatherLoopFacts` finds. The
    precondition is left as a goal unless `trivial` or a hypothesis proves it; the continuation
    follows the call with its results and the frame after it, as `loopCallContinue` names them.
    Fails naming the pc and instruction when the goal is not at a call, the fact an argument
    check needs when the call does not step, the contract's arguments and the stack when they
    differ, and the side condition when the frame after the call cannot be proved. With
    `keeping`, the output stays a named variable even when the postcondition states it as an
    equation, so a later term may name it `output`. -/
syntax "cil_loop_call" (&" keeping")? term:max term:max (" at " ident)? (" [" term,* "]")? : tactic

/-- The contract a `MethodContract.Holds` proof's type names, and the tag of its callee's
    precondition (`preconditionTag`). -/
def loopHeldContract (holds : Term) : TacticM (Expr × Name) := withMainContext do
  -- A projection such as `summary.holds` types its contract by an assigned metavariable.
  let type ← whnfR (← instantiateMVars (← inferType (← Term.elabTerm holds none)))
  let contract ← if type.isAppOf ``MethodContract.Holds || type.isAppOf ``UnwindContract.Holds then
      argumentAt "cil_loop_call" type 2
    else pure type
  return (contract, preconditionTag type)

/-- Fail for a call `cil_loop_call` could not cross at `position`: naming the missing fact when
    the step's argument checks do not reduce, and otherwise the contract's arguments for `input`
    beside the stack. -/
def loopCallFailure (holds input : Term) (facts : Array Term) (position : Nat)
    (stack : Expr) : TacticM Unit := withMainContext do
  let saved ← saveState
  -- The facts are normalised first, so the fetched step's context has them.
  let prepared ← normaliseStepFacts (← `(Lean.Parser.Tactic.optConfig|))
    (#[← `(CIL.truth)] ++ facts)
  let fetched ← observing? (loopFetch facts)
  let some { op, unlinkedCall, step, .. } := fetched
    | saved.restore
      throwError "cil_loop_call: cannot fetch the instruction at pc {position}"
  if unlinkedCall then
    saved.restore
    throwError "cil_loop_call: pc {position} has no callee link; step it with `cil_loop_advance`"
  unless ((← whnfR op).getAppFn.constName?.map callsCallee).getD false do
    saved.restore
    throwError "cil_loop_call: pc {position} is {op}, not a call; step to the call first with \
      `cil_loop_advance`"
  let residual ← stepResidual step prepared
  saved.restore
  -- A call whose step still mentions a check is stuck on a fact, not on the contract.
  if let some goals := residual then
    let checking := goals.any fun goal => (goal.find? fun term =>
      [``form, ``formValue, ``checkedValue, ``SpanView.validate, ``add, ``loadLocal].any
        term.isConstOf).isSome
    if checking then
      throwError "cil_loop_call: the call at pc {position} ({op}) does not step: its argument \
        checks reduce to\
        {indentD (MessageData.joinSep (goals.toList.map (m!"{loopLiteralSums ·}")) "\n")}\n\
        Supply {← loopMissingHint goals}."
  let (contract, _) ← loopHeldContract holds
  let wanted ← withMainContext do
    let inputExpr ← Term.elabTerm input none
    -- The contract's argument list, reduced as far as its definition goes.
    withTransparency .default <| reduce (skipTypes := true)
      (← instantiateMVars (← mkAppM ``MethodContract.args #[contract, inputExpr]))
  throwError "cil_loop_call: the call at pc {position} ({op}) does not take the contract's \
    arguments for this input, or is not the named site. The contract passes\
    {indentExpr (loopLiteralSums wanted)}\n\
    and the stack holds{indentExpr (loopLiteralSums stack)}"

elab_rules : tactic
  | `(tactic| cil_loop_call $[keeping%$keeping]? $holds $input $[at $site:ident]?
      $[[$facts:term,*]]?) =>
    keepingTag do
    let explicit := facts.map (·.getElems) |>.getD #[]
    let groups ← gatherLoopFactGroups explicit
    -- The call checks its arguments, so it reads the reference facts besides the core.
    let references ← assertLoopFacts `callerFact groups.references groups.known
    let facts := groups.core ++ references
    let prepared ← normaliseStepFacts (← `(Lean.Parser.Tactic.optConfig|))
      (#[← `(CIL.truth)] ++ facts)
    let instruction : Term ← match site with
      | some site => pure ⟨(mkIdent (site.getId ++ `call)).raw⟩
      | none => `(by cil_lookup [$[$facts:term],*])
    let some (source, _) ← withMainContext do loopGoalStates (← getMainTarget)
      | throwError "cil_loop_call: expected a `LoopTerminates` or `LoopUnwinds` goal\
          {← obligationNote}"
    let some #[pc, _, stack, memory] ← withMainContext do loopStateParts? source
      | throwError "cil_loop_call: the source state does not reduce to a literal state"
    let unwinding ← withMainContext do return loopUnwinding (← getMainTarget)
    let saved ← saveState
    try
      let apply ← if unwinding then
          `(tactic| refine CIL.Safety.loop_unwinds_call $holds $input
            (by cil_lookup [$[$facts:term],*]) $instruction
            (by cil_checked_step_normalized [$[$prepared:term],*]) (by rfl) ?_ ?_)
        else `(tactic| refine CIL.Safety.loop_terminates_call $holds $input
          (by cil_lookup [$[$facts:term],*]) $instruction
          (by cil_checked_step_normalized [$[$prepared:term],*]) (by rfl) ?_ ?_)
      Term.withoutErrToSorry <| withoutRecover <| evalTactic apply
    catch error =>
      saved.restore
      let some position ← withMainContext do literalNat? pc | throw error
      loopCallFailure holds input groups.all position stack
    let (contract, precondition) ← loopHeldContract holds
    let [permitted, continuation] ← getGoals
      | throwError "cil_loop_call: expected the precondition and the continuation"
    setGoals [continuation]
    loopCallContinue contract memory explicit keeping.isSome
    let remaining ← getGoals
    let unfold : Array Ident := match contract.getAppFn.constName? with
      | some name => #[mkIdent (`_root_ ++ name)]
      | none => #[]
    let open_ ← Tactic.run permitted (evalTactic (← `(tactic| (
      try dsimp only [$[$unfold:ident],*]
      try first | trivial | assumption))))
    for goal in open_ do goal.setTag precondition
    setGoals (open_ ++ remaining)

/-- Close `goal`, a head state's frame, with a frame fact at the reached memory: one of its type,
    or one whose span and reference slots differ from it, through `LoopFrame.set_local`. -/
def loopCloseHeadFrame (goal : MVarId) : TacticM Bool := goal.withContext do
  let wanted ← instantiateMVars (← goal.getType)
  let footprint := wanted.consumeMData.getAppArgs[0]?.getD (mkConst ``List.nil)
  let frames ← loopFrameFacts footprint
  for (proof, _) in frames do
    let attempt ← saveState
    if ← isDefEq (← inferType proof) wanted then
      goal.assign proof
      return true
    attempt.restore
  let some wantedList := argument? wanted.consumeMData 4 | return false
  let wantedSlots := (← listEntries wantedList).map (·.2)
  if wantedSlots.isEmpty then return false
  for (proof, type) in frames do
    let some haveList := argument? type 4 | continue
    let haveSlots := (← listEntries haveList).map (·.2)
    unless haveSlots.size == wantedSlots.size do continue
    let mut term ← Term.exprToSyntax proof
    let mut usable := true
    for ((slot, other), index) in (wantedSlots.zip haveSlots).zipIdx do
      if ← withNewMCtxDepth (isDefEq slot other) then continue
      if (← whnf slot).isAppOf ``LocalSlot.bytes || (← whnf other).isAppOf ``LocalSlot.bytes then
        usable := false
        break
      let slotTerm ← Term.exprToSyntax slot
      term ← `(CIL.Safety.LoopFrame.set_local $term $(quote index) $slotTerm)
    unless usable do continue
    let attempt ← saveState
    try
      let value ← Term.withoutErrToSorry <| Term.elabTermEnsuringType term wanted
      Term.synthesizeSyntheticMVarsNoPostponing
      let value ← instantiateMVars value
      if value.hasExprMVar then throwError "the frame is not closed"
      goal.assign value
      return true
    catch _ => attempt.restore
  return false

/-- Step a `LoopTerminates` goal to the loop head of `hypothesis`, a statement that every head
    state of the loop (meeting its conditions) terminates, with the optional facts and those
    `gatherLoopFacts` finds, taking each struct zeroing, field store and numeric local store on
    the way through the frame lemmas, and apply `hypothesis` at the state with loop values
    `values`, the reached memory and its frame. Leaves the hypothesis's conditions, tagged by
    `recurseConditionTags`, such as `invariant` and `measure`. Fails naming the pc where it
    cannot step, and the reached state when it is not the head's at `values`. -/
syntax "cil_loop_recurse " term:max term:max (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| cil_loop_recurse $hypothesis $values $[[$facts:term,*]]?) => do
    let (target, layouts, footprint, conditions) ← withMainContext do
      let type ← instantiateMVars (← inferType (← Term.elabTerm hypothesis none))
      let (premises, _, conclusion) ← forallMetaTelescopeReducing type
      let some (state, _) ← loopGoalStates conclusion
        | throwError "cil_loop_recurse: {hypothesis} does not conclude `LoopTerminates`"
      let some parts ← loopStateParts? state
        | throwError "cil_loop_recurse: the head state of {hypothesis} is not a literal state"
      let headPc ← entryAt "cil_loop_recurse" parts 0
      let some target ← literalNat? headPc
        | throwError "cil_loop_recurse: the head pc of {hypothesis} is not a literal"
      let some head := premises[0]? | throwError "cil_loop_recurse: {hypothesis} takes no state"
      let stateType ← whnf (← inferType head)
      let footprint ← if stateType.isAppOfArity ``FrameState 6 then
          argumentAt "cil_loop_recurse" stateType 0
        else mkAppOptM ``List.nil #[← mkAppM ``Prod #[mkConst ``Reference, mkConst ``Nat]]
      let layouts := encodedLayouts (← instantiateMVars (← whnfR stateType)) ++
        encodedLayouts type
      return (target, layouts, footprint, premises.size - 1)
    loopWalk "cil_loop_recurse" (.resume target) (facts.map (·.getElems) |>.getD #[]) layouts
      footprint
    let tags := recurseConditionTags conditions
    let holeNames ← (List.range tags.size).toArray.mapM fun index =>
      MonadQuotation.addMacroScope (Name.mkSimple s!"condition{index}")
    let holes : Array Term ← holeNames.mapM fun name => `(?$(mkIdent name))
    let (reached, memory) ← withMainContext do
      let reached ← instantiateMVars (← getMainTarget)
      let some (source, _) ← loopGoalStates reached
        | throwError "cil_loop_recurse: expected a `LoopTerminates` goal{← obligationNote}"
      let some parts ← loopStateParts? source
        | throwError "cil_loop_recurse: the reached state is not a literal state"
      return (reached, ← entryAt "cil_loop_recurse" parts 3)
    -- The reached state names memories the walk introduced, so it is printed in the goal's context.
    let mismatch (error : Exception) : TacticM Unit := withMainContext do
      throwError "cil_loop_recurse: the reached state is not the head of {hypothesis} at \
        {values}:{indentExpr (loopLiteralSums reached)}\n{error.toMessageData}"
    let saved ← saveState
    let memoryTerm ← withMainContext do Term.exprToSyntax memory
    let framed ← `(?headFrame)
    let applied ← `(tactic| refine $hypothesis ⟨$values, $memoryTerm, $framed⟩ $holes*)
    try Term.withoutErrToSorry <| withoutRecover <| evalTactic applied
    catch error => saved.restore; mismatch error
    -- The head's frame is the frame fact at the reached memory, up to its remembered values.
    let goals ← getGoals
    let some frameGoal ← goals.findM? fun goal => do
        return (← goal.getTag).eraseMacroScopes == `headFrame
      | throwError "cil_loop_recurse: the head state of {hypothesis} carries no frame"
    unless ← loopCloseHeadFrame frameGoal do
      let wanted ← frameGoal.withContext do instantiateMVars (← frameGoal.getType)
      throwError "cil_loop_recurse: no frame fact at the reached memory is the head's frame:\
        {indentExpr (loopLiteralSums wanted)}"
    setGoals (goals.filter (· != frameGoal))
    for goal in goals do
      if let some tag := (holeNames.idxOf? (← goal.getTag)).bind fun index => tags[index]? then
        goal.setTag tag

/-- The body of the method a fetched instruction belongs to, read from its lookup proof. -/
def loopFetchedBody (tactic : String) (fetched : LoopFetched) : MetaM Expr := do
  let some (_, _, found) := (← instantiateMVars (← inferType fetched.found)).consumeMData.eq?
    | throwError "{tactic}: unexpected method lookup"
  let some body := lastArgument? found | throwError "{tactic}: unexpected method lookup"
  return body

/-- How an exception raised at `pc` of `body` leaves it: `none` when no clause protects `pc`, and
    the index, handler start and `finallyAt` fact of the finally handler it enters when the
    innermost protecting clause is a finally. Fails for a catch clause, or a body or pc that is not
    closed. -/
def loopRaiseRoute (tactic : String) (body pc : Expr) : MetaM (Option (Nat × Nat × Expr)) := do
  let unprotected := mkApp2 (mkConst ``CIL.Method.unprotectedAt) body pc
  let unprotected ← instantiateMVars unprotected
  if unprotected.hasFVar || unprotected.hasMVar then
    throwError "{tactic}: the method body or pc is not closed, so its exception clauses cannot be \
      read:{indentExpr unprotected}"
  if (← withDefault <| whnf unprotected).isConstOf ``Bool.true then return none
  let read := mkApp2 (mkConst ``CIL.Method.finallyAt) body pc
  let some (some pair) ← closedOption? read
    | throwError "{tactic}: the innermost clause protecting pc {pc} is not a finally clause; a \
        catch handler is outside the unwinding rules"
  let some (index, start) ← closedNatPair? pair
    | throwError "{tactic}: the finally handler protecting pc {pc} does not evaluate"
  return some (index, start, ← evaluatedFact read (natPairSome index start))

/-- Write the frame of a goal that has just entered a finally handler literally, filtering the
    resumptions the exception abandons out of an empty list. -/
def loopEnteredFrame : TacticM Unit := do
  evalTactic (← `(tactic|
    try dsimp only [CIL.Safety.exitHandlers, CIL.Safety.thrownReference, List.filter_nil]))

/-- The frame and memory of the `leaveFrame` an exit goal is about. -/
def loopExitParts? (target : Expr) : MetaM (Option (Expr × Expr)) := do
  let target ← instantiateMVars target
  let some leaving := target.find? (·.isAppOfArity ``leaveFrame 2) | return none
  let #[exited, memory] := leaving.getAppArgs | return none
  return some (exited, memory)

/-- An unwinding postcondition may ignore the memory left by the frame. -/
def loopUnwoundExit (reading : Array Term) : TacticM Unit := do
  evalTactic (← `(tactic| try dsimp only))
  if (← getGoals).isEmpty then return
  let some (exited, memory) ← withMainContext do loopExitParts? (← getMainTarget)
    | loopCloseConjuncts (evalTactic (← `(tactic| first
        | with_reducible assumption
        | (simp [$[$reading:term],*]; done))))
  loopCloseExit memory exited reading

/-- Walk a `LoopUnwinds` goal as `cil_loop_unwind` does. An instruction the walk cannot step is
    taken as a raise when it faults with a CLR exception; otherwise the walk's failure stands. -/
partial def loopUnwind (explicit : Array Term) (layouts : Array Expr) : TacticM Unit := do
  loopWalk "cil_loop_unwind" .advance explicit layouts (← noFootprint) (raising := true)
  if (← getGoals).isEmpty then return
  let groups ← gatherLoopFactGroups explicit
  let prepared ← normaliseStepFacts (← `(Lean.Parser.Tactic.optConfig|))
    (#[← `(CIL.truth)] ++ groups.core)
  let some (source, _) ← withMainContext do loopGoalStates (← getMainTarget) | return
  let some #[pc, _, _, _] ← withMainContext do loopStateParts? source | return
  let saved ← saveState
  let fetched ← try loopFetch groups.core catch error =>
    saved.restore
    throwError "cil_loop_unwind: cannot fetch the instruction at pc {pc}: {error.toMessageData}"
  saved.restore
  let op := ((← whnfR fetched.op).getAppFn.constName?).getD Name.anonymous
  -- A call is left for `cil_loop_call` or `cil_loop_raise`.
  if callsCallee op then return
  -- Why the walk could not step the instruction, for a raise it does not take either.
  let stuck : TacticM MessageData := do
    if loopRaisesOut op then return m!"cil_loop_unwind: at pc {pc} ({fetched.op})"
    let blocked ← saveState
    try
      loopStuck "cil_loop_unwind" groups.all prepared fun _ => false
      blocked.restore
      return m!"cil_loop_unwind: at pc {pc} ({fetched.op})"
    catch error =>
      blocked.restore
      return error.toMessageData
  if op == ``CIL.Instruction.ret then
    throwError "{← stuck}\nA return does not raise; this path does not unwind."
  let body ← loopFetchedBody "cil_loop_unwind" fetched
  let route ← withMainContext do loopRaiseRoute "cil_loop_unwind" body pc
  let (found, instruction) ← withMainContext do
    return (← Term.exprToSyntax fetched.found, ← Term.exprToSyntax fetched.instruction)
  -- An `endfinally` raises its recorded exception again; any other instruction faults.
  let faults := op != ``CIL.Instruction.endfinally
  let faulting ← `(by first | rfl | cil_checked_step_normalized [$[$prepared:term],*])
  let raising ← `(by cil_checked_step_normalized [$[$prepared:term],*])
  let apply ← match route, faults with
    | none, true => `(tactic| refine CIL.Safety.loop_unwinds_fault $found $instruction
        $faulting (by rfl) ?_ (by rfl))
    | none, false => `(tactic| refine CIL.Safety.loop_unwinds_raise $found $instruction
        $raising (by first | rfl | assumption) ?_ (by rfl))
    | some (_, _, entered), true => do
      let entered ← withMainContext do Term.exprToSyntax entered
      `(tactic| refine CIL.Safety.loop_unwinds_fault_finally $found $instruction $faulting
        (by rfl) $entered ?_)
    | some (_, _, entered), false => do
      let entered ← withMainContext do Term.exprToSyntax entered
      `(tactic| refine CIL.Safety.loop_unwinds_raise_finally $found $instruction $raising
        (by first | rfl | assumption) $entered ?_)
  loopApplyRule apply m!"{← stuck}\nTaken as a raise, it does not raise an exception the goal \
    names:"
  match route with
  | none => loopUnwoundExit (explicit ++ prepared)
  | some _ =>
    loopEnteredFrame
    loopUnwind explicit layouts

/-- Walk a `LoopUnwinds` goal, a path that raises out of the method, as `cil_loop_advance` does,
    up to a linked call, which is left for `cil_loop_call` or `cil_loop_raise`. At a `throw`, an
    instruction that faults with a CLR exception or an `endfinally` that raises its recorded
    exception again, take the raise: into the finally handler of the innermost clause protecting
    it, continuing there, or out of the method. At the exit it closes the predicate of the
    unwound memory as `cil_loop_finish` closes a postcondition, naming what leaving the frame
    keeps, `exitConfined` and `exitBelow`, and leaving the conjuncts the facts do not prove as
    goals. Fails naming the pc at a raise into a catch handler or of an exception the goal does
    not name. -/
syntax "cil_loop_unwind" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| cil_loop_unwind $[[$facts:term,*]]?) => keepingTag do
    let unwinding ← withMainContext do return loopUnwinding (← getMainTarget)
    unless unwinding do
      throwError "cil_loop_unwind: expected a `LoopUnwinds` goal{← obligationNote}"
    loopUnwind (facts.map (·.getElems) |>.getD #[]) (← contextLayouts)

/-- Cross a call whose callee raises, by `holds`, its `UnwindContract` at `input`, at the
    fetched loop call or at a `bind_call` site, in a `LoopUnwinds` goal. The precondition and
    the `raises` equation are left as goals unless a hypothesis or evaluation proves them. Where
    the call's innermost protecting clause is a finally, the walk continues in its handler with
    these names in context: the callee's unwound memory `unwound`, the raise's location
    `raisedAt` and object `raisedObject`, the contract's footprint fact `unwoundConfined` and
    unwound clause `unwoundPost`, unfolded, the memory's `WellFormed` (`unwoundFormed`), the
    exception the raise names (`raisedThrown`) and the frame at `unwound` (`unwoundFrame`). Where
    no clause protects it, the exception leaves the method, and the predicate of the unwound
    memory is closed as `cil_loop_unwind` closes it. -/
syntax "cil_loop_raise" term:max term:max (" at " ident)? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| cil_loop_raise $holds $input $[at $site:ident]? $[[$facts:term,*]]?) =>
    keepingTag do
    let explicit := facts.map (·.getElems) |>.getD #[]
    let unwinding ← withMainContext do return loopUnwinding (← getMainTarget)
    unless unwinding do
      throwError "cil_loop_raise: expected a `LoopUnwinds` goal{← obligationNote}"
    let groups ← gatherLoopFactGroups explicit
    -- The call checks its arguments, so it reads the reference facts besides the core.
    let references ← assertLoopFacts `callerFact groups.references groups.known
    let facts := groups.core ++ references
    let prepared ← normaliseStepFacts (← `(Lean.Parser.Tactic.optConfig|))
      (#[← `(CIL.truth)] ++ facts)
    let instruction : Term ← match site with
      | some site => pure ⟨(mkIdent (site.getId ++ `call)).raw⟩
      | none => `(by cil_lookup [$[$facts:term],*])
    let some (source, _) ← withMainContext do loopGoalStates (← getMainTarget)
      | throwError "cil_loop_raise: expected a `LoopUnwinds` goal"
    let some #[pc, _, _, memory] ← withMainContext do loopStateParts? source
      | throwError "cil_loop_raise: the source state does not reduce to a literal state"
    let saved ← saveState
    let fetched ← try loopFetch facts catch error =>
      saved.restore
      throwError "cil_loop_raise: cannot fetch the instruction at pc {pc}: {error.toMessageData}"
    saved.restore
    let body ← loopFetchedBody "cil_loop_raise" fetched
    let route ← withMainContext do loopRaiseRoute "cil_loop_raise" body pc
    let frame? ← loopFrameClosed? memory
    let formed : Term ← match frame? with
      | some (frame, _) => do
        let frame ← withMainContext do Term.exprToSyntax frame
        `(($frame).wellFormed)
      | none => `(?wellFormed)
    let (contract, precondition) ← loopHeldContract holds
    let unfold : Array Ident := match contract.getAppFn.constName? with
      | some name => #[mkIdent (`_root_ ++ name)]
      | none => #[]
    let lookup ← `(by cil_lookup [$[$facts:term],*])
    let stepping ← `(by cil_checked_step_normalized [$[$prepared:term],*])
    let apply ← match route with
      | none => `(tactic| refine CIL.Safety.loop_unwinds_call_raises $holds $input $lookup
          $instruction $stepping (by rfl) ?precondition ?raises $formed ?_ (by rfl))
      | some (_, _, entered) => do
        let entered ← withMainContext do Term.exprToSyntax entered
        -- A throw in the handler can replace the exception that entered it.
        let exception ← withMainContext do
          let contract ← Term.exprToSyntax contract
          let memory ← Term.exprToSyntax memory
          let raises ← Term.elabTerm (← `(($contract).raises $input $memory)) none
          let value ← withDefault <| whnf (← instantiateMVars raises)
          match_expr value with
          | Option.some _ payload => Term.exprToSyntax payload
          | _ =>
            let target := (← instantiateMVars (← getMainTarget)).consumeMData
            Term.exprToSyntax (← argumentAt "cil_loop_raise" target 3)
        `(tactic| refine CIL.Safety.loop_unwinds_call_finally (raisedException := $exception)
          $holds $input $lookup $instruction $stepping (by rfl) ?precondition ?raises $formed
          $entered ?_)
    loopApplyRule apply m!"cil_loop_raise: the call at pc {pc} does not cross through the \
      contract:"
    let goals ← getGoals
    let some continuation ← goals.findM? fun goal => do
        return (obligationOf? (← goal.getTag)).isNone
      | throwError "cil_loop_raise: no continuation"
    let obligations := goals.filter (· != continuation)
    setGoals [continuation]
    let unwound ← loopFreshName `unwound
    let confined ← loopFreshName `unwoundConfined
    let post ← loopFreshName `unwoundPost
    let unwoundFormed ← loopFreshName `unwoundFormed
    match route with
    | none =>
      evalTactic (← `(tactic| intro $unwound:ident $confined:ident $post:ident
        $unwoundFormed:ident))
    | some _ =>
      let location ← loopFreshName `raisedAt
      let object ← loopFreshName `raisedObject
      let thrown ← loopFreshName `raisedThrown
      evalTactic (← `(tactic| intro $unwound:ident $location:ident $object:ident
        $confined:ident $post:ident $unwoundFormed:ident $thrown:ident))
    withMainContext do
      if let some produced := (← getLCtx).findFromUserName? unwound.getId then
        recordWalkVariable produced.fvarId
    unless unfold.isEmpty do
      evalTactic (← `(tactic|
        try dsimp only [$[$unfold:ident],*] at $post:ident $confined:ident))
    if let some (frame, _) := frame? then
      let frame ← withMainContext do Term.exprToSyntax frame
      loopFrameAcross "cil_loop_raise" memory frame confined unwoundFormed unfold explicit
        `unwoundFrame
    match route with
    | none => loopUnwoundExit (explicit ++ prepared)
    | some _ => loopEnteredFrame
    let remaining ← getGoals
    let mut open_ := #[]
    for goal in obligations do
      let closed ← Tactic.run goal (evalTactic (← `(tactic| (
        try dsimp only [$[$unfold:ident],*]
        try first | rfl | trivial | assumption))))
      open_ := open_ ++ closed
    setGoals (open_.toList ++ remaining)
    nameObligations precondition

end CIL.Safety
