import CIL.Safety.LocalSnapshots
import CIL.Safety.LoopFrameSteps
import CIL.Safety.CallingTransport
import CIL.Safety.StaticInstructionWorld
import CIL.Safety.StaticReferences
import CIL.Safety.StaticMemoryBelow
import CIL.Safety.ExecutionStaticWorld
import CIL.Safety.LocalCalls
import CIL.Safety.ConstructContract
import CIL.TermAccess

/-!
# Checked stepping with remembered locals

The optional snapshot forms of `cil_checked_steps` and `cil_contract_steps` carry
`LocalSnapshots` through numeric local stores and use them for loads. Importing this module
enables these forms without requiring snapshot support in the ordinary tactics' dependencies.
A store names the memory it produces and the evidence about it, and the contract form restates
the caller facts of the context at that memory, as the loop tactics of
`CIL.Safety.LoopFrameSteps` do, and prepares its step facts again there. The contract form also
stops after a step count.
-/

namespace CIL.Safety

/-- Writing bytes keeps every declared local's writable home and slot identity. -/
theorem CompleteWritableHomes.after_write {before after : Memory} {lower : Nat} {kinds slots}
    (homes : CompleteWritableHomes before lower kinds slots)
    {reference : Reference} {bytes : List (BitVec 8)} {alignment : Nat}
    (written : write before reference bytes alignment = .ok after) :
    CompleteWritableHomes after lower kinds slots :=
  ⟨homes.writable.after_write written, homes.complete⟩

#print axioms CompleteWritableHomes.after_write

/-- A writable byte slot lies between the homes' lower bound and the next allocation. -/
private theorem snapshot_home_bound {memory : Memory} {lower : Nat} {kinds slots}
    (homes : WritableHomes memory lower kinds slots) (formed : memory.WellFormed)
    (index : Nat) (kind : CIL.LocalKind) (home : Reference)
    (slot : slots[index]? = some (.bytes kind home)) : lower ≤ memory.nextIdentity :=
  Nat.le_trans (homes.home_bound index kind home slot)
    (Nat.le_of_lt (formed.access_bound (homes.writable_at slot)))

#print axioms snapshot_home_bound

/-- Any memory-preserving extension (`MemoryBelow before.nextIdentity before after`) keeps every
    writable home in `before` writable in `after`. -/
theorem WritableHomes.after_below {before after : Memory} {lower : Nat} {kinds slots}
    (homes : WritableHomes before lower kinds slots)
    (formed : before.WellFormed)
    (kept : MemoryBelow before.nextIdentity before after) :
    WritableHomes after lower kinds slots := by
  induction homes with
  | nil lower => exact .nil lower
  | cons reference kind fresh writable tail ih =>
    have old := formed.access_bound writable
    exact .cons reference kind fresh ((kept.access reference old _ 1 true).trans writable) ih
  | skip notHome tail ih => exact .skip notHome ih

#print axioms WritableHomes.after_below

/-- Any memory-preserving extension (`MemoryBelow before.nextIdentity before after`) keeps every
    complete writable home list writable in `after`. -/
theorem CompleteWritableHomes.after_below {before after : Memory} {lower : Nat} {kinds slots}
    (homes : CompleteWritableHomes before lower kinds slots)
    (formed : before.WellFormed)
    (kept : MemoryBelow before.nextIdentity before after) :
    CompleteWritableHomes after lower kinds slots :=
  ⟨homes.writable.after_below formed kept, homes.complete⟩

#print axioms CompleteWritableHomes.after_below

/-- A successful write preserves every previously justified access, including another home. -/
theorem snapshot_access_after_write {before after : Memory} {target reference : Reference}
    {bytes : List (BitVec 8)} {writeAlignment width alignment : Nat} {writing : Bool}
    (ready : access before reference width alignment writing = .ok ())
    (written : write before target bytes writeAlignment = .ok after) :
    access after reference width alignment writing = .ok () := by
  obtain ⟨allocation, requirements⟩ := access_requirements ready
  exact (requirements.after_write written).access

#print axioms snapshot_access_after_write

/-- A successful write preserves every previously formed reference, including any local home. -/
theorem snapshot_form_after_write {before after : Memory} {target reference : Reference}
    {bytes : List (BitVec 8)} {writeAlignment : Nat}
    (formed : form before reference = .ok reference)
    (written : write before target bytes writeAlignment = .ok after) :
    form after reference = .ok reference := by
  simp only [form, liveAllocation, write_allocations _ _ _ _ _ written]
  exact formed

#print axioms snapshot_form_after_write

/-- Leading slots without a byte home keep the homes after them writable above the same
    bound; each such slot is declared as a reference. -/
theorem WritableHomes.after_skipped {memory : Memory} {lower : Nat} {kinds slots}
    (homes : WritableHomes memory lower kinds slots) (skipped : List LocalSlot)
    (notHomes : ∀ slot ∈ skipped, ∀ stored reference, slot ≠ .bytes stored reference) :
    WritableHomes memory lower
      (skipped.map (fun _ => CIL.LocalKind.reference) ++ kinds) (skipped ++ slots) := by
  induction skipped with
  | nil => exact homes
  | cons slot rest continued =>
    exact .skip (notHomes slot (by simp))
      (continued fun other member => notHomes other (by simp [member]))

#print axioms WritableHomes.after_skipped

/-- A declared local's home stays writable in a later memory that retains the access of the
    memory the homes were stated in, and is found past `skipped` leading slots. -/
theorem CompleteWritableHomes.home_retained {entered current : Memory} {lower watermark : Nat}
    {kinds slots} (homes : CompleteWritableHomes entered lower kinds slots)
    (formed : entered.WellFormed) (retained : AccessBelow watermark entered current)
    (old : entered.nextIdentity ≤ watermark) (skipped : List LocalSlot) (index : Nat)
    (kind : CIL.LocalKind) (specified : kinds[index]? = some kind) :
    ∃ reference, (skipped ++ slots)[skipped.length + index]? = some (.bytes kind reference) ∧
      lower ≤ reference.allocation ∧
      access current reference (localWidth kind) 1 true = .ok () := by
  obtain ⟨reference, slot, bound, ready⟩ := homes.home_at index kind specified
  refine ⟨reference, ?_, bound,
    retained.access ready (Nat.lt_of_lt_of_le (formed.access_bound ready) old)⟩
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact slot

#print axioms CompleteWritableHomes.home_retained

/-- A numeric store whose step is already known, to the memory `after`, gives the evidence of
    `LocalSnapshots.store` about that memory. -/
theorem LocalSnapshots.store_at {body : CIL.Method} {pc index target : Nat}
    {args stack values : List Value} {frame nextFrame : Frame} {entered memory after : Memory}
    {boundary : Nat} {kinds} {known : Nat → Option CIL.Value}
    (snapshots : LocalSnapshots memory frame.locals known)
    (homes : WritableHomes entered boundary kinds frame.locals) (formed : memory.WellFormed)
    (kind : CIL.LocalKind) (home : Reference) (value : CIL.Value) (number : Nat)
    (fits : localNumber kind value = .ok number)
    (slot : frame.locals[index]? = some (.bytes kind home))
    (ready : access memory home (localWidth kind) 1 true = .ok ())
    (stored : step body (.stloc index) pc args frame (.scalar value :: stack) memory =
      .ok (.next target values nextFrame after)) :
    LocalSnapshots after frame.locals (rememberLocal known index (localResult kind value)) ∧
      after.WellFormed ∧ MemoryBelow boundary memory after ∧
      AccessBelow memory.nextIdentity memory after ∧
      write memory home (numberBytes number (localWidth kind)) 1 = .ok after := by
  obtain ⟨result, stepped, remembered, wellFormed, below, retained, written⟩ :=
    snapshots.store (body := body) (pc := pc) (args := args) (stack := stack) homes formed
      kind home value number fits slot ready
  rw [stepped] at stored
  cases stored
  exact ⟨remembered, wellFormed, below, retained, written⟩

#print axioms LocalSnapshots.store_at

/-- Any write to an allocation below `boundary` leaves every local snapshot whose home is
    tracked by `WritableHomes` at or above `boundary` untouched. -/
theorem LocalSnapshots.after_write_below {entered before after : Memory}
    {boundary : Nat} {kinds slots} {known : Nat → Option CIL.Value}
    {target : Reference} {bytes : List (BitVec 8)} {alignment : Nat}
    (snapshots : LocalSnapshots before slots known)
    (homes : WritableHomes entered boundary kinds slots)
    (written : write before target bytes alignment = .ok after)
    (older : target.allocation < boundary) :
    LocalSnapshots after slots known := by
  apply snapshots.after_write_apart written
  intro index _ kind home _ slot
  have fresh := homes.home_bound index kind home slot
  exact Or.inl (Nat.ne_of_gt (Nat.lt_of_lt_of_le older fresh))

#print axioms LocalSnapshots.after_write_below

/-- Any byte-backed local slot in an arbitrary (possibly interleaved) `WritableHomes` retains its
    write access in any later memory preserving access below `watermark`. -/
theorem WritableHomes.home_retained {entered current : Memory} {lower watermark : Nat}
    {kinds slots} (homes : WritableHomes entered lower kinds slots)
    (formed : entered.WellFormed) (retained : AccessBelow watermark entered current)
    (old : entered.nextIdentity ≤ watermark) (index : Nat) (kind : CIL.LocalKind)
    (reference : Reference) (slot : slots[index]? = some (.bytes kind reference)) :
    lower ≤ reference.allocation ∧
      access current reference (localWidth kind) 1 true = .ok () := by
  have bound := homes.home_bound index kind reference slot
  have ready := homes.writable_at slot
  exact ⟨bound, retained.access ready (Nat.lt_of_lt_of_le (formed.access_bound ready) old)⟩

/-- Taking the address of a byte-backed local (`ldloca`) pushes its home reference when the home
    has write access in `memory`. -/
theorem step_ldloca_home {body : CIL.Method} {pc index : Nat} {args stack : List Value}
    {frame : Frame} {memory : Memory} {kind : CIL.LocalKind} {home : Reference}
    (slot : frame.locals[index]? = some (.bytes kind home))
    (ready : access memory home (localWidth kind) 1 true = .ok ()) :
    step body (.ldloca index) pc args frame stack memory =
      .ok (.next (pc + 1) (.reference (.address home) :: stack) frame memory) := by
  have formed := access_reference_valid _ _ _ _ _ ready
  simp [step, localAddress, formValue, checkedAt, slot, formed, unspecifiedOperands, observerCount,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- A call confined to a footprint whose allocations all lie below `boundary` leaves every local
    snapshot tracked by `WritableHomes` at or above `boundary` intact. -/
theorem LocalSnapshots.after_confined_below {entered before after : Memory}
    {boundary : Nat} {kinds slots} {known : Nat → Option CIL.Value}
    {footprint : List (Reference × Nat)}
    (snapshots : LocalSnapshots before slots known)
    (homes : WritableHomes entered boundary kinds slots)
    (formed : before.WellFormed) (confined : Confined footprint before after)
    (older : ∀ entry ∈ footprint, entry.1.allocation < boundary) :
    LocalSnapshots after slots known := by
  intro index value specified
  obtain ⟨kind, home, stored, number, slot, fits, result, loaded⟩ :=
    snapshots index value specified
  have fresh := homes.home_bound index kind home slot
  refine ⟨kind, home, stored, number, slot, fits, result,
    confined.read_apart formed loaded fun entry member => ?_⟩
  exact Or.inl (Nat.ne_of_gt (Nat.lt_of_lt_of_le (older entry member) fresh))

#print axioms WritableHomes.home_retained
#print axioms step_ldloca_home
#print axioms LocalSnapshots.after_confined_below

open Lean Elab Tactic Meta

initialize Lean.registerTraceClass `CIL.snapshots

/-- The reader the snapshot forms name when a term does not have the shape they read. -/
private def snapshotReader : String := "snapshot stepping (cil_checked_steps, cil_contract_steps)"

/-- What one store keeps while it restates facts at the memory it produces: the hypotheses the
    restated facts supersede, cleared together by one pass at the end of the store. -/
private structure SnapshotScope where
  /-- The hypotheses to clear once the store is done. -/
  superseded : IO.Ref (Array FVarId)

/-- The scope of a store that starts now. -/
private def SnapshotScope.start : TacticM SnapshotScope :=
  return { superseded := ← IO.mkRef #[] }

/-- A private snapshot carried across a call or write can retire with the step that
    replaces it. The caller's snapshots and each store's named evidence stay available. -/
private def SnapshotScope.replaceCarried (scope : SnapshotScope) (snapshot : Term) :
    TacticM Unit := do
  unless snapshot.raw.isIdent do return
  let name := snapshot.raw.getId
  unless name.hasMacroScopes && name.eraseMacroScopes == `localSnapshots do return
  let some decl := (← getLCtx).findFromUserName? name | return
  if decl.type.consumeMData.isAppOfArity ``LocalSnapshots 3 then
    scope.superseded.modify (·.push decl.fvarId)

/-- Operational equation LHS heads that are pairwise disjoint under definitional equality, used by
    `mayUnify` to skip cross-kind `Eq` hypotheses without unfolding large payloads. -/
private def disjointEqLhsHeads : Array Name := #[
  ``GetElem?.getElem?, ``CIL.Safety.write, ``CIL.Safety.read, ``CIL.Safety.access,
  ``CIL.Safety.form, ``CIL.Safety.step, ``CIL.Safety.localNumber, ``CIL.Safety.enterFrame,
  ``CIL.Safety.modelStep]

/-- Whether `left` and `right` may still be made equal by assigning metavariables: false when
    they are statements headed by different predicates once their reducible heads are unfolded,
    equations whose LHS heads are distinct core operational primitives, or applications of one
    constant to arguments that differ at two distinct memory or non-`let` reference variables.
    Unification would settle these only after unfolding what mentions them, which costs more
    with every memory a walk has passed. -/
private partial def mayUnify (left right : Expr) (statement := false) : MetaM Bool := do
  if left == right then return true
  match left, right with
  | .fvar lFid, .fvar rFid =>
    -- Variables of other types, such as two proofs of one statement, may be equal.
    let leftTy := (← instantiateMVars (← inferType left)).consumeMData
    if leftTy.isConstOf ``Memory then exprMemEq left right
    else if leftTy.isConstOf ``Reference then
      let lctx ← getLCtx
      let lIsLet := (lctx.find? lFid).any (·.isLet)
      let rIsLet := (lctx.find? rFid).any (·.isLet)
      if !lIsLet && !rIsLet then return false
      else return true
    else return true
  | .app .., .app .. =>
    let function := left.getAppFn
    if function.isConst && function == right.getAppFn &&
        left.getAppNumArgs == right.getAppNumArgs then
      if function.isConstOf ``Eq && left.getAppNumArgs == 3 then
        if let (some lHead, some rHead) :=
            ((left.getArg! 1).consumeMData.getAppFn.constName?,
             (right.getArg! 1).consumeMData.getAppFn.constName?) then
          let stepModel := (lHead == ``step && rHead == ``modelStep) ||
            (lHead == ``modelStep && rHead == ``step)
          if !stepModel && lHead != rHead && disjointEqLhsHeads.contains lHead &&
              disjointEqLhsHeads.contains rHead then
            return false
      -- Reading the arguments in place allocates nothing, and the check runs on every hypothesis.
      for position in [:left.getAppNumArgs] do
        unless ← mayUnify (left.getArg! position) (right.getArg! position) do return false
      return true
    else
      -- Two terms with different heads, such as `localWidth kind` and `16`, may be equal.
      unless statement && function.isConst && right.getAppFn.isConst do return true
      -- A reducible head, as `>` is `<` swapped and `≠` is `¬ =`, may state the other one; the
      -- check reads two attributes, so a hypothesis with neither head reducible costs nothing.
      let reducible (head : Expr) : MetaM Bool := do
        return (← getReducibilityStatus head.constName!) == .reducible
      unless (← reducible function) || (← reducible right.getAppFn) do return false
      let leftUnfolded ← whnfR left
      let rightUnfolded ← whnfR right
      if leftUnfolded == left && rightUnfolded == right then return false
      mayUnify leftUnfolded rightUnfolded (statement := true)
  | _, _ => return true

/-- `assumption` that tries only the hypotheses `mayUnify` leaves (trying reducible unification
    before `.default`), since unifying a statement about one memory or operation with another
    unfolds the accesses, writes, and vector payloads in both. -/
elab "cil_cheap_assumption" : tactic => withMainContext do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  -- The goal with its reducible head unfolded once, so no hypothesis unfolds it again.
  let shape ← whnfR type
  let context ← getLCtx
  let mut candidates : Array LocalDecl := #[]
  for step in [:context.numIndices] do
    let some declaration := context.decls[context.numIndices - 1 - step]! | continue
    if declaration.isImplementationDetail then continue
    unless ← mayUnify shape (← instantiateMVars declaration.type) (statement := true) do continue
    if ← withReducible (isDefEq type declaration.type) then
      goal.assign declaration.toExpr
      replaceMainGoal []
      return
    candidates := candidates.push declaration
  for declaration in candidates do
    if ← isDefEq type declaration.type then
      goal.assign declaration.toExpr
      replaceMainGoal []
      return
  throwError "cil_cheap_assumption: no hypothesis states the goal"

/-- Extract `(writableHomesProof, memory, boundary, slots)` from a `WritableHomes`,
    `CompleteWritableHomes`, `NumericHomes`, `LoopFrame` (via `LoopFrame.homes`), or `bind_entry`
    `Checked` structure (via `.writableHomes`). -/
private def writableHomesFromDecl? (decl : LocalDecl) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let type := (← instantiateMVars decl.type).consumeMData
  if let some #[m, boundary, _, slots] := argumentsOf? type ``WritableHomes 4 then
    return some (decl.toExpr, m, boundary, slots)
  if let some #[m, boundary, _, slots] := argumentsOf? type ``CompleteWritableHomes 4 then
    return some (← mkAppM ``CompleteWritableHomes.writable #[decl.toExpr], m, boundary, slots)
  if let some #[m, boundary, _, slots] := argumentsOf? type ``NumericHomes 4 then
    return some (← mkAppM ``NumericHomes.writable #[decl.toExpr], m, boundary, slots)
  if let some #[_, caller, current, _, slots, _] := argumentsOf? type ``LoopFrame 6 then
    let proof ← mkAppM ``LoopFrame.homes #[decl.toExpr]
    return some (proof, current, mkApp (mkConst ``Memory.nextIdentity) caller, slots)
  if let .const structName levels := type.getAppFn then
    if structName.getRoot != `CIL && structName != ``Eq && structName != ``And &&
        structName != ``LE.le && structName != ``LT.lt then
      let whName := structName ++ `writableHomes
      if (← getEnv).contains whName then
        try
          let app := mkAppN (mkConst whName levels) (type.getAppArgs.push decl.toExpr)
          let appType := (← instantiateMVars (← inferType app)).consumeMData
          if let some #[m, boundary, _, slots] := argumentsOf? appType ``WritableHomes 4 then
            return some (app, m, boundary, slots)
        catch _ => pure ()
  return none

/-- Extract `(completeHomesProof, memory, boundary, slots)` from a direct `CompleteWritableHomes`,
    `NumericHomes` (via `.complete`), a `bind_entry` `Checked` structure (via `.completeHomes`),
    or a consumer entry bundle with a `CompleteWritableHomes` field. -/
private def completeWritableHomesFromDecl? (decl : LocalDecl) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let type := (← instantiateMVars decl.type).consumeMData
  if let some #[m, boundary, _, slots] := argumentsOf? type ``CompleteWritableHomes 4 then
    return some (decl.toExpr, m, boundary, slots)
  if let some #[m, boundary, _, slots] := argumentsOf? type ``NumericHomes 4 then
    return some (← mkAppM ``NumericHomes.complete #[decl.toExpr], m, boundary, slots)
  if let .const structName levels := type.getAppFn then
    if structName.getRoot != `CIL && structName != ``Eq && structName != ``And &&
        structName != ``LE.le && structName != ``LT.lt then
      let env ← getEnv
      let chName := structName ++ `completeHomes
      if env.contains chName then
        try
          let app := mkAppN (mkConst chName levels) (type.getAppArgs.push decl.toExpr)
          let appType := (← instantiateMVars (← inferType app)).consumeMData
          if let some #[m, boundary, _, slots] := argumentsOf? appType ``CompleteWritableHomes 4
              then
            return some (app, m, boundary, slots)
        catch _ => pure ()
      if let some hf := findStructFieldByHead? env structName ``CompleteWritableHomes then
        try
          let proj ← mkProjection decl.toExpr hf
          let projType := (← instantiateMVars (← inferType proj)).consumeMData
          if let some #[m, boundary, _, slots] := argumentsOf? projType ``CompleteWritableHomes 4
              then
            return some (proj, m, boundary, slots)
        catch _ => pure ()
  return none

/-- Extract `(entryMemProof, callerMem, enteredMem)` from a direct `EntryMemory` hypothesis or a
    `bind_entry` `Checked` structure's `.entryMemory` field. -/
private def entryMemoryFromDecl? (decl : LocalDecl) : MetaM (Option (Expr × Expr × Expr)) := do
  let type := (← instantiateMVars decl.type).consumeMData
  if let some #[src, m] := argumentsOf? type ``EntryMemory 2 then
    return some (decl.toExpr, src, m)
  if let .const structName _ := type.getAppFn then
    if structName.getRoot != `CIL && structName != ``Eq && structName != ``And then
      if let some info := getStructureInfo? (← getEnv) structName then
        if info.fieldNames.contains `entryMemory then
          try
            let proj ← mkProjection decl.toExpr `entryMemory
            let projType := (← instantiateMVars (← inferType proj)).consumeMData
            if let some #[src, m] := argumentsOf? projType ``EntryMemory 2 then
              return some (proj, src, m)
          catch _ => pure ()
  return none

/-- Find a `Memory.WellFormed memory` proof newest-first in the local context (directly or via
    `ValidCall`, `EntryMemory`, `LoopFrame`, `FrameInvariants`, `ConstructStorage`, `Checked`,
    consumer `Prop` structure fields, or `enterFrame`/`write` from a well-formed memory). -/
private def findWellFormedAt (memory : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let lctx ← getLCtx
  -- Pass 1: direct match at `memory`, avoiding `mkAppM` on non-matching hypotheses.
  for step in [:lctx.numIndices] do
    let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if let some #[m] := argumentsOf? type ``Memory.WellFormed 1 then
      if ← exprMemEq m memory then return some decl.toExpr
    else if let some #[m, _, _] := argumentsOf? type ``ValidCall 3 then
      if ← exprMemEq m memory then return some (← mkAppM ``ValidCall.wellFormed #[decl.toExpr])
    else if let some #[_, m] := argumentsOf? type ``EntryMemory 2 then
      if ← exprMemEq m memory then
        return some (← mkAppM ``EntryMemory.wellFormed #[decl.toExpr])
    else if let some #[_, _, m, _, _, _] := argumentsOf? type ``LoopFrame 6 then
      if ← exprMemEq m memory then
        return some (← mkAppM ``LoopFrame.wellFormed #[decl.toExpr])
    else if let some #[_, _, m] := argumentsOf? type ``FrameInvariants 3 then
      if ← exprMemEq m memory then
        return some (← mkAppM ``FrameInvariants.formed #[decl.toExpr])
    else if let some #[_, m, _, _] := argumentsOf? type `CIL.Safety.ConstructStorage 4 then
      if (← exprMemEq m memory) && env.contains `CIL.Safety.ConstructStorage.formed then
        return some (← mkAppM `CIL.Safety.ConstructStorage.formed #[decl.toExpr])
    else if let .const structName levels := type.getAppFn then
      if structName.getRoot != `CIL && structName != ``Eq && structName != ``And then
        let wfName := structName ++ `wellFormed
        if env.contains wfName then
          try
            let wf := mkAppN (mkConst wfName levels) (type.getAppArgs.push decl.toExpr)
            let wfTy := (← instantiateMVars (← inferType wf)).consumeMData
            if wfTy.isAppOfArity ``Memory.WellFormed 1 &&
                (← exprMemEq wfTy.appArg! memory) then
              return some wf
          catch _ => pure ()
      for (head, proof, pType) in ← extractByHeadFromProof decl.toExpr type
          #[``Memory.WellFormed, ``EntryMemory, ``ValidCall] do
        if head == ``Memory.WellFormed then
          if let some #[m] := argumentsOf? pType ``Memory.WellFormed 1 then
            if ← exprMemEq m memory then return some proof
        else if head == ``EntryMemory then
          if let some #[_, m] := argumentsOf? pType ``EntryMemory 2 then
            if ← exprMemEq m memory then
              return some (← mkAppM ``EntryMemory.wellFormed #[proof])
        else if head == ``ValidCall then
          if let some #[m, _, _] := argumentsOf? pType ``ValidCall 3 then
            if ← exprMemEq m memory then
              return some (← mkAppM ``ValidCall.wellFormed #[proof])
  -- Pass 2: transport caller `WellFormed` across `enterFrame` or `write` ending at `memory`.
  let mut enterEdges : Array (Expr × Expr × Expr × Expr × Expr × Expr) := #[]
  let mut writeEdges : Array (Expr × Expr × Expr × Expr × Expr × Expr) := #[]
  let recordEnter (setupProof setupType : Expr)
      (edges : Array (Expr × Expr × Expr × Expr × Expr × Expr)) :
      MetaM (Array (Expr × Expr × Expr × Expr × Expr × Expr)) := do
    let some (_, lhs, rhs) := setupType.eq? | return edges
    let some #[body, args, src] := argumentsOf? lhs ``enterFrame 3 | return edges
    let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 | return edges
    let some #[_, _, frame, dst] := argumentsOf? (← whnfR pair) ``Prod.mk 4 | return edges
    if ← exprMemEq dst memory then
      return edges.push (body, args, src, dst, frame, setupProof)
    return edges
  for step in [:lctx.numIndices] do
    let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if let some (_, lhs, rhs) := type.eq? then
      if let some #[wSrc, wRef, wBytes, wAlign] := argumentsOf? lhs ``write 4 then
        if let some #[_, _, wDst] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
          if ← exprMemEq wDst memory then
            writeEdges := writeEdges.push (wSrc, wDst, wRef, wBytes, wAlign, decl.toExpr)
      else
        enterEdges ← recordEnter decl.toExpr type enterEdges
    else if let .const structName _ := type.getAppFn then
      for sf in findStructFieldsByEqLhsHead env structName ``enterFrame do
        try
          let sp ← mkProjection decl.toExpr sf
          let st := (← instantiateMVars (← inferType sp)).consumeMData
          enterEdges ← recordEnter sp st enterEdges
        catch _ => pure ()
  let findDirectAt (target : Expr) : MetaM (Option Expr) := do
    for step in [:lctx.numIndices] do
      let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
      if decl.isImplementationDetail || isWalkTailAlias decl then continue
      let type := (← instantiateMVars decl.type).consumeMData
      if let some #[m] := argumentsOf? type ``Memory.WellFormed 1 then
        if ← exprMemEq m target then return some decl.toExpr
      else if let some #[m, _, _] := argumentsOf? type ``ValidCall 3 then
        if ← exprMemEq m target then
          return some (← mkAppM ``ValidCall.wellFormed #[decl.toExpr])
      else if let some #[_, m] := argumentsOf? type ``EntryMemory 2 then
        if ← exprMemEq m target then
          return some (← mkAppM ``EntryMemory.wellFormed #[decl.toExpr])
      else if let some #[_, _, m, _, _, _] := argumentsOf? type ``LoopFrame 6 then
        if ← exprMemEq m target then
          return some (← mkAppM ``LoopFrame.wellFormed #[decl.toExpr])
      else if let some #[_, _, m] := argumentsOf? type ``FrameInvariants 3 then
        if ← exprMemEq m target then
          return some (← mkAppM ``FrameInvariants.formed #[decl.toExpr])
      else
        for (head, proof, pType) in ← extractByHeadFromProof decl.toExpr type
            #[``Memory.WellFormed, ``EntryMemory, ``ValidCall] do
          if head == ``Memory.WellFormed then
            if let some #[m] := argumentsOf? pType ``Memory.WellFormed 1 then
              if ← exprMemEq m target then return some proof
          else if head == ``EntryMemory then
            if let some #[_, m] := argumentsOf? pType ``EntryMemory 2 then
              if ← exprMemEq m target then
                return some (← mkAppM ``EntryMemory.wellFormed #[proof])
          else if head == ``ValidCall then
            if let some #[m, _, _] := argumentsOf? pType ``ValidCall 3 then
              if ← exprMemEq m target then
                return some (← mkAppM ``ValidCall.wellFormed #[proof])
    return none
  for (body, args, src, dst, frame, eProof) in enterEdges do
    if let some fp ← findDirectAt src then
      return some (mkApp7 (mkConst ``enterFrame_preserves_wellFormed)
        body args src dst frame fp eProof)
  for (wSrc, wDst, wRef, wBytes, wAlign, wProof) in writeEdges do
    if let some fp ← findDirectAt wSrc then
      return some (mkApp7 (mkConst ``write_preserves_wellFormed)
        wSrc wDst wRef wBytes wAlign fp wProof)
  return none

/-- Close an existing snapshot obligation using checked facts and concrete local encodings. -/
private def solveSnapshotPremise (goal : MVarId) (facts : Array Term) : TacticM Unit := do
  let shown ← instantiateMVars (← goal.getType)
  -- Encodings and concrete local slot lookups hold by `rfl`; scanning hypotheses first would
  -- unify against every equation in scope, which costs more with every store.
  let encoding := match shown.eq? with
    | some (_, lhs, rhs) =>
      lhs.isAppOf ``localNumber || (lhs.isAppOf ``GetElem?.getElem? && !rhs.hasExprMVar)
    | none => false
  let general ← `(tactic| cil_strict
    (first
      | cil_cheap_assumption
      | (apply CompleteWritableHomes.writable; cil_cheap_assumption)
      | (apply NumericHomes.writable; cil_cheap_assumption)
      | (apply LoopFrame.homes; cil_cheap_assumption)
      | rfl
      | cil_lookup [$facts,*]
      | (simp [localNumber, localResult, rememberLocal, $[$facts:term],*]; done)))
  let attempt ← if encoding then `(tactic| first | rfl | ($general:tactic)) else pure general
  let savedAttempt ← saveState
  let solved ← try
      let remaining ← withoutRecover <| Tactic.run goal (evalTactic attempt)
      if remaining.isEmpty && (← goal.isAssigned) then
        pure !(← instantiateMVars (mkMVar goal)).hasExprMVar
      else
        pure false
    catch _ => pure false
  if solved then return
  savedAttempt.restore
  -- Fallback for `Memory.WellFormed` (via `findWellFormedAt`) and `WritableHomes` /
  -- `CompleteWritableHomes` (via `Checked` bundles).
  let closed ← goal.withContext do
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    if let some #[mem] := argumentsOf? target ``Memory.WellFormed 1 then
      if let some proof ← findWellFormedAt mem then
        if ← isDefEq (← inferType proof) target then
          goal.assign proof
          return true
    else if target.isAppOfArity ``WritableHomes 4 then
      for decl in ← getLCtx do
        if decl.isImplementationDetail || isWalkTailAlias decl then continue
        if let some (whProof, _, _, _) ← writableHomesFromDecl? decl then
          if ← isDefEq (← inferType whProof) target then
            goal.assign whProof
            return true
    else if target.isAppOfArity ``CompleteWritableHomes 4 then
      for decl in ← getLCtx do
        if decl.isImplementationDetail || isWalkTailAlias decl then continue
        if let some (chProof, _, _, _) ← completeWritableHomesFromDecl? decl then
          if ← isDefEq (← inferType chProof) target then
            goal.assign chProof
            return true
    return false
  unless closed do throwError "A local snapshot premise was not established"

/-- Assert a proved fact in the current continuation and return its local name: fresh, or
    with `named` the accessible name `base` itself, which then refers to this fact. -/
private def assertSnapshotFact (_scope : SnapshotScope) (base : Name) (proof : Expr)
    (named := false) : TacticM Term := withMainContext do
  let type ← inferType proof
  let named := named && !base.hasMacroScopes
  unless named do
    -- A scan that compares types allocates nothing, so it costs no heartbeats however long it is.
    let present? := (← getLCtx).findDeclRev? fun declaration =>
      if !declaration.isImplementationDetail && declaration.type == type then some declaration
      else none
    if let some present := present? then return ← Term.exprToSyntax present.toExpr
  let name ← if named then pure base else mkFreshUserName base
  replaceMainGoal [(← addFact (← getMainGoal) name type proof).2]
  return mkIdent name

/-- Whether a hypothesis of this name is one a store made for itself, so that no supplied fact
    names it and it can be cleared once a later memory supersedes it. -/
private def isSnapshotOwnName (name : Name) : Bool :=
  [`snapshotAccess, `snapshotRetained, `snapshotHomes, `snapshotSlot, `snapshotBound,
    `snapshotReady, `homeFormed, `rootFormed, `localValid, `localWorld, `localHomes].contains
      name.eraseMacroScopes

/-- The names of the memory a store produces, its step and the evidence about that memory. -/
private def snapshotStoreBases : Array String :=
  #["storedLocal", "storingLocal", "localSnapshots", "localFormed", "localBelow", "localAccess",
    "localWrite", "localGrown"]

/-- Whether `name` is one a store gives its own evidence, with or without a numeric suffix. -/
private def isSnapshotStoreName : Name → Bool
  | .str .anonymous text =>
    snapshotStoreBases.any fun base => text == base || text.startsWith (base ++ "_")
  | _ => false

/-- Whether the hypothesis `name` may be cleared when a restatement supersedes it: a fact the
    store made for itself, or, when it is stated at a memory the walk produced, a named fact the
    restatement shadows, except a store's evidence. A fact at the caller's memory stays. -/
private def isSupersededBy (producedMemory : Bool) (name : Name) : Bool :=
  isSnapshotOwnName name ||
    (producedMemory && !name.hasMacroScopes && !isSnapshotStoreName name)

/-- The memory a proved write `write memory reference bytes alignment = .ok after` starts from. -/
private def snapshotWrittenMemory (writeProof : Expr) : TacticM Expr := do
  let some (_, operation, _) := (← instantiateMVars (← inferType writeProof)).eq?
    | throwError "{snapshotReader}: expected a write equation"
  argumentAt snapshotReader operation 0

/-- Carry access and formed-reference facts through a proved write; byte-value facts are
    deliberately not carried. -/
private def preserveSnapshotAccess (scope : SnapshotScope) (written : Term) :
    TacticM Unit := withMainContext do
  let writeProof ← Term.elabTerm written none
  let before ← snapshotWrittenMemory writeProof
  let producedMemory ← producedByWalk before
  for declaration in declarationsFrom (← getLCtx) (← memoryWindowStart before) do
    let some (_, accessTerm, _) := (← instantiateMVars declaration.type).consumeMData.eq?
      | continue
    if accessTerm.isAppOf ``form then
      let erased := declaration.userName.eraseMacroScopes
      let isHomeForm := erased == `homeFormed || erased == `rootFormed
      let isUserForm :=
        !declaration.userName.hasMacroScopes && !isSnapshotStoreName declaration.userName
      if isHomeForm || isUserForm then
        if ← exprMemEq (← argumentAt snapshotReader accessTerm 0) before then
          let saved ← saveState
          try
            let proof ← mkAppM ``snapshot_form_after_write #[declaration.toExpr, writeProof]
            let base := if isHomeForm then erased else declaration.userName
            discard <| assertSnapshotFact scope base proof (named := !isHomeForm)
            if isHomeForm || isSupersededBy producedMemory declaration.userName then
              scope.superseded.modify (·.push declaration.fvarId)
          catch _ => saved.restore
      continue
    unless accessTerm.isAppOf ``access do continue
    -- Only a fact about the memory the write starts from can be restated.
    unless ← exprMemEq (← argumentAt snapshotReader accessTerm 0) before do continue
    -- The access a store found for its own home, a variable the walk introduced, is read by that
    -- store alone, so it is dropped instead of restated, which would add one fact per store.
    if ← producedByWalk (← argumentAt snapshotReader accessTerm 1) then
      scope.superseded.modify (·.push declaration.fvarId)
      continue
    let saved ← saveState
    try
      let proof ← mkAppM ``snapshot_access_after_write #[declaration.toExpr, writeProof]
      let isOwn := isSnapshotOwnName declaration.userName || declaration.userName.hasMacroScopes
      let base := if isOwn then `snapshotAccess else declaration.userName
      discard <| assertSnapshotFact scope base proof (named := !isOwn)
      -- A restatement of ours that the new one supersedes is cleared, so the context does not
      -- grow with each store.
      if isSnapshotOwnName declaration.userName ||
          isSupersededBy producedMemory declaration.userName then
        scope.superseded.modify (·.push declaration.fvarId)
    catch _ => saved.restore

/-- Retain only generic facts whose exact current memory is the source of this write, each
    restated after the write under the name it has. One store's own evidence keeps its name
    for that store, and reaches later memories under a fresh name. -/
private def preserveSnapshotFacts (scope : SnapshotScope) (written below : Term) :
    TacticM Unit := withMainContext do
  let writeProof ← Term.elabTerm written none
  let belowProof ← Term.elabTerm below none
  let before ← snapshotWrittenMemory writeProof
  let producedMemory ← producedByWalk before
  let mut carriedDirectHomes := false
  let mut carriedDirectWorld := false
  let mut loopFrameAtBefore : Array Expr := #[]
  let mut checkedCompleteAtBefore : Array Expr := #[]
  let mut checkedHomesAtBefore : Array Expr := #[]
  let mut enterSetupCallers : Array (Expr × Expr) := #[]
  let env ← getEnv
  for declaration in declarationsFrom (← getLCtx) (← memoryWindowStart before) do
    if isWalkTailAlias declaration then continue
    let type := (← instantiateMVars declaration.type).consumeMData
    if let some #[_, _, fMem, _, _, _] := argumentsOf? type ``LoopFrame 6 then
      if ← exprMemEq fMem before then
        loopFrameAtBefore := loopFrameAtBefore.push declaration.toExpr
      continue
    if !type.isAppOf ``CompleteWritableHomes && !type.isAppOf ``WritableHomes &&
        !type.isAppOf ``NumericHomes then
      if let some (chExpr, hMem, _, _) ← completeWritableHomesFromDecl? declaration then
        if ← exprMemEq hMem before then
          checkedCompleteAtBefore := checkedCompleteAtBefore.push chExpr
      if let some (homesExpr, hMem, _, _) ← writableHomesFromDecl? declaration then
        if ← exprMemEq hMem before then
          checkedHomesAtBefore := checkedHomesAtBefore.push homesExpr
      if !type.isAppOf ``EntryMemory then
        if let some (entryExpr, _, eMem) ← entryMemoryFromDecl? declaration then
          if ← exprMemEq eMem before then
            let savedE ← saveState
            try
              let kept ← mkAppM ``EntryMemory.kept #[entryExpr]
              let nextBelow ← mkAppM ``MemoryBelow.trans #[kept, belowProof]
              discard <| assertSnapshotFact scope `localBelow nextBelow
            catch _ => savedE.restore
      -- Record direct `enterFrame` setup equations (or matching fields of entry bundles) so caller
      -- `StaticWorldValid` carries across the first local store.
      let enterSetups : Array (Expr × Expr) ← do
        let mut found : Array (Expr × Expr) := #[]
        let checkSetup (setupProof setupType : Expr) :
            MetaM (Option (Expr × Expr)) := do
          let some (_, lhs, rhs) := setupType.eq? | return none
          let some #[_, _, caller] := argumentsOf? lhs ``enterFrame 3 | return none
          let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 | return none
          let some #[_, _, _, entered] := argumentsOf? (← whnfR pair) ``Prod.mk 4 | return none
          if ← exprMemEq entered before then return some (setupProof, caller)
          return none
        if type.eq?.isSome then
          if let some hit ← checkSetup declaration.toExpr type then
            found := found.push hit
        else if let .const structName _ := type.getAppFn then
          for fieldName in findStructFieldsByEqLhsHead env structName ``enterFrame do
            try
              let proj ← mkProjection declaration.toExpr fieldName
              let projType := (← instantiateMVars (← inferType proj)).consumeMData
              if let some hit ← checkSetup proj projType then
                found := found.push hit
            catch _ => pure ()
        pure found
      for (setupProof, caller) in enterSetups do
        enterSetupCallers := enterSetupCallers.push (caller, setupProof)
        let savedS ← saveState
        try
          let kept ← mkAppOptM ``enterFrame_preserves_caller_memory
            #[none, none, none, none, none, some setupProof]
          let nextBelow ← mkAppM ``MemoryBelow.trans #[kept, belowProof]
          discard <| assertSnapshotFact scope `localBelow nextBelow
        catch _ => savedS.restore
      -- Carry `ValidCall` and `StaticWorldValid` inside consumer bundles or `Prop` definitions
      -- (such as `CallingConditions`) stated at `before` without shadowing user hypotheses.
      if !type.isAppOfArity ``ValidCall 3 && !type.isAppOfArity ``StaticWorldValid 2 then
        for (head, subProof, subType) in ← extractByHeadFromProof declaration.toExpr type
            #[``ValidCall, ``StaticWorldValid] do
          if head == ``ValidCall then
            let savedV ← saveState
            try
              if let some #[vMem, _, _] := argumentsOf? subType ``ValidCall 3 then
                if ← exprMemEq vMem before then
                  let nextV ← mkAppM ``ValidCall.after_write #[subProof, writeProof]
                  discard <| assertSnapshotFact scope `localValid nextV
            catch _ => savedV.restore
          else if head == ``StaticWorldValid then
            let savedW ← saveState
            try
              if let some #[descriptors, wMem] := argumentsOf? subType ``StaticWorldValid 2 then
                if ← exprMemEq wMem before then
                  let writeEq := (← instantiateMVars (← inferType writeProof)).appFn!.appArg!
                  let target ← argumentAt snapshotReader writeEq 1
                  let bytes ← argumentAt snapshotReader writeEq 2
                  let alignment ← argumentAt snapshotReader writeEq 3
                  let after ← argumentAt snapshotReader
                    (← instantiateMVars (← inferType writeProof)).appArg! 2
                  let nextW ← mkAppM ``write_preserves_static_world
                    #[descriptors, before, after, target, bytes, alignment, subProof, writeProof]
                  discard <| assertSnapshotFact scope `localWorld nextW
                  carriedDirectWorld := true
            catch _ => savedW.restore
    -- The position of the memory a fact is about; only a fact about the memory the write starts
    -- from is restated.
    let aboutMemory? : Option Nat :=
      if type.isAppOfArity ``CompleteWritableHomes 4 || type.isAppOfArity ``WritableHomes 4 ||
          type.isAppOfArity ``ValidCall 3 then
        some 0
      else if type.isAppOfArity ``StaticWorldValid 2 || type.isAppOfArity ``EntryMemory 2 then
        some 1
      else if type.isAppOfArity ``MemoryBelow 3 || type.isAppOfArity ``AccessBelow 3 then
        some 2
      else none
    let some position := aboutMemory? | continue
    let saved ← saveState
    try
      unless ← exprMemEq (← argumentAt snapshotReader type position) before do continue
      -- A walk-generated chain from a memory an earlier store produced adds one fact per store,
      -- and a store reads it only when homes are stated at that memory; user-named links stay.
      if position == 2 then
        let source ← argumentAt snapshotReader type 1
        let isWalkEvidence :=
          isSnapshotStoreName declaration.userName || declaration.userName.hasMacroScopes
        if isWalkEvidence && (← producedByWalk source) then
          if isSupersededBy producedMemory declaration.userName ||
              declaration.userName.hasMacroScopes then
            scope.superseded.modify (·.push declaration.fvarId)
          continue
      let isValidCall := type.isAppOfArity ``ValidCall 3
      let proof ← if type.isAppOfArity ``CompleteWritableHomes 4 then do
          carriedDirectHomes := true
          mkAppM ``CompleteWritableHomes.after_write #[declaration.toExpr, writeProof]
        else if type.isAppOfArity ``WritableHomes 4 then do
          carriedDirectHomes := true
          mkAppM ``WritableHomes.after_write #[declaration.toExpr, writeProof]
        else if isValidCall then
          mkAppM ``ValidCall.after_write #[declaration.toExpr, writeProof]
        else if type.isAppOfArity ``StaticWorldValid 2 then
          carriedDirectWorld := true
          let descriptors ← argumentAt snapshotReader type 0
          let writeEq := (← instantiateMVars (← inferType writeProof)).appFn!.appArg!
          let target ← argumentAt snapshotReader writeEq 1
          let bytes ← argumentAt snapshotReader writeEq 2
          let alignment ← argumentAt snapshotReader writeEq 3
          let after ← argumentAt snapshotReader
            (← instantiateMVars (← inferType writeProof)).appArg! 2
          mkAppM ``write_preserves_static_world
            #[descriptors, before, after, target, bytes, alignment, declaration.toExpr, writeProof]
        else if type.isAppOfArity ``EntryMemory 2 then do
          let kept ← mkAppM ``EntryMemory.kept #[declaration.toExpr]
          mkAppM ``MemoryBelow.trans #[kept, belowProof]
        else if type.isAppOfArity ``MemoryBelow 3 then
          mkAppM ``MemoryBelow.trans #[declaration.toExpr, belowProof]
        else do
          let watermark ← argumentAt snapshotReader type 0
          let next ← mkAppM ``write_preserves_access_below #[writeProof, watermark]
          mkAppM ``AccessBelow.trans #[declaration.toExpr, next]
      -- Keep earlier user-named `MemoryBelow` hypotheses accessible under fresh names while
      -- restating the latest chain under the original name so callers can reference both.
      let keepEarlierBelow :=
        type.isAppOfArity ``MemoryBelow 3 && !isSnapshotStoreName declaration.userName &&
          !declaration.userName.hasMacroScopes
      if keepEarlierBelow then
        let base := declaration.userName.toString
        let archiveIdx := firstUnusedSuffix (← getLCtx) #[base]
        let archiveName := suffixedName archiveIdx base
        replaceMainGoal [← (← getMainGoal).rename declaration.fvarId archiveName]
      if isValidCall then
        -- Carry `ValidCall` under a fresh name so user-named caller hypotheses (e.g. `valid`)
        -- are never shadowed across local stores.
        discard <| assertSnapshotFact scope `localValid proof
      else
        discard <| assertSnapshotFact scope declaration.userName proof
          (named := !isSnapshotStoreName declaration.userName)
      -- The fact now stated at the new memory supersedes this one, except a store's own evidence
      -- and archived `MemoryBelow` chains; clearing the rest keeps the context bounded.
      let privateChain := type.isAppOfArity ``MemoryBelow 3 &&
        declaration.userName.hasMacroScopes && declaration.userName.eraseMacroScopes == `localBelow
      if !keepEarlierBelow &&
          (isSupersededBy producedMemory declaration.userName || privateChain ||
            (type.isAppOfArity ``AccessBelow 3 && declaration.userName.hasMacroScopes)) then
        scope.superseded.modify (·.push declaration.fvarId)
    catch error =>
      saved.restore
      trace[CIL.snapshots] "{declaration.userName}: {error.toMessageData}"
  if !carriedDirectHomes then
    for ch in checkedCompleteAtBefore do
      let saved ← saveState
      try
        let nextHomes ← mkAppM ``CompleteWritableHomes.after_write #[ch, writeProof]
        discard <| assertSnapshotFact scope `localHomes nextHomes
        carriedDirectHomes := true
        break
      catch _ => saved.restore
  if !carriedDirectHomes then
    for lf in loopFrameAtBefore do
      let saved ← saveState
      try
        let homes ← mkAppM ``LoopFrame.homes #[lf]
        let nextHomes ← mkAppM ``WritableHomes.after_write #[homes, writeProof]
        discard <| assertSnapshotFact scope `localHomes nextHomes
        carriedDirectHomes := true
        break
      catch _ => saved.restore
  if !carriedDirectHomes then
    for ch in checkedHomesAtBefore do
      let saved ← saveState
      try
        let nextHomes ← mkAppM ``WritableHomes.after_write #[ch, writeProof]
        discard <| assertSnapshotFact scope `localHomes nextHomes
        break
      catch _ => saved.restore
  if !carriedDirectWorld && !enterSetupCallers.isEmpty then
    withMainContext do
      let mut carriedW := carriedDirectWorld
      let writeTy ← instantiateMVars (← inferType writeProof)
      let after ← argumentAt snapshotReader writeTy.appArg! 2
      let findWf (targetMem : Expr) : MetaM (Option Expr) := do
        let lctx ← getLCtx
        for step in [:lctx.numIndices] do
          let some d := lctx.decls[lctx.numIndices - 1 - step]! | continue
          if d.isImplementationDetail then continue
          let dt := (← instantiateMVars d.type).consumeMData
          if let some #[m] := argumentsOf? dt ``Memory.WellFormed 1 then
            if ← exprMemEq m targetMem then return some d.toExpr
          else if let some #[vMem, _, _] := argumentsOf? dt ``ValidCall 3 then
            if ← exprMemEq vMem targetMem then
              return some (← mkAppM ``ValidCall.wellFormed #[d.toExpr])
          else
            for (head, subProof, subType) in ← extractByHeadFromProof d.toExpr dt
                #[``Memory.WellFormed, ``ValidCall] do
              if head == ``Memory.WellFormed then
                if let some #[m] := argumentsOf? subType ``Memory.WellFormed 1 then
                  if ← exprMemEq m targetMem then return some subProof
              else if head == ``ValidCall then
                if let some #[vMem, _, _] := argumentsOf? subType ``ValidCall 3 then
                  if ← exprMemEq vMem targetMem then
                    return some (← mkAppM ``ValidCall.wellFormed #[subProof])
        return none
      for (callerMem, setupProof) in enterSetupCallers do
        let some fCaller ← findWf callerMem | continue
        for decl in ← getLCtx do
          if carriedW then break
          if decl.isImplementationDetail then continue
          let dt := (← instantiateMVars decl.type).consumeMData
          let mut worldAtCaller? : Option (Expr × Expr) := none
          if let some #[d, wMem] := argumentsOf? dt ``StaticWorldValid 2 then
            if ← exprMemEq wMem callerMem then worldAtCaller? := some (d, decl.toExpr)
          else
            for (_, wp, wTy) in ← extractByHeadFromProof decl.toExpr dt #[``StaticWorldValid] do
              if let some #[d, wMem] := argumentsOf? wTy ``StaticWorldValid 2 then
                if ← exprMemEq wMem callerMem then
                  worldAtCaller? := some (d, wp); break
          if let some (descriptors, wExpr) := worldAtCaller? then
            let savedW ← saveState
            try
              let atBefore ← mkAppOptM ``enterFrame_preserves_static_world
                #[some descriptors, none, none, none, none, none,
                  some fCaller, some wExpr, some setupProof]
              let writeEq := writeTy.appFn!.appArg!
              let target ← argumentAt snapshotReader writeEq 1
              let bytes ← argumentAt snapshotReader writeEq 2
              let alignment ← argumentAt snapshotReader writeEq 3
              let nextW ← mkAppM ``write_preserves_static_world
                #[descriptors, before, after, target, bytes, alignment, atBefore, writeProof]
              discard <| assertSnapshotFact scope `localWorld nextW
              carriedW := true
            catch _ => savedW.restore

/-- The transport of `fact`, a `read`, `form`, or `SpanView.validate` equation of `memory`, across
    `below`, a store that keeps that memory below its watermark; none for any other statement. -/
private def snapshotCarried? (memory : Expr) (below : Ident) (fact : Term) (type : Expr) :
    TacticM (Option Term) := do
  let some (_, operation, _) := type.consumeMData.eq? | return none
  if operation.isAppOfArity ``read 4 then
    let some stated := argument? operation 0 | return none
    unless ← exprMemEq stated memory do return none
    return some (← `((MemoryBelow.read $below _ (by cil_caller_allocation) _ _).trans $fact))
  if operation.isAppOfArity ``form 2 then
    let some stated := argument? operation 0 | return none
    unless ← exprMemEq stated memory do return none
    return some (← `((MemoryBelow.form $below _ (by cil_caller_allocation)).trans $fact))
  if operation.isAppOfArity ``SpanView.validate 2 then
    let some viewExpr := argument? operation 0 | return none
    let some stated := argument? operation 1 | return none
    unless ← exprMemEq stated memory do return none
    let viewW ← whnf viewExpr
    if let some #[refExpr, _, _, _] := argumentsOf? viewW ``SpanView.mk 4 then
      if (argumentsOf? (← whnf refExpr) ``ManagedReference.address 1).isSome then
        return some
          (← `((MemoryBelow.spanView_validate $below (by cil_caller_allocation)).trans $fact))
  return none

/-- Restate each named read or formed reference of `memory` below the watermark of `below`, a
    store that keeps that memory, at the memory after it and under the same name. A fact
    whose reference is not shown older than the watermark stays as it is. -/
private def carrySnapshotReads (scope : SnapshotScope) (memory : Expr) (below : Ident) :
    TacticM Unit := do
  let carried ← withMainContext do
    let mut found : Array (LocalDecl × Term) := #[]
    for declaration in accessibleDeclarations (← getLCtx) (← memoryWindowStart memory) do
      if declaration.userName.hasMacroScopes then continue
      let fact := mkIdent declaration.userName
      let type ← instantiateMVars declaration.type
      if let some transport ← snapshotCarried? memory below fact type then
        found := found.push (declaration, transport)
    return found
  let produced ← producedByWalk memory
  for (earlier, transport) in carried do
    let saved ← saveState
    try
      evalTactic (← `(tactic| cil_strict cil_have_by $(mkIdent earlier.userName):ident :=
        $transport))
      -- The restated fact has the name, so one at a memory the walk made is out of reach and is
      -- cleared; one at the caller's memory stays.
      if produced then scope.superseded.modify (·.push earlier.fvarId)
    catch _ => saved.restore

/-- The slots a frame's locals list before `slots`, with the layout equation that states
    them when the list itself does not reduce to them. -/
private def snapshotLeadingSlots (locals slots : Expr) :
    TacticM (Array Expr × Option Expr) := withMainContext do
  let leading (layout : Expr) : MetaM (Option (Array Expr)) := do
    let mut skipped := #[]
    let mut rest := layout
    for _ in [:64] do
      if ← withNewMCtxDepth (isDefEq rest slots) then return some skipped
      let exposed ← whnf rest
      let some #[_, slot, following] := argumentsOf? exposed ``List.cons 3 | return none
      skipped := skipped.push slot
      rest := following
    return none
  if let some skipped ← leading locals then return (skipped, none)
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let some (_, stated, layout) := (← instantiateMVars declaration.type).consumeMData.eq?
      | continue
    unless ← withNewMCtxDepth (isDefEq stated locals) do continue
    if let some skipped ← leading layout then return (skipped, some declaration.toExpr)
  throwError "The homes cover no suffix of the frame's locals"

/-- Derive `MemoryBelow entered.nextIdentity entered current` from `ConstructStorage` and
    `CallResult`, `EntryMemory`, or `enterFrame` when no standalone `MemoryBelow` exists yet. -/
private def deriveMemoryBelow (entered current : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let lctx ← getLCtx
  let mut constructStorages : Array (Expr × Expr × Expr × Expr) := #[]
  let mut callResults : Array (Expr × Expr × Expr) := #[]
  for step in [:lctx.numIndices] do
    let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if let some #[w, src, dst] := argumentsOf? type ``MemoryBelow 3 then
      if (← exprMemEq src entered) && (← exprMemEq dst current) then
        let enteredNext := mkApp (mkConst ``Memory.nextIdentity) entered
        if ← withNewMCtxDepth (isDefEq w enteredNext) then
          return some decl.toExpr
    else if let some (ep, src, dst) ← entryMemoryFromDecl? decl then
      if (← exprMemEq src entered) && (← exprMemEq dst current) then
        try return some (← mkAppM ``EntryMemory.kept #[ep]) catch _ => pure ()
    else if let some #[cBefore, cUpdated, cTemp, cSize] :=
        argumentsOf? type `CIL.Safety.ConstructStorage 4 then
      if ← exprMemEq cBefore entered then
        constructStorages := constructStorages.push (decl.toExpr, cUpdated, cTemp, cSize)
    else if type.isAppOf ``CallResult then
      let args := type.getAppArgs
      if args.size ≥ 3 then
        if ← exprMemEq args[args.size - 2]! current then
          callResults := callResults.push (decl.toExpr, args[args.size - 3]!, args[args.size - 2]!)
    else if let some (_, lhs, rhs) := type.eq? then
      if let some #[_, _, src] := argumentsOf? lhs ``enterFrame 3 then
        if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
          if let some #[_, _, _, dst] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
            if (← exprMemEq src entered) && (← exprMemEq dst current) then
              try
                return some (← mkAppOptM ``enterFrame_preserves_caller_memory
                  #[none, none, none, none, none, some decl.toExpr])
              catch _ => pure ()
    else if let .const structName _ := type.getAppFn then
      for sf in findStructFieldsByEqLhsHead env structName ``enterFrame do
        try
          let sp ← mkProjection decl.toExpr sf
          let st := (← instantiateMVars (← inferType sp)).consumeMData
          if let some (_, lhs, rhs) := st.eq? then
            if let some #[_, _, src] := argumentsOf? lhs ``enterFrame 3 then
              if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                if let some #[_, _, _, dst] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
                  if (← exprMemEq src entered) && (← exprMemEq dst current) then
                    return some (← mkAppOptM ``enterFrame_preserves_caller_memory
                      #[none, none, none, none, none, some sp])
        catch _ => pure ()
  if env.contains `CIL.Safety.ConstructStorage.confined_nil then
    for (sProof, updated, temp, sz) in constructStorages do
      for (cProof, cBefore, cAfter) in callResults do
        if ← exprMemEq cBefore updated then
          try
            let framedRaw ← mkAppM ``CallResult.framed #[cProof]
            let entryType ← mkAppM ``Prod #[mkConst ``Reference, mkConst ``Nat]
            let singlePair ← mkAppM ``Prod.mk #[temp, sz]
            let singleList := mkApp3 (mkConst ``List.cons [Level.zero]) entryType singlePair
              (mkApp (mkConst ``List.nil [Level.zero]) entryType)
            let framedClean ← mkExpectedTypeHint framedRaw
              (mkApp3 (mkConst ``Confined) singleList updated cAfter)
            let confinedNil ← mkAppM `CIL.Safety.ConstructStorage.confined_nil
              #[sProof, framedClean]
            return some (← mkAppM ``Confined.nil_memoryBelow #[confinedNil])
          catch _ => pure ()
  return none

/-- Evidence in scope that `current` retains the access of `entered`, as `AccessBelow`. -/
private def snapshotRetainedAccess (scope : SnapshotScope) (entered current : Expr) :
    TacticM Term := withMainContext do
  let declarations := declarationsFrom (← getLCtx) (← memoryWindowStart entered)
  let linked (head : Name) : MetaM (Option Expr) := do
    for declaration in declarations.reverse do
      if isWalkTailAlias declaration then continue
      let type := (← instantiateMVars declaration.type).consumeMData
      let some #[_, source, target] := argumentsOf? type head 3 | continue
      unless ← exprMemEq source entered do continue
      unless ← exprMemEq target current do continue
      return some declaration.toExpr
    return none
  if let some retained ← linked ``AccessBelow then return ← Term.exprToSyntax retained
  let preserved? ← do
    if let some p ← linked ``MemoryBelow then pure (some p)
    else deriveMemoryBelow entered current
  let some preserved := preserved?
    | throwError "No evidence that the current memory retains the homes' access"
  -- Stated as `AccessBelow`, the link follows each later store under one watermark.
  assertSnapshotFact scope `snapshotRetained (← mkAppM ``MemoryBelow.accessBelow #[preserved])

/-- Introduces the conjuncts of `proof`, a chain `a ∧ b ∧ c`, as hypotheses under `names` by
    projection. `obtain` splits each conjunct by cases, which searches the whole context for
    the hypotheses that depend on it. -/
private def introConjuncts (proof : Expr) (names : Array Ident) : TacticM Unit :=
    withMainContext do
  let mut rest := proof
  let mut restType ← instantiateMVars (← inferType proof)
  for position in [:names.size] do
    let name := names[position]!
    if position + 1 == names.size then
      replaceMainGoal [(← addFact (← getMainGoal) name.getId restType rest).2]
      break
    let some #[left, right] := argumentsOf? (← whnf restType) ``And 2
      | throwError "{snapshotReader}: expected a conjunction in the store evidence"
    let component := mkApp3 (mkConst ``And.left) left right rest
    replaceMainGoal [(← addFact (← getMainGoal) name.getId left component).2]
    rest := mkApp3 (mkConst ``And.right) left right rest
    restType := right

/-- Introduces the witness and the conjuncts of the hypothesis `located : ∃ witness, a ∧ b ∧ c`,
    as `obtain` does, without its search of the whole context for hypotheses that depend on the
    case split. The hypotheses that only carry the split are left for `scope` to clear. -/
private def introWitness (scope : SnapshotScope) (located witness : Ident)
    (conjuncts : Array Ident) : TacticM Unit := do
  let rest := mkIdent (← mkFreshUserName `snapshotRest)
  evalTactic (← `(tactic| refine Exists.elim $located (fun $witness $rest => ?_)))
  let context ← withMainContext getLCtx
  let some carried := context.findFromUserName? rest.getId
    | throwError "{snapshotReader}: the store's evidence was not introduced"
  if let some introduced := context.findFromUserName? witness.getId then
    recordWalkVariable introduced.fvarId
  introConjuncts carried.toExpr conjuncts
  scope.superseded.modify (·.push carried.fvarId)
  withMainContext do
    if let some source := (← getLCtx).findFromUserName? located.getId then
      scope.superseded.modify (·.push source.fvarId)

/-- Close a home's kind lookup `kinds[index]? = some _` with a supplied fact that states it, or
    that states the numeric spec at that index. -/
syntax "cil_snapshot_kind" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| cil_snapshot_kind [$facts:term,*]) => do
    for fact in facts.getElems do
      let saved ← saveState
      try
        evalTactic (← `(tactic| cil_strict first
          | exact $fact
          | exact numericKinds_getElem? $fact))
        return
      catch _ => saved.restore
    throwError "No supplied fact states the local's kind at this index"

/-- Discover a selected writable home without exposing the concrete frame's slot list. Homes
    stated at an earlier memory, or after leading slots without byte homes, are used when the
    context shows that the current memory retains their access. A kind lookup that does not
    compute, over opaque kinds or at a symbolic index, is closed from `facts`; a symbolic index
    is taken only when no leading slot is skipped. A store can consume a concrete current
    home directly, without introducing temporary hypotheses for its slot, bound and access. -/
private def prepareSnapshotHome (scope : SnapshotScope) (memory frame index : Expr)
    (facts : Array Term)
    (store? : Option (Expr → Expr → Expr → Expr → TacticM (Option Expr)) := none) :
    TacticM (Option Expr) := withMainContext do
  -- The facts about the home that only this store reads are cleared when the store is done.
  let supersede (names : Array Ident) : TacticM Unit := withMainContext do
    for name in names do
      if let some declaration := (← getLCtx).findFromUserName? name.getId then
        scope.superseded.modify (·.push declaration.fvarId)
  let locals ← mkAppM ``Frame.locals #[frame]
  let context ← getLCtx
  for step in [:context.numIndices] do
    let some declaration := context.decls[context.numIndices - 1 - step]! | continue
    if declaration.isImplementationDetail || isWalkTailAlias declaration then continue
    -- A hypothesis that is not about homes, and has no metavariable to instantiate, is skipped
    -- without allocating, since the context holds one for each store.
    let env ← getEnv
    let stated := declaration.type.consumeMData
    let hasCheckedHomes := match stated.getAppFn.constName? with
      | some n =>
        n.getRoot != `CIL && n != ``Eq && n != ``And && n != ``LE.le && n != ``LT.lt &&
          (env.contains (n ++ `writableHomes) || env.contains (n ++ `completeHomes) ||
           (findStructFieldByHead? env n ``CompleteWritableHomes).isSome)
      | none => false
    unless declaration.type.hasMVar || stated.isAppOfArity ``NumericHomes 4 ||
        stated.isAppOfArity ``CompleteWritableHomes 4 ||
        stated.isAppOfArity ``WritableHomes 4 ||
        stated.isAppOfArity ``LoopFrame 6 || hasCheckedHomes do continue
    let saved ← saveState
    try
      let type := (← instantiateMVars declaration.type).consumeMData
      -- When the frame's local slot at `index` is concretely `.bytes kind ref`, use that exact
      -- reference directly for `WritableHomes`, `CompleteWritableHomes`, `NumericHomes`,
      -- `LoopFrame.homes`, and `Checked.writableHomes` so `ldloca` and `stloc` preserve concrete
      -- home identities instead of introducing fresh names.
      let concreteWritable? : Option (Expr × Expr × Expr) ←
        if let some #[entered, _, _, slots] := argumentsOf? type ``WritableHomes 4 then
          pure (some (declaration.toExpr, entered, slots))
        else if let some #[entered, _, _, slots] :=
            argumentsOf? type ``CompleteWritableHomes 4 then
          if (← whnfR slots).consumeMData.isAppOf ``List.cons then
            pure (some (← mkAppM ``CompleteWritableHomes.writable #[declaration.toExpr],
              entered, slots))
          else pure none
        else if let some #[entered, _, _, slots] := argumentsOf? type ``NumericHomes 4 then
          if (← whnfR slots).consumeMData.isAppOf ``List.cons then
            pure (some (← mkAppM ``NumericHomes.writable #[declaration.toExpr], entered, slots))
          else pure none
        else if let some #[_, _, entered, _, slots, _] := argumentsOf? type ``LoopFrame 6 then
          pure (some (← mkAppM ``LoopFrame.homes #[declaration.toExpr], entered, slots))
        else if hasCheckedHomes then
          if let some (whProof, entered, _, slots) ← writableHomesFromDecl? declaration then
            pure (some (whProof, entered, slots))
          else pure none
        else pure none
      if let some (writableProof, entered, slots) := concreteWritable? then
        if slots == locals || (← withNewMCtxDepth (isDefEq slots locals)) then
          let slotLookup ← mkAppM ``GetElem?.getElem? #[locals, index]
          let rec nthCons? : Expr → Nat → Option Expr
            | e, 0 =>
              match argumentsOf? e.consumeMData ``List.cons 3 with
              | some #[_, hd, _] => some hd
              | _ => none
            | e, n + 1 =>
              match argumentsOf? e.consumeMData ``List.cons 3 with
              | some #[_, _, tl] => nthCons? tl n
              | _ => none
          let directSlot? ← match ← getNatValue? index with
            | some idxNat => pure (nthCons? (← whnfR slots) idxNat)
            | none => pure none
          let slotVal? ← match directSlot? with
            | some v => pure (some v)
            | none =>
              match argumentsOf? (← whnf slotLookup) ``Option.some 2 with
              | some #[_, v] => pure (some v)
              | _ => pure none
          if let some slotVal := slotVal? then
            if let some #[kindExpr, refExpr] :=
                argumentsOf? (← whnfR slotVal) ``LocalSlot.bytes 2 then
              let current ← exprMemEq entered memory
              let kindW ← whnf kindExpr
              if current then
                let optSome := mkApp2 (mkConst ``Option.some [Level.zero])
                  (mkConst ``LocalSlot) (mkApp2 (mkConst ``LocalSlot.bytes) kindW refExpr)
                let slotType ← mkEq slotLookup optSome
                let slotProof := mkApp2 (mkConst ``id [Level.zero]) slotType (← mkEqRefl optSome)
                if let some store := store? then
                  let beforeStore ← saveState
                  try
                    if let some proof ← store writableProof kindW refExpr slotProof then
                      return some proof
                  catch _ => pure ()
                  beforeStore.restore
                let slotName ← mkFreshUserName `snapshotSlot
                let (slotFVar, goal1) ← addFact (← getMainGoal) slotName slotType slotProof
                let (boundFVar, readyFVar, goal3) ← goal1.withContext do
                  let slotExpr := mkFVar slotFVar
                  let boundProof ← mkAppM ``WritableHomes.home_bound
                    #[writableProof, index, kindW, refExpr, slotExpr]
                  let boundName ← mkFreshUserName `snapshotBound
                  let (boundFVar, goal2) ←
                    addFact goal1 boundName (← inferType boundProof) boundProof
                  let readyProof ← mkAppM ``WritableHomes.writable_at #[writableProof, slotExpr]
                  let readyName ← mkFreshUserName `snapshotReady
                  let (readyFVar, goal3) ←
                    addFact goal2 readyName (← inferType readyProof) readyProof
                  return (boundFVar, readyFVar, goal3)
                replaceMainGoal [goal3]
                scope.superseded.modify (· ++ #[slotFVar, boundFVar, readyFVar])
                return none
              let homesTerm ← Term.exprToSyntax writableProof
              let indexTerm ← Term.exprToSyntax index
              let kindTerm ← Term.exprToSyntax kindW
              let refTerm ← Term.exprToSyntax refExpr
              let localsTerm ← Term.exprToSyntax locals
              let slot := mkIdent (← mkFreshUserName `snapshotSlot)
              let bound := mkIdent (← mkFreshUserName `snapshotBound)
              let ready := mkIdent (← mkFreshUserName `snapshotReady)
              evalTactic (← `(tactic| cil_strict cil_have_proved $slot :
                  ($localsTerm)[$indexTerm]? = some (LocalSlot.bytes $kindTerm $refTerm) := by rfl))
              let retained ← snapshotRetainedAccess scope entered memory
              let some wfEntered ← findWellFormedAt entered
                | throwError "No Memory.WellFormed evidence for entered memory"
              let wfTerm ← Term.exprToSyntax wfEntered
              let located := mkIdent (← mkFreshUserName `snapshotLocated)
              evalTactic (← `(tactic| cil_strict cil_have_by $located :=
                WritableHomes.home_retained $homesTerm $wfTerm $retained
                  (by first | exact Nat.le_refl _ | cil_cheap_assumption | omega)
                  $indexTerm $kindTerm $refTerm $slot))
              introConjuncts (← withMainContext <| Term.elabTerm located none) #[bound, ready]
              supersede #[slot, bound, ready]
              return none
      if type.isAppOfArity ``WritableHomes 4 then continue
      let some (proof, _, _, _) ← completeWritableHomesFromDecl? declaration | continue
      -- An untyped `have` declares its fact at an assigned metavariable, which has no arguments.
      let type := (← instantiateMVars (← inferType proof)).consumeMData
      let some #[entered, _, _, slots] := argumentsOf? type ``CompleteWritableHomes 4
        | throwError "{snapshotReader}: expected complete writable homes, but found\
            {indentExpr type}"
      let home := mkIdent (← mkFreshUserName `snapshotHome)
      let slot := mkIdent (← mkFreshUserName `snapshotSlot)
      let bound := mkIdent (← mkFreshUserName `snapshotBound)
      let ready := mkIdent (← mkFreshUserName `snapshotReady)
      let current ← exprMemEq entered memory
      if current && (← withNewMCtxDepth (isDefEq slots locals)) then
        let homes ← assertSnapshotFact scope `snapshotHomes proof
        let index ← Term.exprToSyntax index
        let located := mkIdent (← mkFreshUserName `snapshotLocated)
        evalTactic (← `(tactic| cil_have_by $located := CompleteWritableHomes.home_at $homes
          $index _ (by first | rfl | cil_snapshot_kind [$facts,*])))
        introWitness scope located home #[slot, bound, ready]
        supersede #[slot, bound, ready]
        return none
      let (skipped, layout) ← snapshotLeadingSlots locals slots
      let position ← getNatValue? (← whnfR index)
      if position.isNone && !skipped.isEmpty then
        throwError "The local index is not a numeral and leading slots are skipped"
      unless position.all (skipped.size ≤ ·) do throwError "The local precedes the homes"
      let indexTerm ← Term.exprToSyntax index
      -- A symbolic index is its own position among the homes, which then skip no slot.
      let inner : Term := match position with
        | some position => Syntax.mkNumLit (toString (position - skipped.size))
        | none => indexTerm
      let outer : Term := match position with
        | some position => Syntax.mkNumLit (toString position)
        | none => indexTerm
      let retained ← if current then
          `(term| (MemoryBelow.refl (Memory.nextIdentity $(← Term.exprToSyntax entered))
            $(← Term.exprToSyntax entered)).accessBelow)
        else snapshotRetainedAccess scope entered memory
      let homes ← Term.exprToSyntax proof
      let skippedTerms ← skipped.mapM (Term.exprToSyntax ·)
      let layoutTerm ← layout.mapM (Term.exprToSyntax ·)
      -- A statement over the leading slots is restated over the frame's own locals.
      let restate (statement : Term) : TacticM (TSyntax `tactic) := do
        -- The position `[].length + index` of a symbolic index is `index` only by rewriting.
        let stated ← if position.isSome then `(tactic| exact $statement) else
          `(tactic| simpa only [List.nil_append, List.length_nil, Nat.zero_add] using $statement)
        match layoutTerm with
        | some layout => `(tactic| first
            | $stated:tactic
            | (rw [$layout:term]; $stated:tactic))
        | none => pure stated
      let localsTerm ← Term.exprToSyntax locals
      let raw := mkIdent (← mkFreshUserName `snapshotSlot)
      let located := mkIdent (← mkFreshUserName `snapshotLocated)
      let some wfEntered ← findWellFormedAt entered
        | throwError "No Memory.WellFormed evidence for entered memory"
      let wfTerm ← Term.exprToSyntax wfEntered
      evalTactic (← `(tactic| cil_strict cil_have_by $located :=
        CompleteWritableHomes.home_retained $homes $wfTerm $retained
          (by first | exact Nat.le_refl _ | cil_cheap_assumption | omega) [$skippedTerms,*]
          $inner _ (by first | rfl | cil_snapshot_kind [$facts,*])))
      introWitness scope located home #[raw, bound, ready]
      let kind ← withMainContext do
        let found ← instantiateMVars (← inferType (← Term.elabTerm raw none))
        let some (_, _, selected) := found.eq? | throwError "Unexpected home lookup"
        let some kind := (lastArgument? selected).bind (argument? · 0)
          | throwError "{snapshotReader}: expected a byte slot, but found{indentExpr selected}"
        Term.exprToSyntax (← whnf kind)
      evalTactic (← `(tactic| cil_strict cil_have_proved $slot :
          ($localsTerm)[$outer]? = some (LocalSlot.bytes $kind $home) := by
            $(← restate raw):tactic))
      unless skipped.isEmpty do
        let (covered, statement) ← withMainContext do
          let covered ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
            (← `(term| WritableHomes.after_skipped
              (CompleteWritableHomes.writable $homes) [$skippedTerms,*]
              (by first
                | (simp; done)
                | (simp only [List.mem_singleton, forall_eq]; assumption)))) none
          let stated ← instantiateMVars (← inferType covered)
          pure (← Term.exprToSyntax covered, ← Term.exprToSyntax
            (mkAppN stated.getAppFn (stated.getAppArgs.set! 3 locals)))
        let writable := mkIdent (← mkFreshUserName `snapshotHomes)
        evalTactic (← `(tactic| cil_strict cil_have_proved $writable : $statement := by
          $(← restate covered):tactic))
        supersede #[writable]
      supersede #[raw, slot, bound, ready]
      return none
    catch error =>
      saved.restore
      trace[CIL.snapshots] "{error.toMessageData}"
  return none

/-- The names a store takes for the memory it produces, its step, the snapshots, formation,
    `MemoryBelow`, `AccessBelow` and write about that memory: `storedLocal`, `storingLocal`,
    `localSnapshots`, `localFormed`, `localBelow`, `localAccess` and `localWrite`, or all
    seven with the first suffix `_1`, `_2` that leaves each unused. -/
private def snapshotStoreNames : TacticM (Array Ident) := withMainContext do
  let index := firstUnusedSuffix (← getLCtx) snapshotStoreBases
  return snapshotStoreBases.map fun base => mkIdent (suffixedName index base)

/-- What a numeric local store leaves for the walk that took it. -/
private structure SnapshotStored where
  /-- The snapshots about the memory the store produced. -/
  snapshots : Term
  /-- The store's proved step. -/
  stepped : Term
  /-- The memory the store wrote to. -/
  source : Expr
  /-- The name of the store's `MemoryBelow` evidence from `source`. -/
  below : Ident

/-- The local index the snapshots track for `operation` of `method`: a `stloc` (`ldloc` unless
    `store`) by its index, or a homed `starg` (`ldarg`) at its home slot with the proof of that
    home. None for any other instruction, including an argument without a home. -/
private def snapshotLocal? (method operation : Expr) (store : Bool) :
    MetaM (Option (Expr × Option Expr)) := do
  let (localOp, argumentOp) := if store then (``CIL.Instruction.stloc, ``CIL.Instruction.starg)
    else (``CIL.Instruction.ldloc, ``CIL.Instruction.ldarg)
  let some index := argument? operation 0 | return none
  if operation.isAppOfArity localOp 1 then return some (index, none)
  unless operation.isAppOfArity argumentOp 1 do return none
  let some (slot, access) ← ResolutionFacts.argumentHome? method index | return none
  return some (slot, some access)

/-- The method `methodFound` finds and the instruction `instructionFound` fetches from it. -/
private def snapshotFetched (methodFound instructionFound : Term) : TacticM (Expr × Expr) :=
  withMainContext do
    let methodProof ← Term.elabTerm methodFound none
    let some (_, _, found) := (← instantiateMVars (← inferType methodProof)).eq?
      | throwError "Expected a method lookup"
    let instructionProof ← Term.elabTerm instructionFound none
    let some (_, _, instruction) := (← instantiateMVars (← inferType instructionProof)).eq?
      | throwError "Expected an instruction lookup"
    let some operation ← cilReducedOp? (← lastArgument snapshotReader instruction)
      | throwError "The local instruction is not concrete"
    return (← lastArgument snapshotReader found, operation)

/-- Whether the snapshots track the fetched instruction named `operation` as a numeric local
    store, or as a load unless `store`; an argument instruction counts only with a home. -/
private def snapshotTracks (operation : Name) (methodFound instructionFound : Term)
    (store : Bool) : TacticM Bool := do
  if operation == (if store then ``CIL.Instruction.stloc else ``CIL.Instruction.ldloc) then
    return true
  unless operation == (if store then ``CIL.Instruction.starg else ``CIL.Instruction.ldarg) do
    return false
  let (method, fetched) ← snapshotFetched methodFound instructionFound
  return (← snapshotLocal? method fetched store).isSome

/-- Instantiate `declName` with fresh metavariables for all binders, unifying each provided
    argument in `args` in order while leaving `none` positions as unsolved metavariables. -/
private def mkAppWithHoles (declName : Name) (args : Array (Option Expr)) : MetaM Expr := do
  let fn ← mkConstWithFreshMVarLevels declName
  let fnType ← inferType fn
  let (mvars, _, _) ← forallMetaTelescopeReducing fnType (some args.size)
  unless mvars.size == args.size do
    throwError "{snapshotReader}: expected {args.size} binders for `{declName}`, found {mvars.size}"
  for i in [:args.size] do
    if let some arg := args[i]! then
      let expectedType ← instantiateMVars (← inferType mvars[i]!)
      let argType ← instantiateMVars (← inferType arg)
      unless ← isDefEq expectedType argType do
        throwError "{snapshotReader}: argument {i} of `{declName}` has incompatible type"
      unless ← isDefEq mvars[i]! arg do
        throwError "{snapshotReader}: failed to unify argument {i} of `{declName}`"
  return mkAppN fn mvars

/-- Store one numeric local and return its updated snapshot collection with the step taken.
    With `supplied`, the step is the one `facts` prove, to the memory they state, and the
    snapshots are about that memory. -/
private def snapshotStore (snapshot methodFound instructionFound : Term)
    (facts : Array Term) (automatic := false) (supplied := false) :
    TacticM SnapshotStored := withMainContext do
  let some runTerm := (← getMainTarget).find? (·.isAppOf ``run)
    | throwError "Expected a checked run equality"
  let some #[_, _, _, runPc, runArgs, runFrame, runStack, memory] := argumentsOf? runTerm ``run 8
    | throwError "Expected a checked run"
  let (method, operation) ← snapshotFetched methodFound instructionFound
  let stack ← whnfR runStack
  let some #[_, operand, remaining] := argumentsOf? stack ``List.cons 3
    | throwError "The local store has no operand"
  let value ← whnfR operand
  let some #[scalar] := argumentsOf? value ``Value.scalar 1
    | throwError "The local store is not numeric"
  let some (storedIndex, home) ← snapshotLocal? method operation true
    | throwError "The instruction is not a numeric local store"
  let scope ← SnapshotScope.start
  -- A concrete slot and value determine every store premise except formation. The store
  -- theorem still checks the snapshot, slot, encoding and access at the current memory.
  let directStore (homes kind reference slot : Expr) : TacticM (Option Expr) := do
    unless [``CIL.LocalKind.word32, ``CIL.LocalKind.word64, ``CIL.LocalKind.vector128,
        ``CIL.LocalKind.vector256, ``CIL.LocalKind.vector512].contains
        (kind.getAppFn.constName?.getD .anonymous) do return none
    let encoding := mkApp2 (mkConst ``localNumber) kind scalar
    let encoded ← whnf encoding
    let some #[_, _, number] := argumentsOf? encoded ``Except.ok 3 | return none
    let some formed ← findWellFormedAt memory | return none
    let snapshots ← Term.withoutErrToSorry <| Term.elabTerm snapshot none
    let ready ← mkAppM ``WritableHomes.writable_at #[homes, slot]
    let proof ← mkAppOptM ``LocalSnapshots.store
      #[some method, some runPc, some storedIndex, some runArgs, some remaining, some runFrame,
        some memory, some memory, none, none, none, some snapshots, some homes, some formed,
        some kind, some reference, some scalar, some number, some (← mkEqRefl encoded),
        some slot, some ready]
    let proof ← instantiateMVars proof
    if proof.hasMVar then return none
    return some proof
  let direct? ← if automatic then
      prepareSnapshotHome scope memory runFrame storedIndex facts
        (if !supplied && home.isNone then some directStore else none)
    else pure none
  let (proof, known, bridge) ← if let some proof := direct? then
      pure (proof, none, none)
    else if !supplied && home.isNone then
      -- Direct kernel construction avoids delaborating `frame`, `stack`, and `scalar` on every
      -- `stloc`.
      let proof ← withMainContext do
        let knownTy ← mkArrow (mkConst ``Nat)
          (mkApp (mkConst ``Option [Level.zero]) (mkConst ``CIL.Value))
        let knownMVar ← mkFreshExprMVar (some knownTy)
        let snapExpected := mkApp3 (mkConst ``LocalSnapshots) memory
          (mkApp (mkConst ``Frame.locals) runFrame) knownMVar
        let snapExpr ← Term.withoutErrToSorry <| Term.elabTerm snapshot (some snapExpected)
        let raw ← mkAppWithHoles ``LocalSnapshots.store
          #[some method, some runPc, some storedIndex, some runArgs, some remaining, some runFrame,
            none, some memory, none, none, none, some snapExpr,
            none, none, none, none, some scalar, none, none, none, none]
        for pendingGoal in ← getMVars raw do
          unless ← pendingGoal.isAssigned do
            let type ← instantiateMVars (← pendingGoal.getType)
            if let some (_, left, _) := type.eq? then
              if left.isAppOf ``getElem? then solveSnapshotPremise pendingGoal facts
        for pendingGoal in ← getMVars raw do
          unless ← pendingGoal.isAssigned do
            if ← isProp (← pendingGoal.getType) then solveSnapshotPremise pendingGoal facts
        instantiateMVars raw
      if proof.hasMVar then throwError "The local store has unresolved snapshot premises"
      pure (proof, none, none)
    else
      let body ← Term.exprToSyntax method
      let pc ← Term.exprToSyntax runPc
      let args ← Term.exprToSyntax runArgs
      let frame ← Term.exprToSyntax runFrame
      let value ← Term.exprToSyntax scalar
      let rest ← Term.exprToSyntax remaining
      let memoryTerm ← Term.exprToSyntax memory
      -- A homed argument's store is the store to its home slot, which the snapshot lemmas state.
      let bridge ← home.mapM fun access => do
        let access ← Term.exprToSyntax access
        `(term| step_starg_home_stloc $body $pc $args $frame $memoryTerm _ (.scalar $value) $rest _
          $access)
      let known ← if supplied then
          let operationTerm ← Term.exprToSyntax operation
          let stackTerm ← Term.exprToSyntax runStack
          let known ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm (← `(term|
            (by cil_strict cil_checked_step_normalized [$facts,*] :
              step $body $operationTerm $pc $args $frame $stackTerm $memoryTerm =
                Except.ok (FrameAction.next _ _ _ _)))) none
          let known ← instantiateMVars known
          if known.hasMVar then throwError "The supplied store does not determine its result"
          pure (some (← Term.exprToSyntax known))
        else pure none
      let index ← Term.exprToSyntax storedIndex
      let localKnown ← known.mapM fun known => match bridge with
        | some bridge => `(term| ($bridge).symm.trans $known)
        | none => pure known
      let evidence ← match localKnown with
        | some known => `(term| LocalSnapshots.store_at
            (body := $body) (pc := $pc) (args := $args) (frame := $frame)
            (stack := $rest) (index := $index)
            $snapshot ?_ ?_ ?_ ?_ $value ?_ ?_ ?_ ?_ $known)
        | none => `(term| LocalSnapshots.store
            (body := $body) (pc := $pc) (args := $args) (frame := $frame)
            (stack := $rest) (index := $index)
            $snapshot ?_ ?_ ?_ ?_ $value ?_ ?_ ?_ ?_)
      let proof ← withMainContext <| Term.withoutErrToSorry <| Term.elabTerm evidence none
      let pending ← getMVars proof
      -- The home lookup determines its kind before the numeric encoding can be checked.
      for pendingGoal in pending do
        unless ← pendingGoal.isAssigned do
          let type ← instantiateMVars (← pendingGoal.getType)
          if let some (_, left, _) := type.eq? then
            if left.isAppOf ``getElem? then solveSnapshotPremise pendingGoal facts
      for pendingGoal in pending do
        unless ← pendingGoal.isAssigned do
          if ← isProp (← pendingGoal.getType) then solveSnapshotPremise pendingGoal facts
      let proof ← instantiateMVars proof
      if proof.hasMVar then throwError "The local store has unresolved snapshot premises"
      pure (proof, known, bridge)
  let names ← snapshotStoreNames
  let #[after, taken, updated, formed, below, retained, written, grownName] := names
    | throwError "{snapshotReader}: expected eight store names, but there are {names.size}"
  let stepped ← match known with
    | some known =>
      introConjuncts proof #[updated, formed, below, retained, written]
      pure known
    | none =>
      -- The conjuncts follow the memory the store produced.
      let locatedName ← mkFreshUserName `snapshotStored
      let (_, nextGoal) ← withMainContext do
        addFact (← getMainGoal) locatedName (← inferType proof) proof
      replaceMainGoal [nextGoal]
      let located := mkIdent locatedName
      introWitness scope located after #[taken, updated, formed, below, retained, written]
      match bridge with
      | some bridge => `(term| ($bridge).trans $taken)
      | none => pure (taken : Term)
  -- The remembered value is stated as the value a load pushes, not as its `localResult`. Only
  -- this store's value is restated: rebuilding the earlier updates would copy each of them again.
  withMainContext do
    if let some declaration := (← getLCtx).findFromUserName? updated.getId then
      let stated ← instantiateMVars declaration.type
      if let some #[produced, slots, chain] := argumentsOf? stated ``LocalSnapshots 3 then
        if let some #[known, slot, remembered] := argumentsOf? chain ``rememberLocal 3 then
          let reduced ← reduceLocalResults remembered
          unless reduced == remembered do
            let restated := mkApp3 stated.getAppFn produced slots
              (mkApp3 chain.getAppFn known slot reduced)
            replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq declaration.fvarId restated]
  preserveSnapshotAccess scope written
  if automatic then
    scope.replaceCarried snapshot
    withMainContext do
      let writtenExpr ← match (← getLCtx).findFromUserName? written.getId with
        | some decl => pure decl.toExpr
        | none => Term.elabTerm written none
      let eqNext ← mkAppM ``write_nextIdentity #[writtenExpr]
      let symEq ← mkEqSymm eqNext
      let grown ← mkAppM ``Nat.le_of_eq #[symEq]
      discard <| assertSnapshotFact scope grownName.getId grown (named := true)
    preserveSnapshotFacts scope written below
    -- Caller buffers and reads below the homes' watermark hold unchanged after the store.
    loopCarryBelow memory below scope.superseded
    carrySnapshotReads scope memory below
  clearSuperseded (← scope.superseded.get)
  return { snapshots := updated, stepped, source := memory, below }

/-- The value the chain of updates `known` remembers at `index`: the result of the latest
    `rememberLocal` at that index, stepping past `forgetLocals` blocks that do not list `index`,
    and reading initial `knownLocals` lists from `bind_entry`. -/
private partial def rememberedAt? (known : Expr) (index : Nat) : MetaM (Option Expr) := do
  if known.isAppOfArity ``rememberLocal 3 then
    let some updated ← getNatValue? (known.getArg! 1) | return none
    if updated == index then
      -- `rememberLocal known index result` is `fun slot => if slot = index then some result ...`.
      return some (known.getArg! 2)
    return ← rememberedAt? (known.getArg! 0) index
  if known.isAppOfArity ``forgetLocals 2 then
    for (_, entry) in ← listEntries (known.getArg! 0) do
      let some forgotten ← getNatValue? entry | return none
      if forgotten == index then return none
    return ← rememberedAt? (known.getArg! 1) index
  if known.isAppOfArity ``knownLocals 1 then
    let entries ← listEntries (known.getArg! 0)
    if let some (_, entry) := entries[index]? then
      if let some #[_, val] := argumentsOf? (← whnf entry) ``Option.some 2 then
        return some val
  return none

/-- Read the remembered value at the current run's exact frame and stack. Returns the proof
    term and any temporary local hypothesis introduced so the caller can clear it after stepping. -/
private def snapshotLoad (snapshot methodFound instructionFound : Term)
    (facts : Array Term) : TacticM (Term × Option FVarId) := withMainContext do
  let some runTerm := (← getMainTarget).find? (·.isAppOf ``run)
    | throwError "Expected a checked run"
  let some #[_, _, _, runPc, runArgs, runFrame, runStack, memory] := argumentsOf? runTerm ``run 8
    | throwError "Expected a checked run"
  let (method, operation) ← snapshotFetched methodFound instructionFound
  let some (loadedIndex, home) ← snapshotLocal? method operation false
    | throwError "The instruction is not a numeric local load"
  let snapshotProof ← Term.withoutErrToSorry <| Term.elabTerm snapshot none
  let snapshotType ← instantiateMVars (← inferType snapshotProof)
  let some #[_, _, known] := argumentsOf? snapshotType ``LocalSnapshots 3
    | throwError "Expected local snapshots at the current memory"
  -- Read remembered values directly. Even a small value may sit in a large frame and stack.
  if let some position ← getNatValue? (← whnfR loadedIndex) then
    if let some stored ← rememberedAt? known position then
      if (stored.find? (·.isConstOf ``localResult)).isNone then
        let optStored := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``CIL.Value) stored
        let selected := mkApp known loadedIndex
        if ← withNewMCtxDepth (isDefEq selected optStored) then
          try
            let specType ← mkEq selected optStored
            let specProof := mkApp2 (mkConst ``id [Level.zero]) specType (← mkEqRefl optStored)
            let loadExpr ← mkAppOptM ``LocalSnapshots.load
              #[some method, some runPc, some loadedIndex, some runArgs, some runStack,
                some runFrame, some memory, some known, some snapshotProof, some stored,
                some specProof]
            let finalExpr ← match home with
              | none => pure loadExpr
              | some access =>
                let bridge ← mkAppOptM ``step_ldarg_home_ldloc
                  #[some method, some runPc, some runArgs, some runFrame, some memory, none,
                    some runStack, none, some access]
                mkEqTrans bridge loadExpr
            let loadName ← mkFreshUserName `snapshotLoad
            let (fvar, nextGoal) ← addFact (← getMainGoal) loadName
              (← instantiateMVars (← inferType finalExpr)) finalExpr
            replaceMainGoal [nextGoal]
            return (mkIdent loadName, some fvar)
          catch _ => pure ()
        let body ← Term.exprToSyntax method
        let pc ← Term.exprToSyntax runPc
        let args ← Term.exprToSyntax runArgs
        let frame ← Term.exprToSyntax runFrame
        let stack ← Term.exprToSyntax runStack
        let value ← Term.exprToSyntax stored
        let index ← Term.exprToSyntax loadedIndex
        let load ← `(term| LocalSnapshots.load (body := $body) (pc := $pc) (args := $args)
          (frame := $frame) (stack := $stack) (index := $index) $snapshot $value rfl)
        let finalLoad ← match home with
          | none => pure load
          | some access =>
            let accessT ← Term.exprToSyntax access
            let memT ← Term.exprToSyntax memory
            `(term| (step_ldarg_home_ldloc $body $pc $args $frame $memT _ $stack _ $accessT).trans
              $load)
        return (finalLoad, none)
  let body ← Term.exprToSyntax method
  let pc ← Term.exprToSyntax runPc
  let args ← Term.exprToSyntax runArgs
  let frame ← Term.exprToSyntax runFrame
  let stack ← Term.exprToSyntax runStack
  -- A homed argument's load is the load of its home slot, which the snapshot lemma states.
  let bridged (loaded : Term) : TacticM Term := do
    let some access := home | return loaded
    let access ← Term.exprToSyntax access
    let memory ← Term.exprToSyntax memory
    `(term| (step_ldarg_home_ldloc $body $pc $args $frame $memory _ $stack _ $access).trans
      $loaded)
  let selected := mkApp known loadedIndex
  if (← whnfD selected).isAppOf ``Option.none then
    throwError "The snapshots do not establish a value at this local index"
  let { ctx, simprocs, .. } ← mkSimpContext (← `(tactic| simp only
    [rememberLocal, forgetLocals, List.contains, List.elem, beq_iff_eq,
      localResult, ite_true, ite_false, dite_true, dite_false, true_and, and_true,
      Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub,
      Nat.sub_self, Nat.add_sub_add_left, Nat.add_sub_cancel_left,
      Nat.le_add_right, Nat.add_le_add_iff_left, Nat.add_le_add_iff_right,
      Nat.add_left_cancel_iff, Nat.add_left_inj, Fin.isValue,
      $[$facts:term],*])) (eraseLocal := false)
  let (remembered, _) ← simp selected ctx simprocs
  let result ← whnfD remembered.expr
  let some #[_, loaded] := argumentsOf? result ``Option.some 2
    | throwError "The snapshots do not establish a value at this local index"
  let value ← Term.exprToSyntax loaded
  let checked ← Term.exprToSyntax (← remembered.getProof)
  let index ← Term.exprToSyntax loadedIndex
  let loaded ← `(term| LocalSnapshots.load (body := $body) (pc := $pc) (args := $args)
      (frame := $frame) (stack := $stack) (index := $index) $snapshot $value $checked)
  return (← bridged loaded, none)

/-- Extract the `run` or `invoke` call of the execution currently being stepped from `target`
    (either under `WP (Execution (fun fuel => ...))` or as the left conjunct of
    `∃ fuel ..., run/invoke ... = .ok _ ∧ post`), ignoring any unrelated `run` or `invoke`
    occurring inside the postcondition itself. -/
private def activeExecutionCall? (target : Expr) : Option Expr :=
  let target := target.consumeMData
  if target.isAppOfArity ``WP 3 then
    let exec := (target.getArg! 1).consumeMData
    if exec.isAppOfArity ``Execution 1 then
      match (exec.getArg! 0).consumeMData with
      | .lam _ _ body _ =>
        let body := body.consumeMData
        if body.isAppOfArity ``run 8 || body.isAppOfArity ``invoke 5 then some body else none
      | _ => none
    else none
  else
    let rec peelExists : Expr → Nat → Expr × Nat
      | .mdata _ inner, depth => peelExists inner depth
      | .app (.app (.const ``Exists _) _) (.lam _ _ body _), depth => peelExists body (depth + 1)
      | other, depth => (other, depth)
    let (body, depth) := peelExists target 0
    if depth == 0 then none
    else
      let eqTerm := match body.consumeMData.getAppFnArgs with
        | (``And, #[lhs, _]) => lhs.consumeMData
        | _ => body.consumeMData
      match eqTerm.eq? with
      | some (_, lhs, _) =>
        let head := lhs.consumeMData
        if head.isAppOfArity ``run 8 || head.isAppOfArity ``invoke 5 then
          match (head.getArg! 1).consumeMData with
          | .bvar i => if i < depth then some head else none
          | _ => none
        else none
      | none => none

/-- Extract the active `run` term being stepped from `target`, ignoring any unrelated `run` in
    the postcondition. -/
private def activeRunTerm? (target : Expr) : Option Expr :=
  match activeExecutionCall? target with
  | some call => if call.isAppOfArity ``run 8 then some call else none
  | none => none

/-- Whether `target` is still an active execution goal (`WP`, or existential `run`/`invoke`)
    rather than a returned postcondition. -/
private def isActiveExecutionGoal (target : Expr) : Bool :=
  target.consumeMData.isAppOf ``WP || (activeExecutionCall? target).isSome

/-- The memory of the goal's active `run`, when the goal is still stepping one. -/
private def snapshotRunMemory : TacticM (Option Expr) := do
  if (← getGoals).isEmpty then return none
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    return (activeRunTerm? target).bind (argument? · 7)

/-- State the program counter of the goal's run as a numeral when it is closed arithmetic or a
    decidable `ite`/`dite`, so the next lookup meets a numeral. -/
private def foldRunPc : TacticM Unit := foldActiveRunPc

/-- Bind a non-identifier snapshot expression once in the local context so anonymous terms such
    as `LocalSnapshots.empty _` or projections elaborate cleanly and do not get re-elaborated
    on every step. When resuming after a composed call or external write whose carried
    `LocalSnapshots` hypothesis has an inaccessible name at the active memory and frame locals,
    adopt that carried snapshot if `initial` names an earlier memory. -/
private def bindInitialSnapshot (initial : Term) : TacticM Term := do
  let adopted? ← withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let some runApp := activeRunTerm? target | return none
    let frame := runApp.getAppArgs[5]!
    let memory := runApp.getAppArgs[7]!
    let savedCheck ← saveState
    let initialSnapInfo? : Option (Expr × Expr × Expr) ← try
        let proof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm initial none
        let proof ← instantiateMVars proof
        let ty ← instantiateMVars (← inferType proof)
        if proof.hasMVar || ty.hasMVar then
          pure none
        else if let some #[snapMem, snapSlots, _] := argumentsOf? ty.consumeMData ``LocalSnapshots 3
        then
          if ← exprMemEq snapMem memory then pure none
          else pure (some (proof, snapMem, snapSlots))
        else pure none
      catch _ => pure none
      finally savedCheck.restore
    let some (snapProof, snapMem, snapSlots) := initialSnapInfo? | return none
    -- Only adopt or transport when `snapMem` precedes `memory` (not when `initial` targets a
    -- future memory such as `bump storedLocal` for an upcoming custom step).
    let checkEarlierMem : TacticM Bool := do
      if let .fvar memFVar := memory.consumeMData then
        if snapMem.containsFVar memFVar then return false
      if let (.fvar snapFVar, .fvar memFVar) := (snapMem.consumeMData, memory.consumeMData) then
        let lctx ← getLCtx
        if let (some sDecl, some mDecl) := (lctx.find? snapFVar, lctx.find? memFVar) then
          return sDecl.index < mDecl.index
      return (← deriveMemoryBelow snapMem memory).isSome
    unless ← checkEarlierMem do return none
    let locals ← mkAppM ``Frame.locals #[frame]
    let lctx ← getLCtx
    for step in [:lctx.numIndices] do
      let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
      if decl.isImplementationDetail || isWalkTailAlias decl then continue
      let erasedStr := decl.userName.eraseMacroScopes.toString
      unless erasedStr == "localSnapshots" || erasedStr.startsWith "localSnapshots_" do
        continue
      let dt := (← instantiateMVars decl.type).consumeMData
      let some #[curSnapMem, curSnapSlots, _] := argumentsOf? dt ``LocalSnapshots 3 | continue
      if (← exprMemEq curSnapMem memory) &&
          (← withNewMCtxDepth (isDefEq curSnapSlots locals)) then
        return some (← Term.exprToSyntax decl.toExpr)
    -- If no carried snapshot exists yet at `memory` (e.g. after plain `cil_contract_construct` or
    -- a hand `WP.enter`), transport `initial` across `MemoryBelow` / `ConstructStorage` +
    -- `CallResult` / `EntryMemory` / `enterFrame` automatically.
    if ← withNewMCtxDepth (isDefEq snapSlots locals) then
      if let (some formedSnap, some belowProof) ←
          (do return (← findWellFormedAt snapMem, ← deriveMemoryBelow snapMem memory)) then
        let savedTr ← saveState
        try
          let carried ← mkAppM ``LocalSnapshots.after_below #[snapProof, belowProof, formedSnap]
          let carriedTy ← instantiateMVars (← inferType carried)
          let name ← mkFreshUserName `localSnapshots
          replaceMainGoal [(← addFact (← getMainGoal) name carriedTy carried).2]
          return some (mkIdent name)
        catch _ => savedTr.restore
    return none
  if let some adopted := adopted? then return adopted
  if initial.raw.isIdent then return initial
  withMainContext do
    let name := mkIdent (← mkFreshUserName `initialSnapshots)
    let saved ← saveState
    try
      let proof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm initial none
      let proof ← instantiateMVars proof
      if proof.hasMVar then throwError "Initial snapshot has metavariables"
      let type ← instantiateMVars (← inferType proof)
      replaceMainGoal [(← addFact (← getMainGoal) name.getId type proof).2]
      return name
    catch _ =>
      saved.restore
      let target ← instantiateMVars (← getMainTarget)
      if let some runApp := target.find? (·.isAppOfArity ``run 8) then
        let frame := runApp.getAppArgs[5]!
        let memory := runApp.getAppArgs[7]!
        let locals ← mkAppM ``Frame.locals #[frame]
        let known ← mkFreshExprMVar (← mkArrow (mkConst ``Nat)
          (mkApp (mkConst ``Option [Level.zero]) (mkConst ``CIL.Value)))
        let expected ← mkAppM ``LocalSnapshots #[memory, locals, known]
        let proof ← Term.withoutErrToSorry <| Term.withSynthesize <|
          Term.elabTermEnsuringType initial (some expected)
        let proof ← instantiateMVars proof
        let type ← instantiateMVars (← inferType proof)
        replaceMainGoal [(← addFact (← getMainGoal) name.getId type proof).2]
        return name
      evalTactic (← `(tactic| cil_have_by $name:ident := $initial))
      return name

/-- Step `.ldloca index` or `.ldarga index` on a byte-backed local or parameter home using the
    frame's `WritableHomes` / `CompleteWritableHomes` / `NumericHomes` evidence. -/
private def snapshotAddress (methodFound instructionFound : Term) (facts : Array Term) :
    TacticM (Term × Option Term) := withMainContext do
  let some runTerm := (← getMainTarget).find? (·.isAppOf ``run)
    | throwError "Expected a checked run"
  let some #[_, _, _, runPc, runArgs, runFrame, runStack, memory] := argumentsOf? runTerm ``run 8
    | throwError "Expected a checked run"
  let (method, operation) ← snapshotFetched methodFound instructionFound
  let (indexExpr, argBridge?) ←
    if let some #[idx] := argumentsOf? operation ``CIL.Instruction.ldloca 1 then
      pure (idx, none)
    else if let some #[argIdx] := argumentsOf? operation ``CIL.Instruction.ldarga 1 then
      let some (slot, access) ← ResolutionFacts.argumentHome? method argIdx
        | throwError "Expected a homed parameter for ldarga"
      pure (slot, some access)
    else
      throwError "Expected a ldloca or ldarga instruction"
  let scope ← SnapshotScope.start
  discard <| prepareSnapshotHome scope memory runFrame indexExpr facts
  let proof ← withMainContext do
    let raw ← mkAppWithHoles ``step_ldloca_home
      #[some method, some runPc, some indexExpr, some runArgs, some runStack,
        some runFrame, some memory, none, none, none, none]
    for pendingGoal in ← getMVars raw do
      unless ← pendingGoal.isAssigned do
        if ← isProp (← pendingGoal.getType) then solveSnapshotPremise pendingGoal facts
    instantiateMVars raw
  if proof.hasMVar then throwError "ldloca/ldarga home lookup did not resolve"
  -- Keep `access memory home (localWidth kind) 1 true = .ok ()` and emit
  -- `form memory home = .ok home` from `step_ldloca_home`'s `ready` argument inside
  -- `withMainContext` (so hypotheses added by `prepareSnapshotHome` for never-stored `out` homes
  -- survive cleanup), letting `ret` and `call` validate the address and its write access.
  let formedName? : Option Term ← withMainContext do
    let savedForm ← saveState
    try
      let args := proof.getAppArgs
      if args.size > 0 then
        let readyProof := args.back!
        if readyProof.isFVar then
          let readyId := readyProof.fvarId!
          scope.superseded.modify (·.filter (· != readyId))
        else
          discard <| assertSnapshotFact scope `snapshotAccess readyProof
        let formedProof ← mkAppOptM ``access_reference_valid
          #[none, none, none, none, none, some readyProof]
        return some (← assertSnapshotFact scope `homeFormed formedProof)
      return none
    catch _ =>
      savedForm.restore
      return none
  let finalProof ← match argBridge? with
    | none => pure proof
    | some access => withMainContext do
      let body ← Term.exprToSyntax method
      let pc ← Term.exprToSyntax runPc
      let args ← Term.exprToSyntax runArgs
      let frame ← Term.exprToSyntax runFrame
      let stack ← Term.exprToSyntax runStack
      let memTerm ← Term.exprToSyntax memory
      let accessTerm ← Term.exprToSyntax access
      let proofTerm ← Term.exprToSyntax proof
      let bridged ← `(term|
        (step_ldarga_home_ldloca $body $pc $args $frame $memTerm _ $stack _ $accessTerm).trans
          $proofTerm)
      Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm bridged none
  let name ← assertSnapshotFact scope `snapshotLdloca finalProof
  clearSuperseded (← scope.superseded.get)
  return (name, formedName?)

/-- Prove `src.nextIdentity ≤ dst.nextIdentity` by chaining growth facts (`LE.le`, `write`,
    `CallResult.framed`, direct `Confined.grows`, `EntryMemory.grown`, `enterFrame_fresh`, and
    `ConstructStorage.grown`) in the local context. -/
private def proveNextIdentityLe (src dst : Expr) : MetaM (Option Expr) := do
  if ← exprMemEq src dst then
    let next := mkApp (mkConst ``Memory.nextIdentity) src
    return some (← mkAppM ``Nat.le_refl #[next])
  let env ← getEnv
  let mut edges : Array (Expr × Expr × Expr) := #[]
  let mut seen : Std.HashSet (FVarId × FVarId) := {}
  let pushEdge (edges : Array (Expr × Expr × Expr)) (seen : Std.HashSet (FVarId × FVarId))
      (a b p : Expr) : Array (Expr × Expr × Expr) × Std.HashSet (FVarId × FVarId) :=
    match a.consumeMData, b.consumeMData with
    | .fvar fa, .fvar fb =>
      if seen.contains (fa, fb) then (edges, seen)
      else (edges.push (a, b, p), seen.insert (fa, fb))
    | _, _ => (edges.push (a, b, p), seen)
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if let some #[_, _, lhs, rhs] := argumentsOf? type ``LE.le 4 then
      if let (some #[a], some #[b]) :=
          (argumentsOf? lhs ``Memory.nextIdentity 1, argumentsOf? rhs ``Memory.nextIdentity 1) then
        (edges, seen) := pushEdge edges seen a b decl.toExpr
    else if let some (_, lhs, rhs) := type.eq? then
      if let some #[a, _, _, _] := argumentsOf? lhs ``write 4 then
        if let some #[_, _, b] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
          try
            let eqNext ← mkAppM ``write_nextIdentity #[decl.toExpr]
            let leProof ← mkAppM ``Nat.le_of_eq #[← mkEqSymm eqNext]
            (edges, seen) := pushEdge edges seen a b leProof
          catch _ => pure ()
      else if let some #[_, _, caller] := argumentsOf? lhs ``enterFrame 3 then
        if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
          if let some #[_, _, _, entered] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
            try
              let fresh ← mkAppOptM ``enterFrame_fresh
                #[none, none, none, none, none, some decl.toExpr]
              let ext ← mkAppM ``And.left #[fresh]
              let leProof ← mkAppM ``AllocationExtension.next #[ext]
              (edges, seen) := pushEdge edges seen caller entered leProof
            catch _ => pure ()
    else if type.isAppOf ``CallResult then
      let args := type.getAppArgs
      if args.size ≥ 3 then
        let a := args[args.size - 3]!
        let b := args[args.size - 2]!
        try
          let framed ← mkAppM ``CallResult.framed #[decl.toExpr]
          let leProof ← mkAppM ``Confined.grows #[framed]
          (edges, seen) := pushEdge edges seen a b leProof
        catch _ => pure ()
    else if let some #[_, a, b] := argumentsOf? type ``Confined 3 then
      try
        let leProof ← mkAppM ``Confined.grows #[decl.toExpr]
        (edges, seen) := pushEdge edges seen a b leProof
      catch _ => pure ()
    else if let some #[a, b, _, _] := argumentsOf? type `CIL.Safety.ConstructStorage 4 then
      if env.contains `CIL.Safety.ConstructStorage.grown then
        try
          let leProof ← mkAppM `CIL.Safety.ConstructStorage.grown #[decl.toExpr]
          (edges, seen) := pushEdge edges seen a b leProof
        catch _ => pure ()
    else if let some (entryExpr, a, b) ← entryMemoryFromDecl? decl then
      try
        let leProof ← mkAppM ``EntryMemory.grown #[entryExpr]
        (edges, seen) := pushEdge edges seen a b leProof
      catch _ => pure ()
    else if let .const structName _ := type.getAppFn then
      for sf in findStructFieldsByEqLhsHead env structName ``enterFrame do
        try
          let proj ← mkProjection decl.toExpr sf
          let projType := (← instantiateMVars (← inferType proj)).consumeMData
          if let some (_, lhs, rhs) := projType.eq? then
            if let some #[_, _, caller] := argumentsOf? lhs ``enterFrame 3 then
              if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                if let some #[_, _, _, entered] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
                  let fresh ← mkAppOptM ``enterFrame_fresh
                    #[none, none, none, none, none, some proj]
                  let ext ← mkAppM ``And.left #[fresh]
                  let leProof ← mkAppM ``AllocationExtension.next #[ext]
                  (edges, seen) := pushEdge edges seen caller entered leProof
        catch _ => pure ()
  let mut frontier : Array (Expr × Option Expr) := #[(src, none)]
  let mut visited : Array Expr := #[src]
  let mut head := 0
  while head < frontier.size do
    let (cur, curProof?) := frontier[head]!
    head := head + 1
    for (a, b, edgeProof) in edges do
      unless ← exprMemEq a cur do continue
      let nextProof ← match curProof? with
        | none => pure edgeProof
        | some p => mkAppM ``Nat.le_trans #[p, edgeProof]
      if ← exprMemEq b dst then return some nextProof
      if !(← visited.anyM (exprMemEq · b)) then
        visited := visited.push b
        frontier := frontier.push (b, some nextProof)
  return none

/-- Prove `target.allocation < boundary` from `cil_caller_allocation`, `ValidCall` (including
    fields of consumer `Prop` structures and unpacked conjunctions), or reduced
    `{ ref with offset := ... }.allocation`. -/
private def proveAllocationBelow (target boundary : Expr) : TacticM Expr := withMainContext do
  let allocRaw ← mkAppM ``Reference.allocation #[target]
  let alloc ← whnf allocRaw
  let goalType ← mkAppM ``LT.lt #[allocRaw, boundary]
  let mvar ← mkFreshExprMVar goalType
  let saved ← saveState
  try
    let rem ← Tactic.run mvar.mvarId! (evalTactic (← `(tactic| cil_strict cil_caller_allocation)))
    if rem.isEmpty then
      let proof ← instantiateMVars mvar
      unless proof.hasSorry do return proof
  catch _ => pure ()
  saved.restore
  let tryValidCall (vProof callMem inputs outputs : Expr) : TacticM (Option Expr) := do
    let callNext ← mkAppM ``Memory.nextIdentity #[callMem]
    unless ← withNewMCtxDepth (isDefEq callNext boundary) do return none
    for (pos, viewRaw) in ← (try listEntries outputs catch _ => pure #[]) do
      let some (viewW, viewed, _) ← normalizeArgumentView? viewRaw | continue
      let viewedAlloc ← whnf (← mkAppM ``Reference.allocation #[viewed])
      if ← withNewMCtxDepth (isDefEq viewedAlloc alloc) then
        let savedM ← saveState
        try
          let some mem ← mkViewMemProof outputs viewW pos | continue
          let bound ← mkAppM ``ValidCall.output_bound #[vProof, mem]
          if ← isDefEq (← inferType bound) goalType then return some bound
        catch _ => pure ()
        savedM.restore
    for (pos, viewRaw) in ← (try listEntries inputs catch _ => pure #[]) do
      let some (viewW, viewed, _) ← normalizeArgumentView? viewRaw | continue
      let viewedAlloc ← whnf (← mkAppM ``Reference.allocation #[viewed])
      if ← withNewMCtxDepth (isDefEq viewedAlloc alloc) then
        let savedM ← saveState
        try
          let some mem ← mkViewMemProof inputs viewW pos | continue
          let bound ← mkAppM ``ValidCall.input_bound #[vProof, mem]
          if ← isDefEq (← inferType bound) goalType then return some bound
        catch _ => pure ()
        savedM.restore
    return none
  let tryAccessBound (accProof accType : Expr) : TacticM (Option Expr) := do
    let some (_, lhs, rhs) := accType.eq? | return none
    let some #[accMem, accRef, _, _, _] := argumentsOf? lhs ``CIL.Safety.access 5 | return none
    unless (← whnfR rhs).isAppOfArity ``Except.ok 3 do return none
    let accAlloc ← whnf (← mkAppM ``Reference.allocation #[accRef])
    unless ← withNewMCtxDepth (isDefEq accAlloc alloc) do return none
    let some wfAcc ← findWellFormedAt accMem | return none
    let savedA ← saveState
    try
      let bound ← mkAppM ``Memory.WellFormed.access_bound #[wfAcc, accProof]
      let accNext ← mkAppM ``Memory.nextIdentity #[accMem]
      if ← withNewMCtxDepth (isDefEq accNext boundary) then
        if ← isDefEq (← inferType bound) goalType then return some bound
      else if let some #[bMem] := argumentsOf? boundary.consumeMData ``Memory.nextIdentity 1 then
        if let some leProof ← proveNextIdentityLe accMem bMem then
          let lifted ← mkAppM ``Nat.lt_of_lt_of_le #[bound, leProof]
          if ← isDefEq (← inferType lifted) goalType then return some lifted
    catch _ => pure ()
    savedA.restore
    return none
  let lctx ← getLCtx
  for step in [:lctx.numIndices] do
    let some declaration := lctx.decls[lctx.numIndices - 1 - step]! | continue
    if declaration.isImplementationDetail then continue
    let type := (← instantiateMVars declaration.type).consumeMData
    let mut work : Array (Expr × Expr) := #[(declaration.toExpr, type)]
    let mut steps := 0
    while !work.isEmpty && steps < 16 do
      steps := steps + 1
      let (p, t) := work.back!
      work := work.pop
      let t := t.consumeMData
      if t.isAppOf ``MethodContract.pre then
        try
          let reduced ← reduceContractPreType t
          if reduced != t then
            work := work.push (mkApp2 (mkConst ``id [Level.zero]) reduced p, reduced)
        catch _ => pure ()
      else
        for (head, subP, subT) in ← extractByHeadFromProof p t
            #[``ValidCall, ``CIL.Safety.access] do
          if head == ``ValidCall then
            if let some #[callMem, inputs, outputs] := argumentsOf? subT ``ValidCall 3 then
              if let some bound ← tryValidCall subP callMem inputs outputs then return bound
          else if head == ``CIL.Safety.access then
            if let some bound ← tryAccessBound subP subT then return bound
  throwError "Could not prove written allocation lies below local home boundary"

/-- Carry local snapshots and frame invariants across an external write (`initobj` or caller
    output store) from `before` to `after` when the written target lies below the local homes'
    watermark. -/
private def carrySnapshotsAcrossWrite (snapshot : Term) (before after : Expr) :
    TacticM (Option Term) := withMainContext do
  let saved ← saveState
  try
    if let .fvar fid := after.consumeMData then
      recordWalkVariable fid
    let context ← getLCtx
    let mut writeDecl? : Option (LocalDecl × Expr) := none
    for step in [:context.numIndices] do
      let some decl := context.decls[context.numIndices - 1 - step]! | continue
      if decl.isImplementationDetail || isWalkTailAlias decl then continue
      let type := (← instantiateMVars decl.type).consumeMData
      let some (_, lhs, rhs) := type.eq? | continue
      let some #[wMem, wTarget, _, _] := argumentsOf? lhs ``write 4 | continue
      let some #[_, _, wAfter] := argumentsOf? rhs ``Except.ok 3 | continue
      if (← exprMemEq wMem before) && (← exprMemEq wAfter after) then
        writeDecl? := some (decl, wTarget)
        break
    let some (writeDecl, target) := writeDecl? | return none
    let snapProof ← Term.elabTerm snapshot none
    let snapType ← instantiateMVars (← inferType snapProof)
    let some #[_, slots, _] := argumentsOf? snapType ``LocalSnapshots 3 | return none
    let mut homesProof? : Option (Expr × Expr) := none
    for step in [:context.numIndices] do
      let some decl := context.decls[context.numIndices - 1 - step]! | continue
      if decl.isImplementationDetail || isWalkTailAlias decl then continue
      let some (homesExpr, _, boundary, hSlots) ← writableHomesFromDecl? decl | continue
      if ← withNewMCtxDepth (isDefEq hSlots slots) then
        homesProof? := some (homesExpr, boundary)
        break
    let some (homesExpr, boundary) := homesProof? | return none
    let (newSnap, localBelowProof?) ← try
      let older ← proveAllocationBelow target boundary
      pure (← mkAppM ``LocalSnapshots.after_write_below
        #[snapProof, homesExpr, writeDecl.toExpr, older], none)
    catch _ =>
      -- A local-home write (such as `Math.BigMul` targeting an `out` local slot) updates that
      -- slot's remembered snapshot directly via `LocalSnapshots.after_write`.
      let writeLhs := (← instantiateMVars writeDecl.type).consumeMData.eq?.map (·.2.1)
      let some wLhs := writeLhs | throwError "carrySnapshotsAcrossWrite: expected write equation"
      let some #[_, _, wBytes, _] := argumentsOf? wLhs ``write 4
        | throwError "carrySnapshotsAcrossWrite: expected write LHS"
      let some #[numExpr, wExpr] := argumentsOf? wBytes.consumeMData ``numberBytes 2
        | throwError "carrySnapshotsAcrossWrite: expected numberBytes payload"
      let some 8 ← getNatValue? (← whnf wExpr)
        | throwError "carrySnapshotsAcrossWrite: expected 8-byte word write"
      let some #[_, wordExpr] := argumentsOf? numExpr.consumeMData ``BitVec.toNat 2
        | throwError "carrySnapshotsAcrossWrite: expected BitVec.toNat payload"
      let slotTy := mkConst ``LocalSlot
      let optSlotTy := mkApp (mkConst ``Option [Level.zero]) slotTy
      let mut foundSnap? : Option (Expr × Option Expr) := none
      for (pos, slot) in ← (try listEntries slots catch _ => pure #[]) do
        if let some #[kExpr, hRef] := argumentsOf? (← whnfR slot) ``LocalSlot.bytes 2 then
          if (← whnf kExpr).isConstOf ``CIL.LocalKind.word64 &&
              (← withNewMCtxDepth (isDefEq hRef target)) then
            let rhsOpt := mkApp2 (mkConst ``Option.some [Level.zero]) slotTy slot
            let lhsGet ← mkAppM ``GetElem?.getElem? #[slots, mkNatLit pos]
            let eqTy := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) optSlotTy lhsGet rhsOpt
            let slotEq := mkApp2 (mkConst ``id [Level.zero]) eqTy (← mkEqRefl rhsOpt)
            let storedVal := mkApp (mkConst ``CIL.Value.i64) wordExpr
            let okNum := mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
              (mkConst ``ExecutionFault) (mkConst ``Nat) numExpr
            let fitsTy := mkApp3 (mkConst ``Eq [Level.succ Level.zero])
              (mkApp2 (mkConst ``Except [Level.zero, Level.zero])
                (mkConst ``ExecutionFault) (mkConst ``Nat))
              (mkApp2 (mkConst ``localNumber) (mkConst ``CIL.LocalKind.word64) storedVal) okNum
            let fitsPrf := mkApp2 (mkConst ``id [Level.zero]) fitsTy (← mkEqRefl okNum)
            let updatedSnap ← mkAppM ``LocalSnapshots.after_write
              #[snapProof, homesExpr, mkNatLit pos, mkConst ``CIL.LocalKind.word64, target,
                storedVal, numExpr, fitsPrf, slotEq, writeDecl.toExpr]
            let belowStep? ← try
                let homeBound ← mkAppM ``WritableHomes.home_bound
                  #[homesExpr, mkNatLit pos, mkConst ``CIL.LocalKind.word64, target, slotEq]
                pure (some (← mkAppM ``write_preserves_memory_below
                  #[before, after, target, wBytes, mkNatLit 1, boundary, homeBound,
                    writeDecl.toExpr]))
              catch _ => pure none
            foundSnap? := some (updatedSnap, belowStep?)
            break
      let some updated := foundSnap?
        | throwError "carrySnapshotsAcrossWrite: target is neither below boundary nor a local home"
      pure updated
    let scope ← SnapshotScope.start
    let snapName ← assertSnapshotFact scope `localSnapshots newSnap
    withMainContext do
      if let some declaration := (← getLCtx).findFromUserName? snapName.raw.getId then
        let stated ← instantiateMVars declaration.type
        if let some #[produced, sSlots, chain] := argumentsOf? stated ``LocalSnapshots 3 then
          if let some #[prevKnown, remSlot, remVal] := argumentsOf? chain ``rememberLocal 3 then
            let reduced ← reduceLocalResults remVal
            unless reduced == remVal do
              let restated := mkApp3 stated.getAppFn produced sSlots
                (mkApp3 chain.getAppFn prevKnown remSlot reduced)
              replaceMainGoal
                [← (← getMainGoal).replaceLocalDeclDefEq declaration.fvarId restated]
    if let some belowStep := localBelowProof? then
      let belowIdent ← assertSnapshotFact scope `localBelow belowStep
      for decl in declarationsFrom (← getLCtx) (← memoryWindowStart before) do
        if isWalkTailAlias decl then continue
        let dt := (← instantiateMVars decl.type).consumeMData
        if let some #[wm, _, dst] := argumentsOf? dt ``MemoryBelow 3 then
          if (← exprMemEq dst before) && (← withNewMCtxDepth (isDefEq wm boundary)) then
            let innerSaved ← saveState
            try
              let nextBelow ← mkAppM ``MemoryBelow.trans #[decl.toExpr, belowStep]
              discard <| assertSnapshotFact scope `localBelow nextBelow
            catch _ => innerSaved.restore
      if belowIdent.raw.isIdent then
        let bIdent := mkIdent belowIdent.raw.getId
        loopCarryBelow before bIdent scope.superseded
        carrySnapshotReads scope before bIdent
    -- Ensure `WellFormed after`, `localGrown`, `access`/`homeFormed`, `ValidCall`, and
    -- homes/world carry over so subsequent steps after an output `stobj` or `initobj` resume.
    let mut emittedFormed := false
    let mut carriedDirectHomes := false
    let mut loopFrameAtBefore : Array Expr := #[]
    let mut checkedCompleteAtBefore : Array Expr := #[]
    let mut checkedHomesAtBefore : Array Expr := #[]
    let savedGrown ← saveState
    try
      let eqNext ← mkAppM ``write_nextIdentity #[writeDecl.toExpr]
      let symEq ← mkEqSymm eqNext
      let grown ← mkAppM ``Nat.le_of_eq #[symEq]
      discard <| assertSnapshotFact scope `localGrown grown
    catch _ => savedGrown.restore
    for decl in declarationsFrom (← getLCtx) (← memoryWindowStart before) do
      if isWalkTailAlias decl then continue
      let type := (← instantiateMVars decl.type).consumeMData
      let innerSaved ← saveState
      try
        if let some #[m] := argumentsOf? type ``Memory.WellFormed 1 then
          if ← exprMemEq m before then
            let writeApp := (← inferType writeDecl.toExpr).appFn!.appArg!
            let formed ← mkAppM ``write_preserves_wellFormed
              #[before, after, target, ← argumentAt snapshotReader writeApp 2,
                ← argumentAt snapshotReader writeApp 3, decl.toExpr, writeDecl.toExpr]
            discard <| assertSnapshotFact scope `localFormed formed
            emittedFormed := true
        else if let some #[m, _, _, _] := argumentsOf? type ``CompleteWritableHomes 4 then
          if ← exprMemEq m before then
            let nextHomes ← mkAppM ``CompleteWritableHomes.after_write
              #[decl.toExpr, writeDecl.toExpr]
            discard <| assertSnapshotFact scope decl.userName nextHomes
              (named := !isSnapshotStoreName decl.userName)
            carriedDirectHomes := true
        else if let some #[m, _, _, _] := argumentsOf? type ``WritableHomes 4 then
          if ← exprMemEq m before then
            let nextHomes ← mkAppM ``WritableHomes.after_write
              #[decl.toExpr, writeDecl.toExpr]
            discard <| assertSnapshotFact scope decl.userName nextHomes
              (named := !isSnapshotStoreName decl.userName)
            carriedDirectHomes := true
        else if let some #[m, _, _] := argumentsOf? type ``ValidCall 3 then
          if ← exprMemEq m before then
            let nextV ← mkAppM ``ValidCall.after_write #[decl.toExpr, writeDecl.toExpr]
            discard <| assertSnapshotFact scope `localValid nextV
        else if let some #[_, _, fMem, _, _, _] := argumentsOf? type ``LoopFrame 6 then
          if ← exprMemEq fMem before then
            loopFrameAtBefore := loopFrameAtBefore.push decl.toExpr
        else if let some #[watermark, _, m] := argumentsOf? type ``AccessBelow 3 then
          if ← exprMemEq m before then
            let step ← mkAppM ``write_preserves_access_below #[writeDecl.toExpr, watermark]
            let nextAcc ← mkAppM ``AccessBelow.trans #[decl.toExpr, step]
            discard <| assertSnapshotFact scope decl.userName nextAcc
              (named := !isSnapshotStoreName decl.userName)
        else if let some #[descriptors, m] := argumentsOf? type ``StaticWorldValid 2 then
          if ← exprMemEq m before then
            let writeApp := (← inferType writeDecl.toExpr).appFn!.appArg!
            let nextWorld ← mkAppM ``write_preserves_static_world
              #[descriptors, before, after, target, ← argumentAt snapshotReader writeApp 2,
                ← argumentAt snapshotReader writeApp 3, decl.toExpr, writeDecl.toExpr]
            discard <| assertSnapshotFact scope decl.userName nextWorld
              (named := !isSnapshotStoreName decl.userName)
        else
          if let some (chExpr, hMem, _, _) ← completeWritableHomesFromDecl? decl then
            if ← exprMemEq hMem before then
              checkedCompleteAtBefore := checkedCompleteAtBefore.push chExpr
          if let some (homesExpr, hMem, _, _) ← writableHomesFromDecl? decl then
            if ← exprMemEq hMem before then
              checkedHomesAtBefore := checkedHomesAtBefore.push homesExpr
          for (head, subP, subT) in ← extractByHeadFromProof decl.toExpr type
              #[``ValidCall, ``StaticWorldValid] do
            if head == ``ValidCall then
              if let some #[vMem, _, _] := argumentsOf? subT ``ValidCall 3 then
                if ← exprMemEq vMem before then
                  let nextV ← mkAppM ``ValidCall.after_write #[subP, writeDecl.toExpr]
                  discard <| assertSnapshotFact scope `localValid nextV
            else if head == ``StaticWorldValid then
              if let some #[descriptors, wMem] := argumentsOf? subT ``StaticWorldValid 2 then
                if ← exprMemEq wMem before then
                  let writeApp := (← inferType writeDecl.toExpr).appFn!.appArg!
                  let nextWorld ← mkAppM ``write_preserves_static_world
                    #[descriptors, before, after, target, ← argumentAt snapshotReader writeApp 2,
                      ← argumentAt snapshotReader writeApp 3, subP, writeDecl.toExpr]
                  discard <| assertSnapshotFact scope `localWorld nextWorld
      catch _ => innerSaved.restore
    if !carriedDirectHomes then
      for ch in checkedCompleteAtBefore do
        let innerSaved ← saveState
        try
          let nextHomes ← mkAppM ``CompleteWritableHomes.after_write #[ch, writeDecl.toExpr]
          discard <| assertSnapshotFact scope `localHomes nextHomes
          carriedDirectHomes := true
          break
        catch _ => innerSaved.restore
    if !carriedDirectHomes then
      for lf in loopFrameAtBefore do
        let innerSaved ← saveState
        try
          let homes ← mkAppM ``LoopFrame.homes #[lf]
          let nextHomes ← mkAppM ``WritableHomes.after_write #[homes, writeDecl.toExpr]
          discard <| assertSnapshotFact scope `localHomes nextHomes
          carriedDirectHomes := true
          break
        catch _ => innerSaved.restore
    if !carriedDirectHomes then
      for ch in checkedHomesAtBefore do
        let innerSaved ← saveState
        try
          let nextHomes ← mkAppM ``WritableHomes.after_write #[ch, writeDecl.toExpr]
          discard <| assertSnapshotFact scope `localHomes nextHomes
          break
        catch _ => innerSaved.restore
    if !emittedFormed then
      if let some formedBefore ← findWellFormedAt before then
        let innerSaved ← saveState
        try
          let writeApp := (← inferType writeDecl.toExpr).appFn!.appArg!
          let formed ← mkAppM ``write_preserves_wellFormed
            #[before, after, target, ← argumentAt snapshotReader writeApp 2,
              ← argumentAt snapshotReader writeApp 3, formedBefore, writeDecl.toExpr]
          discard <| assertSnapshotFact scope `localFormed formed
        catch _ => innerSaved.restore
    let writeTerm ← Term.exprToSyntax writeDecl.toExpr
    preserveSnapshotAccess scope writeTerm
    clearSuperseded (← scope.superseded.get)
    return some snapName
  catch _ =>
    saved.restore
    return none

/-- Flatten top-level `And` conjuncts of a proof term `proof : type` into `(proof, type)` pairs. -/
private partial def flattenConjuncts (proof : Expr) : MetaM (Array (Expr × Expr)) := do
  let type ← whnfR (← instantiateMVars (← inferType proof))
  if type.isAppOfArity ``And 2 then
    let left ← flattenConjuncts (← mkAppM ``And.left #[proof])
    let right ← flattenConjuncts (← mkAppM ``And.right #[proof])
    return left ++ right
  return #[(proof, type)]

/-- Checked readback extracted from a callee postcondition for one private local home. -/
private inductive HomeReadback where
  | numeric (readProof storedVal numExpr : Expr)
  | aggregate (readProof widthExpr bytesExpr : Expr)

/-- Extract a numeric/vector `numberBytes` or aggregate exact-bytes readback conjunct for
    `homeRef` at `after`. -/
private def extractReadback? (conjuncts : Array (Expr × Expr))
    (after kindExpr homeRef : Expr) : MetaM (Option HomeReadback) := do
  let kindW ← whnf kindExpr
  for (rawProof, rawType) in conjuncts do
    let some (_, lhs, _) := rawType.consumeMData.eq? | continue
    let some #[rMem, rRef, rWidth, _] := argumentsOf? lhs ``read 4 | continue
    unless (← exprMemEq rMem after) &&
        (rRef == homeRef || (← withNewMCtxDepth (withReducible (isDefEq rRef homeRef))) ||
          (← withNewMCtxDepth (isDefEq rRef homeRef))) do
      continue
    let (cType, cProof) ← match ← transportAllInputsFact rawProof rawType with
      | some pair => pure pair
      | none => pure (rawType, rawProof)
    let some (_, _, rhs) := cType.consumeMData.eq? | continue
    let some #[_, _, bytesVal] := argumentsOf? (← whnfR rhs) ``Except.ok 3 | continue
    if let (``CIL.LocalKind.aggregate, #[widthExpr]) := kindW.getAppFnArgs then
      let widthVal := mkProj ``Fin 0 (← whnf widthExpr)
      if rWidth == widthVal || (← withNewMCtxDepth (isDefEq rWidth widthVal)) then
        return some (.aggregate cProof widthExpr bytesVal)
    let some #[numExpr, encodedWidth] := argumentsOf? (← whnfR bytesVal) ``numberBytes 2
      | continue
    let word? : Option (Nat × Name) := match kindW.getAppFnArgs with
      | (``CIL.LocalKind.word64, #[]) => some (64, ``CIL.Value.i64)
      | (``CIL.LocalKind.word32, #[]) => some (32, ``CIL.Value.i32)
      | (``CIL.LocalKind.vector128, #[]) => some (128, ``CIL.Value.v128)
      | (``CIL.LocalKind.vector256, #[]) => some (256, ``CIL.Value.v256)
      | (``CIL.LocalKind.vector512, #[]) => some (512, ``CIL.Value.v512)
      | _ => none
    let some (bits, constructor) := word? | continue
    if let (``BitVec.toNat, #[_, word]) := (← whnfR numExpr).getAppFnArgs then
      return some (.numeric cProof (mkApp (mkConst constructor) word) numExpr)
    -- A readback over any other number is restated over its word, which the home stores.
    let bitsExpr := mkNatLit bits
    let sizedType ← mkEq bitsExpr (mkNatMul (mkNatLit 8) encodedWidth)
    unless ← withNewMCtxDepth (isDefEq bitsExpr (sizedType.getArg! 2)) do continue
    let sized ← mkExpectedTypeHint (← mkEqRefl bitsExpr) sizedType
    let word := mkApp2 (mkConst ``BitVec.ofNat) bitsExpr numExpr
    let readProof ← mkAppM ``read_numberBytes_bitVec_ofNat #[sized, cProof]
    return some (.numeric readProof (mkApp (mkConst constructor) word)
      (mkApp2 (mkConst ``BitVec.toNat) bitsExpr word))
  return none

/-- Reduce `localResult` inside the newest `rememberLocal` updates of a snapshot chain. -/
private partial def reduceSnapshotChain (chain : Expr) (depth : Nat := 8) : MetaM Expr := do
  if depth == 0 then return chain
  if let some #[rest, slot, remembered] := argumentsOf? chain ``rememberLocal 3 then
    let remembered' ← reduceLocalResults remembered
    let rest' ← reduceSnapshotChain rest (depth - 1)
    return mkApp3 chain.getAppFn rest' slot remembered'
  return chain

/-- The caller's allocation bound at a call with a byte home in the current memory.
    A slot list without a visible byte home still needs the memory growth evidence. -/
private def snapshotHomeBound? (homes formed before : Expr) : MetaM (Option Expr) := do
  let type ← instantiateMVars (← inferType homes)
  let some #[memory, _, _, slots] := argumentsOf? type ``WritableHomes 4 | return none
  unless ← exprMemEq memory before do return none
  let mut remaining := slots
  let mut index := 0
  repeat
    let some #[_, slot, tail] := argumentsOf? (← whnf remaining) ``List.cons 3 | return none
    if let some #[kind, home] := argumentsOf? (← whnf slot) ``LocalSlot.bytes 2 then
      let value := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``LocalSlot)
        (mkApp2 (mkConst ``LocalSlot.bytes) kind home)
      let lookup ← mkAppM ``GetElem?.getElem? #[slots, mkNatLit index]
      let slotEq := mkApp2 (mkConst ``id [Level.zero]) (← mkEq lookup value) (← mkEqRefl value)
      return some (← mkAppM ``snapshot_home_bound
        #[homes, formed, mkNatLit index, kind, home, slotEq])
    remaining := tail
    index := index + 1

/-- Carry `WellFormed`, `StaticWorldValid`, `CompleteWritableHomes`, `WritableHomes`, and (when
    the call's footprint consists solely of private local homes above `boundary`, or is empty)
    `MemoryBelow`, `ValidCall`, `AccessBelow`, caller reads, and caller buffers across a composed
    `CallResult`. -/
private def carryFactsAcrossCall (scope : SnapshotScope) (callDecl : LocalDecl)
    (before after : Expr)
    (privateFootprint? : Option (Expr × Expr × Expr × Array (Nat × Expr × Expr)) := none)
    (emptyConfined? : Option Expr := none)
    (postConjuncts? : Option (Array (Expr × Expr)) := none)
    (privateHomeRefs : Array Expr := #[]) :
    TacticM (Option Ident) := withMainContext do
  let env ← getEnv
  let framed ← mkAppM ``CallResult.framed #[callDecl.toExpr]
  let some formedBefore ← findWellFormedAt before | return none
  let formedAfter : Option Expr ←
    try
      pure (some (← mkAppM ``CallResult.wellFormed #[callDecl.toExpr, formedBefore]))
    catch _ => pure none
  if let some fAfter := formedAfter then
    discard <| assertSnapshotFact scope `localFormed fAfter
  let savedGrown ← saveState
  try
    let grown ← mkAppM ``Confined.grows #[framed]
    discard <| assertSnapshotFact scope `localGrown grown
  catch _ => savedGrown.restore
  -- Unpack `SpanView.validate`, `read`, `form`, and `access` facts stated at `after` inside
  -- `call.post`, skipping local-home reads already recorded in `LocalSnapshots`.
  let savedPost ← saveState
  try
    let postConjuncts ← match postConjuncts? with
      | some cs => pure cs
      | none =>
        let rawPost ← mkAppM ``CallResult.post #[callDecl.toExpr]
        let unfoldedPostTy ← reduceContractPostType (← instantiateMVars (← inferType rawPost))
        let typedPost := mkApp2 (mkConst ``id [Level.zero]) unfoldedPostTy rawPost
        flattenConjuncts typedPost
    for (cProof, cType) in postConjuncts do
      let cType := cType.consumeMData
      let some (_, lhs, rhs) := cType.eq? | continue
      unless (← whnfR rhs).isAppOfArity ``Except.ok 3 do continue
      let lhsC := lhs.consumeMData
      if let some #[_, vMem] := argumentsOf? lhsC `CIL.Safety.SpanView.validate 2 then
        if ← exprMemEq vMem after then
          let (finalTy, finalPrf) ← match ← transportAllInputsFact cProof cType with
            | some pair => pure pair
            | none => pure (cType, cProof)
          let nm ← mkFreshUserName `cilOutputFact
          replaceMainGoal [(← addFact (← getMainGoal) nm finalTy finalPrf).2]
      else if let some #[rMem, rRef, _, _] := argumentsOf? lhsC ``read 4 then
        if ← exprMemEq rMem after then
          let isPrivateHome ← privateHomeRefs.anyM fun hr =>
            withNewMCtxDepth (isDefEq hr rRef)
          unless isPrivateHome do
            let (finalTy, finalPrf) ← match ← transportAllInputsFact cProof cType with
              | some pair => pure pair
              | none => pure (cType, cProof)
            let nm ← mkFreshUserName `cilOutputFact
            replaceMainGoal [(← addFact (← getMainGoal) nm finalTy finalPrf).2]
      else if let some #[fMem, _] := argumentsOf? lhsC ``form 2 then
        if ← exprMemEq fMem after then
          let (finalTy, finalPrf) ← match ← transportAllInputsFact cProof cType with
            | some pair => pure pair
            | none => pure (cType, cProof)
          let nm ← mkFreshUserName `cilOutputFact
          replaceMainGoal [(← addFact (← getMainGoal) nm finalTy finalPrf).2]
      else if let some #[aMem, _, _, _, _] := argumentsOf? lhsC ``access 5 then
        if ← exprMemEq aMem after then
          let (_, finalPrf) ← match ← transportAllInputsFact cProof cType with
            | some pair => pure pair
            | none => pure (cType, cProof)
          discard <| assertSnapshotFact scope `callAccess finalPrf
  catch _ => savedPost.restore
  let producedMemory ← producedByWalk before
  -- External/caller-output calls do not carry `MemoryBelow` or `ValidCall` across
  -- `before -> after`, so post-walk proofs still read `before`'s homes, world, access, and form.
  let canSupersedeBefore := privateFootprint?.isSome || emptyConfined?.isSome
  let mut carriedDirectHomes := false
  let mut loopFrameAtBefore : Array Expr := #[]
  let mut checkedCompleteAtBefore : Array Expr := #[]
  let mut checkedHomesAtBefore : Array Expr := #[]
  let mut carriedValidDirect : Array (Expr × Expr) := #[]
  let emptyFramed? : Option Expr := match emptyConfined?, privateFootprint? with
    | some fc, _ => some fc
    | none, some (fc, _, _, homeTargets) => if homeTargets.isEmpty then some fc else none
    | none, none => none
  let entryTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
    (mkConst ``Reference) (mkConst ``Nat)
  let viewTy := mkConst ``ArgumentView
  let mkValidAfterNil (vExpr vIn fc fAfter : Expr) : MetaM Expr := do
    let innerPred := Expr.lam `entry entryTy
      (mkApp3 (mkConst ``Apart)
        (mkApp (mkConst ``ArgumentView.reference) (mkBVar 2))
        (mkApp (mkConst ``ArgumentView.width) (mkBVar 2))
        (mkBVar 0)) .default
    let innerNil := mkApp2 (mkConst ``forall_mem_nil [Level.zero]) entryTy innerPred
    let apartAll := Expr.lam `input viewTy
      (Expr.lam `_ (mkApp5 (mkConst ``Membership.mem [Level.zero, Level.zero])
        viewTy (mkApp (mkConst ``List [Level.zero]) viewTy)
        (mkApp (mkConst ``List.instMembership [Level.zero]) viewTy)
        vIn (mkBVar 0)) innerNil .default) .default
    mkAppM ``ValidCall.after_confined #[vExpr, fc, fAfter, apartAll]
  let callProg? : Option Expr :=
    match argumentsOf? (← instantiateMVars callDecl.type).consumeMData ``CallResult 9 with
    | some args => some args[3]!
    | none => none
  let carryStaticWorld (descriptors wExpr : Expr) (outName : Name) (keepName : Bool) :
      TacticM Bool := do
    let postProof? : Option Expr ← match postConjuncts? with
      | some cs =>
        let mut hit : Option Expr := none
        for (cProof, cType) in cs do
          if let some #[d, a] := argumentsOf? cType.consumeMData ``StaticWorldValid 2 then
            if (← exprMemEq a after) &&
                (d == descriptors || (← withReducible (withNewMCtxDepth (isDefEq d descriptors))))
                then
              hit := some cProof; break
        pure hit
      | none => pure none
    if let some postWorld := postProof? then
      discard <| assertSnapshotFact scope outName postWorld (named := keepName)
      return true
    if let some prog := callProg? then
      let progDescs := mkApp (mkConst ``programStaticDescriptors) prog
      if descriptors == progDescs ||
          (← withReducible (withNewMCtxDepth (isDefEq descriptors progDescs))) then
        let nextW ← mkAppM ``CallResult.staticWorld #[callDecl.toExpr, formedBefore, wExpr]
        discard <| assertSnapshotFact scope outName nextW (named := keepName)
        return true
    return false
  for decl in declarationsFrom (← getLCtx) (← memoryWindowStart before) do
    if isWalkTailAlias decl then continue
    let type := (← instantiateMVars decl.type).consumeMData
    let innerSaved ← saveState
    try
      if let some #[m, _, _, _] := argumentsOf? type ``CompleteWritableHomes 4 then
        if ← exprMemEq m before then
          let next ← mkAppM ``CompleteWritableHomes.after_confined
            #[decl.toExpr, framed, formedBefore]
          discard <| assertSnapshotFact scope decl.userName next
            (named := !isSnapshotStoreName decl.userName)
          if canSupersedeBefore && isSupersededBy producedMemory decl.userName then
            scope.superseded.modify (·.push decl.fvarId)
          carriedDirectHomes := true
      else if let some #[m, _, _, _] := argumentsOf? type ``WritableHomes 4 then
        if ← exprMemEq m before then
          let next ← mkAppM ``WritableHomes.after_confined #[decl.toExpr, framed, formedBefore]
          discard <| assertSnapshotFact scope decl.userName next
            (named := !isSnapshotStoreName decl.userName)
          if canSupersedeBefore && isSupersededBy producedMemory decl.userName then
            scope.superseded.modify (·.push decl.fvarId)
          carriedDirectHomes := true
      else if let some #[_, _, fMem, _, _, _] := argumentsOf? type ``LoopFrame 6 then
        if ← exprMemEq fMem before then
          loopFrameAtBefore := loopFrameAtBefore.push decl.toExpr
      else if let some #[vMem, inputs, outputs] := argumentsOf? type ``ValidCall 3 then
        if ← exprMemEq vMem before then
          if let (some fc, some fAfter) := (emptyFramed?, formedAfter) then
            let nextV ← mkValidAfterNil decl.toExpr inputs fc fAfter
            discard <| assertSnapshotFact scope `localValid nextV
            if canSupersedeBefore && isSupersededBy producedMemory decl.userName then
              scope.superseded.modify (·.push decl.fvarId)
            carriedValidDirect := carriedValidDirect.push (inputs, outputs)
      else if let some #[descriptors, m] := argumentsOf? type ``StaticWorldValid 2 then
        if ← exprMemEq m before then
          if ← carryStaticWorld descriptors decl.toExpr decl.userName
              (!isSnapshotStoreName decl.userName) then
            if canSupersedeBefore && isSupersededBy producedMemory decl.userName then
              scope.superseded.modify (·.push decl.fvarId)
      else
        if isSnapshotOwnName decl.userName || !decl.userName.hasMacroScopes then
          if let some (_, accessTerm, _) := type.eq? then
            if let some #[m, ref, width, align, writing] := argumentsOf? accessTerm ``access 5 then
              if (← exprMemEq m before) && (← whnf writing).isConstOf ``Bool.true then
                let old ← mkAppM ``Memory.WellFormed.access_bound #[formedBefore, decl.toExpr]
                let eqAcc ← mkAppM ``Confined.access_write #[framed, ref, old, width, align]
                let nextAcc ← mkEqTrans eqAcc decl.toExpr
                let isOwn := isSnapshotOwnName decl.userName || decl.userName.hasMacroScopes
                let base := if isOwn then `snapshotAccess else decl.userName
                discard <| assertSnapshotFact scope base nextAcc (named := !isOwn)
                if isOwn then
                  let nextForm ← mkAppOptM ``access_reference_valid
                    #[none, none, none, none, none, some nextAcc]
                  discard <| assertSnapshotFact scope `homeFormed nextForm
                if canSupersedeBefore && isSupersededBy producedMemory decl.userName then
                  scope.superseded.modify (·.push decl.fvarId)
            else if let some #[m, _] := argumentsOf? accessTerm ``form 2 then
              if ← exprMemEq m before then
                let erased := decl.userName.eraseMacroScopes
                if erased == `rootFormed || erased == `homeFormed ||
                    !decl.userName.hasMacroScopes then
                  let nextForm ← mkAppM ``Confined.form #[framed, formedBefore, decl.toExpr]
                  let isOwn := erased == `rootFormed || erased == `homeFormed ||
                    decl.userName.hasMacroScopes
                  let base := if isOwn then erased else decl.userName
                  discard <| assertSnapshotFact scope base nextForm (named := !isOwn)
                  if canSupersedeBefore && isSupersededBy producedMemory decl.userName then
                    scope.superseded.modify (·.push decl.fvarId)
            else if let some #[m, rRef, rWidth, _] := argumentsOf? accessTerm ``read 4 then
              if (← exprMemEq m before) && !decl.userName.hasMacroScopes then
                if let some fc := emptyFramed? then
                  let pred := Expr.lam `entry entryTy
                    (mkApp3 (mkConst ``Apart) rRef rWidth (mkBVar 0)) .default
                  let apartNil := mkApp2 (mkConst ``forall_mem_nil [Level.zero]) entryTy pred
                  let carriedRead ← mkAppM ``Confined.read_apart
                    #[fc, formedBefore, decl.toExpr, apartNil]
                  discard <| assertSnapshotFact scope decl.userName carriedRead (named := true)
        if !carriedDirectHomes then
          if let some (chExpr, hMem, _, _) ← completeWritableHomesFromDecl? decl then
            if ← exprMemEq hMem before then
              checkedCompleteAtBefore := checkedCompleteAtBefore.push chExpr
          else if let some (homesExpr, hMem, _, _) ← writableHomesFromDecl? decl then
            if ← exprMemEq hMem before then
              checkedHomesAtBefore := checkedHomesAtBefore.push homesExpr
        for (head, subP, subT) in ← extractByHeadFromProof decl.toExpr type
            #[``ValidCall, ``StaticWorldValid] do
          if head == ``ValidCall then
            if let (some fc, some fAfter) := (emptyFramed?, formedAfter) then
              if let some #[vMem, inputs, outputs] := argumentsOf? subT ``ValidCall 3 then
                if ← exprMemEq vMem before then
                  let nextV ← mkValidAfterNil subP inputs fc fAfter
                  discard <| assertSnapshotFact scope `localValid nextV
                  carriedValidDirect := carriedValidDirect.push (inputs, outputs)
          else if head == ``StaticWorldValid then
            if let some #[descriptors, wMem] := argumentsOf? subT ``StaticWorldValid 2 then
              if ← exprMemEq wMem before then
                discard <| carryStaticWorld descriptors subP `localWorld false
    catch _ => innerSaved.restore
  if !carriedDirectHomes then
    for ch in checkedCompleteAtBefore do
      let innerSaved ← saveState
      try
        let next ← mkAppM ``CompleteWritableHomes.after_confined #[ch, framed, formedBefore]
        discard <| assertSnapshotFact scope `localHomes next
        carriedDirectHomes := true
        break
      catch _ => innerSaved.restore
  if !carriedDirectHomes then
    for lf in loopFrameAtBefore do
      let innerSaved ← saveState
      try
        let homes ← mkAppM ``LoopFrame.homes #[lf]
        let next ← mkAppM ``WritableHomes.after_confined #[homes, framed, formedBefore]
        discard <| assertSnapshotFact scope `localHomes next
        carriedDirectHomes := true
        break
      catch _ => innerSaved.restore
  if !carriedDirectHomes then
    for ch in checkedHomesAtBefore do
      let innerSaved ← saveState
      try
        let next ← mkAppM ``WritableHomes.after_confined #[ch, framed, formedBefore]
        discard <| assertSnapshotFact scope `localHomes next
        break
      catch _ => innerSaved.restore
  -- When every footprint entry is a private home above `boundary` (including an empty footprint),
  -- derive `MemoryBelow` directly as a kernel term (immune to `homes`/`valid` shadowing) and
  -- carry caller `MemoryBelow`, `ValidCall`, `AccessBelow`, reads, and buffer facts to `after`.
  let some (framedClean, homesExpr, boundary, homeTargets) := privateFootprint? | return none
  let some fAfter := formedAfter | return none
  let savedBelow ← saveState
  try
    let within? : Option Expr ← do
      let bNext := mkApp (mkConst ``Memory.nextIdentity) before
      if ← withNewMCtxDepth (isDefEq boundary bNext) then
        pure (some (← mkAppM ``Nat.le_refl #[boundary]))
      else
        -- The first byte home bounds the watermark without replaying all previous writes.
        let mut found ← try snapshotHomeBound? homesExpr formedBefore before catch _ => pure none
        if found.isNone then
          if let some #[source] := argumentsOf? boundary.consumeMData ``Memory.nextIdentity 1 then
            found ← proveNextIdentityLe source before
        if found.isNone then
          for d in ← getLCtx do
            if d.isImplementationDetail then continue
            let dt := (← instantiateMVars d.type).consumeMData
            if let some #[_, _, lhs, rhs] := argumentsOf? dt ``LE.le 4 then
              if (← withNewMCtxDepth (isDefEq lhs boundary)) &&
                  (← withNewMCtxDepth (isDefEq rhs bNext)) then
                found := some d.toExpr; break
        pure found
    let some withinExpr := within? | savedBelow.restore; return none
    let abovePred := Expr.lam `entry entryTy
      (mkApp4 (mkConst ``LE.le [Level.zero]) (mkConst ``Nat) (mkConst ``instLENat) boundary
        (mkApp (mkConst ``Reference.allocation)
          (mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero])
            (mkConst ``Reference) (mkConst ``Nat) (mkBVar 0)))) .default
    let aboveProof : Expr ← if homeTargets.isEmpty then
        pure (mkApp2 (mkConst ``forall_mem_nil [Level.zero]) entryTy abovePred)
      else do
        let homesType ← instantiateMVars (← inferType homesExpr)
        let (whExpr, hSlots) ←
          if let some #[_, _, _, hSlots] := argumentsOf? homesType ``WritableHomes 4 then
            pure (homesExpr, hSlots)
          else if let some #[_, _, _, hSlots] :=
              argumentsOf? homesType ``CompleteWritableHomes 4 then
            pure (← mkAppM ``CompleteWritableHomes.writable #[homesExpr], hSlots)
          else if let some #[_, _, _, hSlots] := argumentsOf? homesType ``NumericHomes 4 then
            pure (← mkAppM ``NumericHomes.writable #[homesExpr], hSlots)
          else savedBelow.restore; return none
        let framedCleanTy ← instantiateMVars (← inferType framedClean)
        let some #[fpList, _, _] := argumentsOf? framedCleanTy ``Confined 3
          | savedBelow.restore; return none
        let fpEntries ← listEntries fpList
        unless fpEntries.size == homeTargets.size do savedBelow.restore; return none
        let mut accList := mkApp (mkConst ``List.nil [Level.zero]) entryTy
        let mut accProof := mkApp2 (mkConst ``forall_mem_nil [Level.zero]) entryTy abovePred
        for rev in [:homeTargets.size] do
          let pos := homeTargets.size - 1 - rev
          let (idx, kindExpr, homeRef) := homeTargets[pos]!
          let entryExpr := fpEntries[pos]!.2
          let optSome := mkApp2 (mkConst ``Option.some [Level.zero])
            (mkConst ``LocalSlot) (mkApp2 (mkConst ``LocalSlot.bytes) kindExpr homeRef)
          let getElemApp ← mkAppM ``GetElem?.getElem? #[hSlots, mkNatLit idx]
          let slotEqType ← mkEq getElemApp optSome
          let slotEq := mkApp2 (mkConst ``id [Level.zero]) slotEqType (← mkEqRefl optSome)
          let hb ← mkAppM ``WritableHomes.home_bound
            #[whExpr, mkNatLit idx, kindExpr, homeRef, slotEq]
          accProof := mkApp6 (mkConst ``forall_mem_cons [Level.zero])
            entryTy abovePred entryExpr accList hb accProof
          accList := mkApp3 (mkConst ``List.cons [Level.zero]) entryTy entryExpr accList
        pure accProof
    let callBelowProof ← mkAppM ``Confined.memoryBelow_of_above
      #[framedClean, withinExpr, aboveProof]
    let belowTerm ← assertSnapshotFact scope `localBelow callBelowProof
    let belowIdent : Ident := ⟨belowTerm.raw⟩
    withMainContext do
      let callBelowExpr :=
        match (← getLCtx).findFromUserName? belowIdent.getId with
        | some decl => decl.toExpr
        | none => callBelowProof
      let mut belowChains : Array (Expr × Expr) := #[]
      if ← withNewMCtxDepth (isDefEq (mkApp (mkConst ``Memory.nextIdentity) before) boundary) then
        belowChains := belowChains.push (before, callBelowExpr)
      let mut chainedCallers : Array Expr := #[]
      for decl in declarationsFrom (← getLCtx) (← memoryWindowStart before) do
        if isWalkTailAlias decl then continue
        let type := (← instantiateMVars decl.type).consumeMData
        let innerSaved ← saveState
        try
          if let some #[w, src, m] := argumentsOf? type ``MemoryBelow 3 then
            if (← exprMemEq m before) && (← withNewMCtxDepth (isDefEq w boundary)) then
              let isWalkEvidence :=
                isSnapshotStoreName decl.userName || decl.userName.hasMacroScopes
              if isWalkEvidence && (← producedByWalk src) then
                if isSupersededBy producedMemory decl.userName || decl.userName.hasMacroScopes then
                  scope.superseded.modify (·.push decl.fvarId)
                continue
              let nextBelow ← mkAppM ``MemoryBelow.trans #[decl.toExpr, callBelowExpr]
              let keepEarlier := !isSnapshotStoreName decl.userName && !decl.userName.hasMacroScopes
              if keepEarlier then
                let base := decl.userName.toString
                let archiveIdx := firstUnusedSuffix (← getLCtx) #[base]
                let archiveName := suffixedName archiveIdx base
                replaceMainGoal [← (← getMainGoal).rename decl.fvarId archiveName]
              discard <| assertSnapshotFact scope decl.userName nextBelow
                (named := !isSnapshotStoreName decl.userName)
              if !keepEarlier && isSupersededBy producedMemory decl.userName then
                scope.superseded.modify (·.push decl.fvarId)
              belowChains := belowChains.push (src, nextBelow)
              chainedCallers := chainedCallers.push src
          else if let some (entryExpr, src, m) ← entryMemoryFromDecl? decl then
            if (← exprMemEq m before) &&
                (← withNewMCtxDepth
                  (isDefEq (mkApp (mkConst ``Memory.nextIdentity) src) boundary)) then
              let kept ← mkAppM ``EntryMemory.kept #[entryExpr]
              let nextBelow ← mkAppM ``MemoryBelow.trans #[kept, callBelowExpr]
              unless ← chainedCallers.anyM (fun m => exprMemEq src m) do
                discard <| assertSnapshotFact scope `localBelow nextBelow
                chainedCallers := chainedCallers.push src
              belowChains := belowChains.push (src, nextBelow)
          else if let some #[w, src, m] := argumentsOf? type ``AccessBelow 3 then
            if (← exprMemEq m before) && (← withNewMCtxDepth (isDefEq w boundary)) then
              let isWalkEvidence :=
                isSnapshotStoreName decl.userName || decl.userName.hasMacroScopes
              if isWalkEvidence && (← producedByWalk src) then
                if isSupersededBy producedMemory decl.userName || decl.userName.hasMacroScopes then
                  scope.superseded.modify (·.push decl.fvarId)
                continue
              let callAcc ← mkAppM ``MemoryBelow.accessBelow #[callBelowExpr]
              let nextAcc ← mkAppM ``AccessBelow.trans #[decl.toExpr, callAcc]
              discard <| assertSnapshotFact scope decl.userName nextAcc
                (named := !isSnapshotStoreName decl.userName)
              if isSupersededBy producedMemory decl.userName || decl.userName.hasMacroScopes then
                scope.superseded.modify (·.push decl.fvarId)
          else
            let setupCandidates : Array (Expr × Expr × Expr) ← do
              let extractSetup (setupProof setupType : Expr) :
                  MetaM (Option (Expr × Expr × Expr)) := do
                let some (_, lhs, rhs) := setupType.eq? | return none
                let some #[_, _, src] := argumentsOf? lhs ``enterFrame 3 | return none
                let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 | return none
                let some #[_, _, _, m] := argumentsOf? (← whnfR pair) ``Prod.mk 4 | return none
                return some (setupProof, src, m)
              let mut found : Array (Expr × Expr × Expr) := #[]
              if type.eq?.isSome then
                if let some hit ← extractSetup decl.toExpr type then
                  found := found.push hit
              else if let .const structName _ := type.getAppFn then
                for fieldName in findStructFieldsByEqLhsHead env structName ``enterFrame do
                  try
                    let proj ← mkProjection decl.toExpr fieldName
                    if let some hit ← extractSetup proj
                        (← instantiateMVars (← inferType proj)).consumeMData then
                      found := found.push hit
                  catch _ => pure ()
              pure found
            for (setupProof, src, m) in setupCandidates do
              if (← exprMemEq m before) &&
                  (← withNewMCtxDepth
                    (isDefEq (mkApp (mkConst ``Memory.nextIdentity) src) boundary)) then
                unless ← chainedCallers.anyM (fun cm => exprMemEq src cm) do
                  let kept ← mkAppOptM ``enterFrame_preserves_caller_memory
                    #[none, none, none, none, none, some setupProof]
                  let nextBelow ← mkAppM ``MemoryBelow.trans #[kept, callBelowExpr]
                  discard <| assertSnapshotFact scope `localBelow nextBelow
                  chainedCallers := chainedCallers.push src
                  belowChains := belowChains.push (src, nextBelow)
        catch _ => innerSaved.restore
      -- Carry caller `ValidCall` facts (including fields of consumer `Prop` structures such as
      -- `CallingConditions`) whose source memory has a `MemoryBelow` chain to `after`, always
      -- under a fresh non-shadowing `localValid` name and deduplicated by `(inputs, outputs)`.
      withMainContext do
        if belowChains.isEmpty then return
        let mut carriedValid : Array (Expr × Expr) := carriedValidDirect
        let context ← getLCtx
        let mut validCandidates : Array (Expr × Expr × Expr × Expr) := #[]
        for step in [:context.numIndices] do
          let some decl := context.decls[context.numIndices - 1 - step]! | continue
          if decl.isImplementationDetail then continue
          unless decl.type.hasMVar || propTypeMayHaveHead env decl.type #[``ValidCall] do
            continue
          let type := (← instantiateMVars decl.type).consumeMData
          if let some #[vMem, inputs, outputs] := argumentsOf? type ``ValidCall 3 then
            validCandidates := validCandidates.push (decl.toExpr, vMem, inputs, outputs)
          else
            for (_, vp, pTy) in ← extractByHeadFromProof decl.toExpr type #[``ValidCall] do
              if let some #[vMem, inputs, outputs] := argumentsOf? pTy ``ValidCall 3 then
                validCandidates := validCandidates.push (vp, vMem, inputs, outputs)
        for (vExpr, vMem, inputs, outputs) in validCandidates do
          if carriedValid.any (fun (i, o) => i == inputs && o == outputs) then continue
          let mut chain? : Option Expr := none
          for (src, belowAfter) in belowChains do
            if (← exprMemEq vMem src) &&
                (← withNewMCtxDepth
                  (isDefEq (mkApp (mkConst ``Memory.nextIdentity) vMem) boundary)) then
              chain? := some belowAfter
              break
          let some belowAfter := chain? | continue
          let innerSaved ← saveState
          try
            let nextValid ← mkAppM ``ValidCall.after_memoryBelow #[vExpr, belowAfter, fAfter]
            discard <| assertSnapshotFact scope `localValid nextValid
            carriedValid := carriedValid.push (inputs, outputs)
          catch _ => innerSaved.restore
      loopCarryBelow before belowIdent scope.superseded
      carrySnapshotReads scope before belowIdent
      return some belowIdent
  catch _ =>
    savedBelow.restore
    return none

/-- Classification of one footprint entry in a composed call relative to the caller's homes. -/
private inductive FootprintEntryKind where
  | privateHome (index : Nat) (kind : Expr) (home : Expr)
      (readback? : Option HomeReadback)
  | belowBoundary (proof : Expr)

/-- Carry local snapshots and caller state across a composed contract call (`CallResult`) from
    `before` to `after`: substitutes equality postconditions (`after = before`), handles empty
    footprints directly via `LocalSnapshots.after_confined_nil`, updates one or more private local
    homes via `LocalSnapshots.after_helper_write` or `LocalSnapshots.after_confined_except` +
    `LocalSnapshots.remember_at`, or preserves all snapshots via
    `LocalSnapshots.after_confined_below` when the footprint lies below the local home boundary. -/
private def carrySnapshotsAcrossCall (snapshot : Term) (before after : Expr)
    (rewritePurePost : Bool := true) :
    TacticM (Option (Term × Bool × Option Ident)) := withMainContext do
  let saved ← saveState
  try
    if let .fvar fid := after.consumeMData then
      recordWalkVariable fid
    let context ← getLCtx
    let mut callDecl? : Option LocalDecl := none
    for step in [:context.numIndices] do
      let some decl := context.decls[context.numIndices - 1 - step]! | continue
      if decl.isImplementationDetail || isWalkTailAlias decl then continue
      let type := (← instantiateMVars decl.type).consumeMData
      unless type.isAppOf ``CallResult do continue
      let args := type.getAppArgs
      if args.size < 3 then continue
      let callBefore := args[args.size - 3]!
      let callAfter := args[args.size - 2]!
      if (← exprMemEq callBefore before) && (← exprMemEq callAfter after) then
        callDecl? := some decl
        break
    let some callDecl := callDecl? | return none
    let postProof ← mkAppM ``CallResult.post #[callDecl.toExpr]
    let postType ← reduceContractPostType (← instantiateMVars (← inferType postProof))
    let postProof := mkApp2 (mkConst ``id [Level.zero]) postType postProof
    let conjuncts ← flattenConjuncts postProof
    -- Case 0: equality postcondition (`after = before` or `before = after`) keeps `before`.
    if rewritePurePost && after.isFVar then
      for (cProof, cType) in conjuncts do
        if let some (_, lhs, rhs) := cType.consumeMData.eq? then
          let eqProof? : Option Expr ←
            if (← exprMemEq lhs after) && (← exprMemEq rhs before) then pure (some cProof)
            else if (← exprMemEq lhs before) && (← exprMemEq rhs after) then
              pure (some (← mkEqSymm cProof))
            else pure none
          if let some eqProof := eqProof? then
            let eqName ← mkFreshUserName `callMemEq
            replaceMainGoal [(← addFact (← getMainGoal) eqName
              (← instantiateMVars (← inferType eqProof)) eqProof).2]
            evalTactic (← `(tactic| subst $(mkIdent eqName)))
            return some (snapshot, false, none)
    let snapProof ← Term.elabTerm snapshot none
    let snapType ← instantiateMVars (← inferType snapProof)
    let some #[_, slots, _] := argumentsOf? snapType ``LocalSnapshots 3 | return none
    -- Prefer a `WritableHomes` stated directly at `before`, falling back to any matching `slots`.
    let mut homesInfo? : Option (Expr × Expr) := none
    let mut fallbackHomesInfo? : Option (Expr × Expr) := none
    for step in [:context.numIndices] do
      let some decl := context.decls[context.numIndices - 1 - step]! | continue
      if decl.isImplementationDetail || isWalkTailAlias decl then continue
      let some (homesExpr, hMem, boundary, hSlots) ← writableHomesFromDecl? decl | continue
      if ← withNewMCtxDepth (isDefEq hSlots slots) then
        if ← exprMemEq hMem before then
          homesInfo? := some (homesExpr, boundary)
          break
        if fallbackHomesInfo?.isNone then
          fallbackHomesInfo? := some (homesExpr, boundary)
    homesInfo? := homesInfo? <|> fallbackHomesInfo?
    let some formedBefore ← findWellFormedAt before | return none
    let framed ← mkAppM ``CallResult.framed #[callDecl.toExpr]
    let framedType ← unfoldContractProjections (← instantiateMVars (← inferType framed))
    let some #[footprintExpr, _, _] := argumentsOf? framedType ``Confined 3 | return none
    let fpEntries ← listEntries footprintExpr
    let entryType ← mkAppM ``Prod #[mkConst ``Reference, mkConst ``Nat]
    let footprintList ← fpEntries.foldrM (init := mkApp (mkConst ``List.nil [Level.zero]) entryType)
      fun (_, entry) tail =>
        return mkApp3 (mkConst ``List.cons [Level.zero]) entryType entry tail
    let framedClean ← mkExpectedTypeHint framed
      (mkApp3 (mkConst ``Confined) footprintList before after)
    let scope ← SnapshotScope.start
    scope.replaceCarried snapshot
    -- Fast path for empty-footprint calls (`Confined []`): apply `after_confined_nil` directly
    -- without tactic elaboration, whether or not local byte homes are present.
    if fpEntries.isEmpty then
      let carriedSnap ← mkAppM ``LocalSnapshots.after_confined_nil
        #[snapProof, formedBefore, framedClean]
      let snapName ← assertSnapshotFact scope `localSnapshots carriedSnap
      let privArg := homesInfo?.map fun (homesExpr, boundary) =>
        (framedClean, homesExpr, boundary, #[])
      let emptyArg := if homesInfo?.isNone then some framedClean else none
      let callBelow? ← carryFactsAcrossCall scope callDecl before after privArg emptyArg
        (some conjuncts)
      clearSuperseded (← scope.superseded.get)
      return some (snapName, true, callBelow?)
    let some (homesExpr, boundary) := homesInfo? | return none
    let slotEntries ← listEntries slots
    -- Case 1a: singleton private local home write with readback in postcondition.
    if fpEntries.size == 1 then
      let (_, entry0) := fpEntries[0]!
      if let some #[_, _, targetRef, _] := argumentsOf? (← whnf entry0) ``Prod.mk 4 then
        for (idx, slotExpr) in slotEntries do
          let some #[kindExpr, homeRef] := argumentsOf? (← whnf slotExpr) ``LocalSlot.bytes 2
            | continue
          unless ← withNewMCtxDepth (isDefEq homeRef targetRef) do continue
          if let some rb ← extractReadback? conjuncts after kindExpr homeRef then
            let innerSaved ← saveState
            try
              let kindW ← whnf kindExpr
              let idxExpr := mkNatLit idx
              let slotTy := mkConst ``LocalSlot
              let optSlotTy := mkApp (mkConst ``Option [Level.zero]) slotTy
              let rhsSlot := mkApp2 (mkConst ``Option.some [Level.zero]) slotTy
                (mkApp2 (mkConst ``LocalSlot.bytes) kindW homeRef)
              let slotEqTy := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) optSlotTy
                (← mkAppM ``GetElem?.getElem? #[slots, idxExpr]) rhsSlot
              let slotEq := mkApp2 (mkConst ``id [Level.zero]) slotEqTy (← mkEqRefl rhsSlot)
              let carriedSnap ← match rb with
                | .numeric readProof storedVal numExpr =>
                  let okNum := mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
                    (mkConst ``ExecutionFault) (mkConst ``Nat) numExpr
                  let fitsTy := mkApp3 (mkConst ``Eq [Level.succ Level.zero])
                    (mkApp2 (mkConst ``Except [Level.zero, Level.zero])
                      (mkConst ``ExecutionFault) (mkConst ``Nat))
                    (mkApp2 (mkConst ``localNumber) kindW storedVal) okNum
                  let fitsPrf := mkApp2 (mkConst ``id [Level.zero]) fitsTy (← mkEqRefl okNum)
                  mkAppM ``LocalSnapshots.after_singleton_helper_write
                    #[snapProof, formedBefore, homesExpr, idxExpr, kindW, homeRef, framedClean,
                      storedVal, numExpr, slotEq, fitsPrf, readProof]
                | .aggregate readProof widthExpr bytesExpr =>
                  let widthW ← whnf widthExpr
                  mkAppM ``LocalSnapshots.after_singleton_helper_write_aggregate
                    #[snapProof, formedBefore, homesExpr, idxExpr, widthW, homeRef, framedClean,
                      bytesExpr, slotEq, readProof]
              let snapName ← assertSnapshotFact scope `localSnapshots carriedSnap
              withMainContext do
                if let some declaration := (← getLCtx).findFromUserName? snapName.raw.getId then
                  let stated ← instantiateMVars declaration.type
                  if let some #[produced, sSlots, chain] :=
                      argumentsOf? stated ``LocalSnapshots 3 then
                    if let some #[prevKnown, remSlot, remVal] :=
                        argumentsOf? chain ``rememberLocal 3 then
                      let reduced ← reduceLocalResults remVal
                      unless reduced == remVal do
                        let restated := mkApp3 stated.getAppFn produced sSlots
                          (mkApp3 chain.getAppFn prevKnown remSlot reduced)
                        replaceMainGoal
                          [← (← getMainGoal).replaceLocalDeclDefEq declaration.fvarId restated]
              let callBelow? ← carryFactsAcrossCall scope callDecl before after
                (some (framedClean, homesExpr, boundary, #[(idx, kindExpr, homeRef)]))
                none (some conjuncts) #[homeRef]
              clearSuperseded (← scope.superseded.get)
              return some (snapName, true, callBelow?)
            catch error =>
              innerSaved.restore
              trace[CIL.snapshots] "carrySnapshotsAcrossCall Case 1a failed: {error.toMessageData}"
    -- Classify each footprint entry once as either a private local home or an allocation below
    -- `boundary`, so mixed/multi-home calls (Case 1b) and all-below calls (Case 2) share the
    -- same classification pass without recomputing `proveAllocationBelow`.
    let mut classified : Array FootprintEntryKind := #[]
    let mut privateHomes : Array (Nat × Expr × Expr × Option HomeReadback) := #[]
    let mut belowProofs : Array Expr := #[]
    let mut allPrivate := true
    let mut classifiedOk := true
    for (_, entry) in fpEntries do
      let some #[_, _, targetRef, _] := argumentsOf? (← whnf entry) ``Prod.mk 4
        | classifiedOk := false; break
      let mut matchedHome : Option (Nat × Expr × Expr) := none
      for (idx, slotExpr) in slotEntries do
        let some #[kindExpr, homeRef] := argumentsOf? (← whnf slotExpr) ``LocalSlot.bytes 2
          | continue
        if ← withNewMCtxDepth (isDefEq homeRef targetRef) then
          matchedHome := some (idx, kindExpr, homeRef)
          break
      if let some (idx, kindExpr, homeRef) := matchedHome then
        let rb? ← extractReadback? conjuncts after kindExpr homeRef
        classified := classified.push (.privateHome idx kindExpr homeRef rb?)
        privateHomes := privateHomes.push (idx, kindExpr, homeRef, rb?)
      else
        allPrivate := false
        try
          let bp ← proveAllocationBelow targetRef boundary
          classified := classified.push (.belowBoundary bp)
          belowProofs := belowProofs.push bp
        catch _ =>
          classifiedOk := false
          break
    -- Case 1b: general footprint of one or more private homes (optionally mixed with caller
    -- allocations below `boundary`). Each private home with a readback replaces its snapshot;
    -- untouched homes remain valid by `WritableHomes.distinct` and boundary separation.
    if classifiedOk && !privateHomes.isEmpty then
      let innerSaved ← saveState
      try
        let writtenListExpr ← privateHomes.foldrM
          (init := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat))
          fun (idx, _, _, _) tail =>
            return mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkNatLit idx) tail
        let forgottenKnown := mkApp2 (mkConst ``forgetLocals) writtenListExpr
          snapType.getAppArgs[2]!
        let baseMVar ← mkFreshExprMVar (← mkAppM ``LocalSnapshots #[after, slots, forgottenKnown])
        let snapTerm ← Term.exprToSyntax snapProof
        let homesTerm ← Term.exprToSyntax homesExpr
        let formedTerm ← Term.exprToSyntax formedBefore
        let framedTerm ← Term.exprToSyntax framedClean
        let writtenTerms := privateHomes.map fun (idx, _, _, _) => Syntax.mkNumLit (toString idx)
        let otherId := mkIdent (← mkFreshUserName `other)
        let otherKindId := mkIdent (← mkFreshUserName `otherKind)
        let otherHomeId := mkIdent (← mkFreshUserName `otherHome)
        let notWrittenId := mkIdent (← mkFreshUserName `notWritten)
        let otherSlotId := mkIdent (← mkFreshUserName `otherSlot)
        let entryId := mkIdent (← mkFreshUserName `entry)
        let memberId := mkIdent (← mkFreshUserName `member)
        let eqId := mkIdent (← mkFreshUserName `eqEntry)
        let rem ← Tactic.run baseMVar.mvarId! do
          evalTactic (← `(tactic|
            refine LocalSnapshots.after_confined_except [$[$writtenTerms:term],*]
              $snapTerm $formedTerm $framedTerm
              (fun $otherId:ident _ $otherKindId:ident $otherHomeId:ident
                $notWrittenId:ident _ $otherSlotId:ident $entryId:ident $memberId:ident => ?_)))
          evalTactic (← `(tactic|
            simp only [List.mem_cons, List.not_mem_nil, or_false] at $memberId:ident))
          let mut pos := 0
          for item in classified do
            if (← getGoals).isEmpty then break
            let branchProof ← match item with
              | .privateHome idx kindExpr homeRef _ =>
                let idxTerm := Syntax.mkNumLit (toString idx)
                let kindTerm ← Term.exprToSyntax (← whnf kindExpr)
                let homeTerm ← Term.exprToSyntax homeRef
                `(term| Or.inl (WritableHomes.distinct $homesTerm $otherId:ident $idxTerm
                  $otherKindId:ident $kindTerm $otherHomeId:ident $homeTerm
                  (by intro hEq; subst hEq; exact Bool.noConfusion $notWrittenId:ident)
                  $otherSlotId:ident (Eq.refl _)))
              | .belowBoundary bp =>
                let bpTerm ← Term.exprToSyntax bp
                `(term| Or.inl (Nat.ne_of_gt (Nat.lt_of_lt_of_le $bpTerm
                  (WritableHomes.home_bound $homesTerm $otherId:ident $otherKindId:ident
                    $otherHomeId:ident $otherSlotId:ident))))
            if pos + 1 < classified.size then
              evalTactic (← `(tactic|
                refine Or.elim $memberId:ident
                  (fun $eqId:ident => by subst $eqId:ident; exact $branchProof)
                  (fun $memberId:ident => ?_)))
            else
              evalTactic (← `(tactic| (subst $memberId:ident; exact $branchProof)))
            pos := pos + 1
        if rem.isEmpty then
          let mut curSnap ← instantiateMVars baseMVar
          for (idx, kindExpr, homeRef, rb?) in privateHomes do
            let some rb := rb? | continue
            let curTerm ← Term.exprToSyntax curSnap
            let idxTerm := Syntax.mkNumLit (toString idx)
            let homeTerm ← Term.exprToSyntax homeRef
            let nextTerm ← match rb with
              | .numeric readProof storedVal numExpr =>
                let kindTerm ← Term.exprToSyntax (← whnf kindExpr)
                let storedTerm ← Term.exprToSyntax storedVal
                let numTerm ← Term.exprToSyntax numExpr
                let readTerm ← Term.exprToSyntax readProof
                `(term|
                  LocalSnapshots.remember_at $curTerm $idxTerm $kindTerm $homeTerm $storedTerm
                    $numTerm rfl rfl $readTerm)
              | .aggregate readProof widthExpr bytesExpr =>
                let widthTerm ← Term.exprToSyntax (← whnf widthExpr)
                let bytesTerm ← Term.exprToSyntax bytesExpr
                let readTerm ← Term.exprToSyntax readProof
                `(term|
                  LocalSnapshots.remember_at_aggregate $curTerm $idxTerm $widthTerm $homeTerm
                    $bytesTerm rfl $readTerm)
            curSnap ← instantiateMVars (← Term.withoutErrToSorry <| Term.elabTerm nextTerm none)
          let snapTermOut ← assertSnapshotFact scope `localSnapshots curSnap
          let snapName : Ident := ⟨snapTermOut.raw⟩
          -- Reduce `localResult` on each remembered update so `snapshotLoad` reads values by rfl.
          withMainContext do
            if let some declaration := (← getLCtx).findFromUserName? snapName.getId then
              let stated ← instantiateMVars declaration.type
              if let some #[produced, sSlots, chain] :=
                  argumentsOf? stated ``LocalSnapshots 3 then
                let reduced ← reduceSnapshotChain chain
                unless reduced == chain do
                  let restated := mkApp3 stated.getAppFn produced sSlots reduced
                  replaceMainGoal
                    [← (← getMainGoal).replaceLocalDeclDefEq declaration.fvarId restated]
          let privArg := if allPrivate then
              some (framedClean, homesExpr, boundary,
                privateHomes.map fun (idx, k, h, _) => (idx, k, h))
            else none
          let rememberedRefs := privateHomes.filterMap fun (_, _, h, rb?) =>
            if rb?.isSome then some h else none
          let callBelow? ← carryFactsAcrossCall scope callDecl before after privArg none
            (some conjuncts) rememberedRefs
          clearSuperseded (← scope.superseded.get)
          return some (snapName, true, callBelow?)
      catch error =>
        innerSaved.restore
        trace[CIL.snapshots] "carrySnapshotsAcrossCall Case 1b failed: {error.toMessageData}"
    -- Case 2: every footprint allocation lies below the local homes' boundary.
    if classifiedOk && privateHomes.isEmpty then
      let mvar ← mkFreshExprMVar
        (← mkAppM ``LocalSnapshots #[after, slots, snapType.getAppArgs[2]!])
      let snapTerm ← Term.exprToSyntax snapProof
      let homesTerm ← Term.exprToSyntax homesExpr
      let formedTerm ← Term.exprToSyntax formedBefore
      let framedTerm ← Term.exprToSyntax framedClean
      let entryId := mkIdent (← mkFreshUserName `entry)
      let memberId := mkIdent (← mkFreshUserName `member)
      let eqId := mkIdent (← mkFreshUserName `eqEntry)
      let rem ← Tactic.run mvar.mvarId! do
        evalTactic (← `(tactic|
          refine LocalSnapshots.after_confined_below $snapTerm $homesTerm $formedTerm $framedTerm
            (fun $entryId:ident $memberId:ident => ?_)))
        evalTactic (← `(tactic|
          simp only [List.mem_cons, List.not_mem_nil, or_false] at $memberId:ident))
        for pos in [:belowProofs.size] do
          if (← getGoals).isEmpty then break
          let bpTerm ← Term.exprToSyntax belowProofs[pos]!
          if pos + 1 < belowProofs.size then
            evalTactic (← `(tactic|
              refine Or.elim $memberId:ident
                (fun $eqId:ident => by subst $eqId:ident; exact $bpTerm)
                (fun $memberId:ident => ?_)))
          else
            evalTactic (← `(tactic| (subst $memberId:ident; exact $bpTerm)))
        if !(← getGoals).isEmpty then
          evalTactic (← `(tactic| try cases $memberId:ident))
      if rem.isEmpty then
        let snapName ← assertSnapshotFact scope `localSnapshots (← instantiateMVars mvar)
        let callBelow? ← carryFactsAcrossCall scope callDecl before after none none
          (some conjuncts)
        clearSuperseded (← scope.superseded.get)
        return some (snapName, true, callBelow?)
    return none
  catch error =>
    saved.restore
    trace[CIL.snapshots] "carrySnapshotsAcrossCall failed: {error.toMessageData}"
    return none

/-- Step with explicit numeric snapshots, introducing each store's memory and new snapshots
    under the names `cil_contract_steps (snapshots := ..)` gives them. -/
syntax "cil_checked_steps" "(" &"snapshots" ":=" term ")" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| cil_checked_steps (snapshots := $snapshot) [$facts:term,*]) => focus do
    let preparedInit ← prepareStepFacts facts.getElems
    let initial ← bindInitialSnapshot snapshot
    let progressed ← withNormalRun do
      let mut prepared := preparedInit
      let mut snapshot := initial
      let mut progressed := false
      repeat
        if (← getGoals).isEmpty then break
        let saved ← saveState
        try
          let (updated, extraFact?) ← withNormalNodes prepared <| withMainContext do
            let (methodFound, instructionFound, operation) ←
              cilFetchedOp ``run_next (fun target => target.find? (·.isAppOf ``run)) 3 prepared
            if ← snapshotTracks operation methodFound instructionFound true then
              let stored ← snapshotStore snapshot methodFound instructionFound prepared
              evalTactic (← `(tactic| cil_strict rw
                [run_next $methodFound $instructionFound $(stored.stepped)]))
              pure (stored.snapshots, none)
            else if ← snapshotTracks operation methodFound instructionFound false then
              let (loaded, loadFVar?) ← snapshotLoad snapshot methodFound instructionFound prepared
              evalTactic (← `(tactic| cil_strict rw
                [run_next $methodFound $instructionFound $loaded]))
              if let some fv := loadFVar? then clearSuperseded #[fv]
              pure (snapshot, none)
            else if operation == ``CIL.Instruction.ldloca ||
                operation == ``CIL.Instruction.ldarga then
              let (addr, formed?) ← snapshotAddress methodFound instructionFound prepared
              evalTactic (← `(tactic| cil_strict rw
                [run_next $methodFound $instructionFound $addr]))
              pure (snapshot, formed?)
            else if operation == ``CIL.Instruction.ret then
              evalTactic (← `(tactic| cil_strict
                (rw [run_return $methodFound $instructionFound
                  (by cil_checked_step_normalized [$[$prepared:term],*])
                  (by first | rfl | (simp [$[$prepared:term],*]; rfl))]
                 try exact ⟨_, rfl⟩)))
              pure (snapshot, none)
            else
              evalTactic (← `(tactic| cil_strict rw [run_next $methodFound $instructionFound
                (by cil_checked_step_normalized [$[$prepared:term],*])]))
              pure (snapshot, none)
          snapshot := updated
          if let some extraFact := extraFact? then
            prepared := prepared.push extraFact
          progressed := true
        catch error =>
          saved.restore
          trace[CIL.snapshots] "{error.toMessageData}"
          break
      return progressed
    unless progressed do throwError "Snapshot stepping took no step; justify the local premises"

/-- Restate each supplied read or formed reference of `memory` that its name did not carry,
    such as a projection or an applied lemma, at the memory after `below`, a store that keeps
    `memory` below its watermark. The restated fact replaces the supplied one; a fact whose
    reference is not shown older than the watermark stays as supplied. -/
private def carrySuppliedReads (memory : Expr) (below : Ident) (facts : Array Term) :
    TacticM (Array Term) := do
  let mut carried : Array Term := #[]
  for fact in facts do
    let transport ← withMainContext do
      let saved ← saveState
      try
        let proof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm fact none
        snapshotCarried? memory below fact (← instantiateMVars (← inferType proof))
      catch _ => pure none
      finally saved.restore
    let some transport := transport | carried := carried.push fact; continue
    let name := mkIdent (← mkFreshUserName `snapshotRead)
    let saved ← saveState
    try
      evalTactic (← `(tactic| cil_strict cil_have_by $name:ident := $transport))
      carried := carried.push name
    catch _ =>
      saved.restore
      carried := carried.push fact
  return carried

/-- Whether the context or a supplied fact states caller evidence at `memory`, from which step
    facts are derived: a `ValidCall`, `access`, object evidence, or a supplied hypothesis. -/
private def snapshotEvidenceAt (memory : Expr) (facts : Array Term) : TacticM Bool :=
  withMainContext do
    let mentions (type : Expr) : Bool := (type.find? (· == memory)).isSome
    let env ← getEnv
    let isCallerEvidence (d : LocalDecl) (type : Expr) : Bool :=
      propTypeMayHaveHead env type #[``ValidCall] ||
        (d.userName.eraseMacroScopes != `snapshotAccess &&
          propTypeMayHaveHead env type #[``CIL.Safety.access])
    let context ← getLCtx
    let mut hasBelow := false
    for declaration in declarationsFrom context (← memoryWindowStart memory) do
      let type := (← instantiateMVars declaration.type).consumeMData
      unless mentions type do continue
      if isCallerEvidence declaration type || !(objectEvidenceIn type).isEmpty then return true
      if type.isAppOfArity ``MemoryBelow 3 then hasBelow := true
    for fact in facts do
      unless fact.raw.isIdent do continue
      let some declaration := context.findFromUserName? fact.raw.getId | continue
      if mentions (← instantiateMVars declaration.type) then return true
    return hasBelow && context.any fun d =>
      !d.isImplementationDetail && isCallerEvidence d d.type

/-- For each private local home whose address is currently on the evaluation stack and whose
    snapshot remembers a concrete value, materialize `read memory home <width> 1 = .ok ...` so a
    callee contract precondition (including ghost inputs read from a `ref` local) can match it. -/
private def materializeCallSnapshotReads (snapshot : Term) (memory : Expr) :
    TacticM (Array Term) := withMainContext do
  let some runTerm := (← instantiateMVars (← getMainTarget)).find? (·.isAppOfArity ``run 8)
    | return #[]
  let stack := runTerm.getAppArgs[6]!
  if (stack.find? (·.isConstOf ``ManagedReference.address)).isNone then return #[]
  let saved ← saveState
  try
    let snapProof ← Term.withoutErrToSorry <| Term.elabTerm snapshot none
    let snapType ← instantiateMVars (← inferType snapProof)
    let some #[snapMem, slots, known] := argumentsOf? snapType ``LocalSnapshots 3 | return #[]
    unless ← exprMemEq snapMem memory do return #[]
    let slotEntries ← listEntries slots
    let stackEntries ← listEntries stack
    let mut stackRefs : Array Expr := #[]
    for (_, item) in stackEntries do
      let itemW ← whnf item
      let some addr :=
        (argumentsOf? itemW ``Value.reference 1).bind (·[0]?) <|>
        (argumentsOf? itemW ``Value.readOnlyReference 1).bind (·[0]?) | continue
      let some #[ref] := argumentsOf? (← whnf addr) ``ManagedReference.address 1 | continue
      stackRefs := stackRefs.push ref
    if stackRefs.isEmpty then return #[]
    let mut added : Array Term := #[]
    let mut seenIndices : Array Nat := #[]
    for ref in stackRefs do
      for (idx, slotExpr) in slotEntries do
        if seenIndices.contains idx then continue
        let some #[kindExpr, homeRef] := argumentsOf? (← whnf slotExpr) ``LocalSlot.bytes 2
          | continue
        unless ← withNewMCtxDepth (isDefEq homeRef ref) do continue
        let some valExpr ← rememberedAt? known idx | continue
        let kindW ← whnf kindExpr
        let valW ← whnf valExpr
        -- Aggregate home readback via `LocalSnapshots.read_aggregate` (exact bytes).
        if let (``CIL.LocalKind.aggregate, #[widthExpr]) := kindW.getAppFnArgs then
          if let (``CIL.Value.aggregate, #[bytesExpr]) := valW.getAppFnArgs then
            seenIndices := seenIndices.push idx
            let idxTerm := Syntax.mkNumLit (toString idx)
            let widthW ← whnf widthExpr
            let widthTerm ← Term.exprToSyntax widthW
            let widthVal ← whnf (mkProj ``Fin 0 widthW)
            let widthValTerm : Term ← match widthVal.rawNatLit? with
              | some n => pure (Syntax.mkNumLit (toString n))
              | none => Term.exprToSyntax widthVal
            let homeTerm ← Term.exprToSyntax homeRef
            let bytesTerm ← Term.exprToSyntax bytesExpr
            let memTerm ← Term.exprToSyntax memory
            let innerSaved ← saveState
            try
              let readName := mkIdent (← mkFreshUserName `homeRead)
              let expectedType ← Term.elabType (← `(
                CIL.Safety.read $memTerm $homeTerm $widthValTerm 1 = Except.ok $bytesTerm))
              let proof ← Term.withoutErrToSorry <| Term.withSynthesize <|
                Term.elabTermEnsuringType (← `(
                  LocalSnapshots.read_aggregate $snapshot $idxTerm $widthTerm $homeTerm $bytesTerm
                    rfl rfl)) (some expectedType)
              let proof ← instantiateMVars proof
              if proof.hasMVar then innerSaved.restore
              else
                replaceMainGoal [(← addFact (← getMainGoal) readName.getId expectedType proof).2]
                added := added.push readName
            catch _ => innerSaved.restore
            continue
        let numAndWidth? : Option (Expr × Nat) ← match kindW.getAppFnArgs, valW.getAppFnArgs with
          | (``CIL.LocalKind.word64, #[]), (``CIL.Value.i64, #[w]) =>
            pure (some (← mkAppM ``BitVec.toNat #[w], 8))
          | (``CIL.LocalKind.word32, #[]), (``CIL.Value.i32, #[w]) =>
            pure (some (← mkAppM ``BitVec.toNat #[w], 4))
          | (``CIL.LocalKind.vector128, #[]), (``CIL.Value.v128, #[w]) =>
            pure (some (← mkAppM ``BitVec.toNat #[w], 16))
          | (``CIL.LocalKind.vector256, #[]), (``CIL.Value.v256, #[w]) =>
            pure (some (← mkAppM ``BitVec.toNat #[w], 32))
          | (``CIL.LocalKind.vector512, #[]), (``CIL.Value.v512, #[w]) =>
            pure (some (← mkAppM ``BitVec.toNat #[w], 64))
          | _, _ => pure none
        let some (numExpr, widthNat) := numAndWidth? | continue
        seenIndices := seenIndices.push idx
        let idxTerm := Syntax.mkNumLit (toString idx)
        let kindTerm ← Term.exprToSyntax kindW
        let homeTerm ← Term.exprToSyntax homeRef
        let valTerm ← Term.exprToSyntax valExpr
        let numTerm ← Term.exprToSyntax numExpr
        let memTerm ← Term.exprToSyntax memory
        let widthTerm := Syntax.mkNumLit (toString widthNat)
        let innerSaved ← saveState
        try
          let readName := mkIdent (← mkFreshUserName `homeRead)
          let expectedType ← Term.elabType (← `(
            CIL.Safety.read $memTerm $homeTerm $widthTerm 1 =
              Except.ok (CIL.Safety.numberBytes $numTerm $widthTerm)))
          let proof ← Term.withoutErrToSorry <| Term.withSynthesize <|
            Term.elabTermEnsuringType (← `(
              LocalSnapshots.read_numeric $snapshot $idxTerm $kindTerm $homeTerm $valTerm $numTerm
                (fun _ h => CIL.LocalKind.noConfusion h) rfl rfl rfl)) (some expectedType)
          let proof ← instantiateMVars proof
          if proof.hasMVar then innerSaved.restore
          else
            replaceMainGoal [(← addFact (← getMainGoal) readName.getId expectedType proof).2]
            added := added.push readName
        catch _ => innerSaved.restore
    return added
  catch _ =>
    saved.restore
    return #[]

/-- Collect `homeFormed` facts at `memory` that were carried across a store or call. -/
private def homeFormedFactsAt (memory : Expr) : TacticM (Array Term) := withMainContext do
  let mut found : Array Term := #[]
  for decl in declarationsFrom (← getLCtx) (← memoryWindowStart memory) do
    if decl.userName.eraseMacroScopes != `homeFormed then continue
    let some (_, op, _) := (← instantiateMVars decl.type).consumeMData.eq? | continue
    if op.isAppOf ``form then
      if ← exprMemEq (← argumentAt snapshotReader op 0) memory then
        found := found.push (← Term.exprToSyntax decl.toExpr)
  return found

/-- The frame of the goal's active `run`, when the goal is still stepping one. -/
private def snapshotRunFrame : TacticM (Option Expr) := do
  if (← getGoals).isEmpty then return none
  withMainContext do
    let some runTerm := activeRunTerm? (← instantiateMVars (← getMainTarget)) | return none
    return some runTerm.getAppArgs[5]!

/-- Find or derive `form memory r = .ok r` from `form`, `read`, `access`, `ValidCall`, or
    `EntryMemory` / `enterFrame` / `MemoryBelow` + caller `ValidCall` hypotheses in the local
    context (including 1-level consumer `Prop` structures). -/
private def findReferenceForm (memory r : Expr) : TacticM (Option Expr) := withMainContext do
  let context ← getLCtx
  let env ← getEnv
  let mut belowFromCaller : Array (Expr × Expr) := #[]
  let mut validSources : Array (Expr × Expr × Expr × Expr) := #[]
  for step in [:context.numIndices] do
    let some decl := context.decls[context.numIndices - 1 - step]! | continue
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if let some (_, lhs, rhs) := type.eq? then
      if let some #[m, ref] := argumentsOf? lhs ``form 2 then
        if (← exprMemEq m memory) && (← withNewMCtxDepth (isDefEq ref r)) then
          if let some #[_, _, res] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
            if ← withNewMCtxDepth (isDefEq res r) then return some decl.toExpr
      else if let some #[m, ref, _, _] := argumentsOf? lhs ``read 4 then
        if (← exprMemEq m memory) && (← withNewMCtxDepth (isDefEq ref r)) then
          if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
            try
              return some (← mkAppOptM ``read_reference_valid
                #[none, none, none, none, none, some decl.toExpr])
            catch _ => pure ()
      else if let some #[m, ref, _, _, _] := argumentsOf? lhs ``access 5 then
        if (← exprMemEq m memory) && (← withNewMCtxDepth (isDefEq ref r)) then
          if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
            try
              return some (← mkAppOptM ``access_reference_valid
                #[none, none, none, none, none, some decl.toExpr])
            catch _ => pure ()
      else if let some #[_, _, srcMem] := argumentsOf? lhs ``enterFrame 3 then
        if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
          if let some #[_, _, _, dstMem] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
            if ← exprMemEq dstMem memory then
              try
                let kept ← mkAppOptM ``enterFrame_preserves_caller_memory
                  #[none, none, none, none, none, some decl.toExpr]
                belowFromCaller := belowFromCaller.push (srcMem, kept)
              catch _ => pure ()
    else if let some #[srcMem, entryMem] := argumentsOf? type ``EntryMemory 2 then
      if ← exprMemEq entryMem memory then
        try
          belowFromCaller := belowFromCaller.push
            (srcMem, ← mkAppM ``EntryMemory.kept #[decl.toExpr])
        catch _ => pure ()
    else if let some #[w, srcMem, dstMem] := argumentsOf? type ``MemoryBelow 3 then
      if (← exprMemEq dstMem memory) &&
          (← withNewMCtxDepth (isDefEq w (mkApp (mkConst ``Memory.nextIdentity) srcMem))) then
        belowFromCaller := belowFromCaller.push (srcMem, decl.toExpr)
    else if let some #[vMem, inputs, outputs] := argumentsOf? type ``ValidCall 3 then
      validSources := validSources.push (decl.toExpr, vMem, inputs, outputs)
    else if let .const structName _ := type.getAppFn then
      if let some ef := findStructFieldByHead? env structName ``EntryMemory then
        try
          let ep ← mkProjection decl.toExpr ef
          let et := (← instantiateMVars (← inferType ep)).consumeMData
          if let some #[srcMem, entryMem] := argumentsOf? et ``EntryMemory 2 then
            if ← exprMemEq entryMem memory then
              belowFromCaller := belowFromCaller.push (srcMem, ← mkAppM ``EntryMemory.kept #[ep])
        catch _ => pure ()
      for sf in findStructFieldsByEqLhsHead env structName ``enterFrame do
        try
          let sp ← mkProjection decl.toExpr sf
          let st := (← instantiateMVars (← inferType sp)).consumeMData
          if let some (_, lhs, rhs) := st.eq? then
            if let some #[_, _, srcMem] := argumentsOf? lhs ``enterFrame 3 then
              if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                if let some #[_, _, _, dstMem] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
                  if ← exprMemEq dstMem memory then
                    let kept ← mkAppOptM ``enterFrame_preserves_caller_memory
                      #[none, none, none, none, none, some sp]
                    belowFromCaller := belowFromCaller.push (srcMem, kept)
        catch _ => pure ()
      for (head, subP, subT) in ← extractByHeadFromProof decl.toExpr type
          #[``ValidCall, ``CIL.Safety.form, ``CIL.Safety.read, ``CIL.Safety.access] do
        if head == ``ValidCall then
          if let some #[vMem, inputs, outputs] := argumentsOf? subT ``ValidCall 3 then
            validSources := validSources.push (subP, vMem, inputs, outputs)
        else if let some (_, lhs, rhs) := subT.eq? then
          if head == ``CIL.Safety.form then
            if let some #[m, ref] := argumentsOf? lhs ``form 2 then
              if (← exprMemEq m memory) && (← withNewMCtxDepth (isDefEq ref r)) then
                if let some #[_, _, res] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                  if ← withNewMCtxDepth (isDefEq res r) then return some subP
          else if head == ``CIL.Safety.read then
            if let some #[m, ref, _, _] := argumentsOf? lhs ``read 4 then
              if (← exprMemEq m memory) && (← withNewMCtxDepth (isDefEq ref r)) then
                if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
                  try
                    return some (← mkAppOptM ``read_reference_valid
                      #[none, none, none, none, none, some subP])
                  catch _ => pure ()
          else if head == ``CIL.Safety.access then
            if let some #[m, ref, _, _, _] := argumentsOf? lhs ``access 5 then
              if (← exprMemEq m memory) && (← withNewMCtxDepth (isDefEq ref r)) then
                if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
                  try
                    return some (← mkAppOptM ``access_reference_valid
                      #[none, none, none, none, none, some subP])
                  catch _ => pure ()
  -- Check `ValidCall` at `memory` (directly) or at a caller memory with `MemoryBelow` to `memory`.
  for (vProof, vMem, inputs, outputs) in validSources do
    let atCurrent ← exprMemEq vMem memory
    let below? : Option Expr ←
      if atCurrent then pure none
      else do
        let mut hit : Option Expr := none
        for (srcMem, bProof) in belowFromCaller do
          if ← exprMemEq vMem srcMem then hit := some bProof; break
        pure hit
    unless atCurrent || below?.isSome do continue
    let tryViews (views : Expr) (isInput : Bool) : TacticM (Option Expr) := do
      for (pos, view) in ← listEntries views do
        let some (viewW, viewed, _) ← normalizeArgumentView? view | continue
        if ← withNewMCtxDepth (isDefEq viewed r) then
          let some mem ← mkViewMemProof views viewW pos | continue
          let lemmaName := if isInput then ``ValidCall.input_formed_after_below
            else ``ValidCall.output_formed_after_below
          let belowProof ← match below? with
            | some bp => pure bp
            | none =>
              mkAppM ``MemoryBelow.refl #[mkApp (mkConst ``Memory.nextIdentity) vMem, vMem]
          let rawProof ← mkAppM lemmaName #[vProof, belowProof, viewW, mem]
          let cleanTy ← mkEq (mkApp2 (mkConst ``form) memory r)
            (mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
              (mkConst ``Fault) (mkConst ``Reference) r)
          if ← withNewMCtxDepth (isDefEq (← inferType rawProof) cleanTy) then
            return some (mkApp2 (mkConst ``id [Level.zero]) cleanTy rawProof)
          return some rawProof
      return none
    if let some hit ← tryViews inputs true then return some hit
    if let some hit ← tryViews outputs false then return some hit
  return none

/-- Carry `LocalSnapshots`, writable homes, `ValidCall`, and caller reads across an allocation-only
    step (such as `ldsflda` opening `staticReference`) that established
    `MemoryBelow before.nextIdentity before after`. -/
private def carrySnapshotsAcrossMemoryBelow (snapshot : Term) (before after : Expr) :
    TacticM (Option (Term × Ident)) := withMainContext do
  let beforeNext := mkApp (mkConst ``Memory.nextIdentity) before
  let mut belowDecl? : Option LocalDecl := none
  let mut formedAfter? : Option Expr := none
  for decl in ← getLCtx do
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if belowDecl?.isNone then
      if let some #[w, src, dst] := argumentsOf? type ``MemoryBelow 3 then
        if (← exprMemEq src before) && (← exprMemEq dst after) &&
            (← withNewMCtxDepth (isDefEq w beforeNext)) then
          belowDecl? := some decl
    if formedAfter?.isNone && type.isAppOfArity ``Memory.WellFormed 1 then
      if ← exprMemEq type.appArg! after then
        formedAfter? := some decl.toExpr
  let some belowDecl := belowDecl? | return none
  let some formedBefore ← findWellFormedAt before | return none
  let scope ← SnapshotScope.start
  let saved ← saveState
  try
    let snapExpr ← Term.withoutErrToSorry <| Term.elabTerm snapshot none
    let belowExpr := belowDecl.toExpr
    let carriedProof ← mkAppM ``LocalSnapshots.after_below #[snapExpr, belowExpr, formedBefore]
    let carried ← assertSnapshotFact scope `localSnapshots carriedProof
    let mut toCarry : Array (Name × Expr × Bool) := #[]
    let mut carriedDirectHomes := false
    let mut loopFrameAtBefore : Array Expr := #[]
    let mut checkedCompleteAtBefore : Array Expr := #[]
    let mut checkedHomesAtBefore : Array Expr := #[]
    let mut chainedBelows : Array Expr := #[]
    for decl in accessibleDeclarations (← getLCtx) (← memoryWindowStart before) do
      if decl.isImplementationDetail || isWalkTailAlias decl then continue
      let type := (← instantiateMVars decl.type).consumeMData
      if let some #[m, _, _, _] := argumentsOf? type ``CompleteWritableHomes 4 then
        if ← exprMemEq m before then
          let p ← mkAppM ``CompleteWritableHomes.after_below #[decl.toExpr, formedBefore, belowExpr]
          toCarry := toCarry.push (decl.userName, p, true)
          carriedDirectHomes := true
      else if let some #[m, _, _, _] := argumentsOf? type ``WritableHomes 4 then
        if ← exprMemEq m before then
          let p ← mkAppM ``WritableHomes.after_below #[decl.toExpr, formedBefore, belowExpr]
          toCarry := toCarry.push (decl.userName, p, true)
          carriedDirectHomes := true
      else if let some #[_, _, fMem, _, _, _] := argumentsOf? type ``LoopFrame 6 then
        if ← exprMemEq fMem before then
          loopFrameAtBefore := loopFrameAtBefore.push decl.toExpr
      else
        if let some (chExpr, hMem, _, _) ← completeWritableHomesFromDecl? decl then
          if ← exprMemEq hMem before then
            checkedCompleteAtBefore := checkedCompleteAtBefore.push chExpr
        if let some (whExpr, hMem, _, _) ← writableHomesFromDecl? decl then
          if ← exprMemEq hMem before then
            checkedHomesAtBefore := checkedHomesAtBefore.push whExpr
        if let some #[w, src, dst] := argumentsOf? type ``MemoryBelow 3 then
          if (← exprMemEq dst before) && !(← exprMemEq src dst) then
            try
              let leProof? : Option Expr ←
                if ← withNewMCtxDepth (isDefEq w beforeNext) then
                  pure (some (← mkAppM ``Nat.le_refl #[beforeNext]))
                else if let some #[wmMem] := argumentsOf? w.consumeMData ``Memory.nextIdentity 1
                    then
                  proveNextIdentityLe wmMem before
                else pure none
              if let some leProof := leProof? then
                let weakened ← mkAppM ``MemoryBelow.weaken #[belowExpr, leProof]
                let chained ← mkAppM ``MemoryBelow.trans #[decl.toExpr, weakened]
                chainedBelows := chainedBelows.push chained
            catch _ => pure ()
        else if let some (entryExpr, _, eMem) ← entryMemoryFromDecl? decl then
          if ← exprMemEq eMem before then
            try
              let kept ← mkAppM ``EntryMemory.kept #[entryExpr]
              let grown ← mkAppM ``EntryMemory.grown #[entryExpr]
              let chained ← mkAppM ``MemoryBelow.compose #[kept, belowExpr, grown]
              chainedBelows := chainedBelows.push chained
            catch _ => pure ()
        else if let some #[m, _, _] := argumentsOf? type ``ValidCall 3 then
          if ← exprMemEq m before then
            if let some fAfter := formedAfter? then
              let p ← mkAppM ``ValidCall.after_memoryBelow #[decl.toExpr, belowExpr, fAfter]
              toCarry := toCarry.push (`localValid, p, false)
        else
          if let some fAfter := formedAfter? then
            for (_, vp, vt) in ← extractByHeadFromProof decl.toExpr type #[``ValidCall] do
              if let some #[m, _, _] := argumentsOf? vt ``ValidCall 3 then
                if ← exprMemEq m before then
                  let p ← mkAppM ``ValidCall.after_memoryBelow #[vp, belowExpr, fAfter]
                  toCarry := toCarry.push (`localValid, p, false)
    for (outName, proof, isNamed) in toCarry do
      let savedOne ← saveState
      try
        discard <| assertSnapshotFact scope outName proof (named := isNamed)
      catch _ => savedOne.restore
    for chained in chainedBelows do
      let savedOne ← saveState
      try
        discard <| assertSnapshotFact scope `localBelow chained
      catch _ => savedOne.restore
    if !carriedDirectHomes then
      for ch in checkedCompleteAtBefore do
        let savedOne ← saveState
        try
          let p ← mkAppM ``CompleteWritableHomes.after_below #[ch, formedBefore, belowExpr]
          discard <| assertSnapshotFact scope `localHomes p
          carriedDirectHomes := true
          break
        catch _ => savedOne.restore
    if !carriedDirectHomes then
      for lf in loopFrameAtBefore do
        let savedOne ← saveState
        try
          let homes ← mkAppM ``LoopFrame.homes #[lf]
          let p ← mkAppM ``WritableHomes.after_below #[homes, formedBefore, belowExpr]
          discard <| assertSnapshotFact scope `localHomes p
          carriedDirectHomes := true
          break
        catch _ => savedOne.restore
    if !carriedDirectHomes then
      for wh in checkedHomesAtBefore do
        let savedOne ← saveState
        try
          let p ← mkAppM ``WritableHomes.after_below #[wh, formedBefore, belowExpr]
          discard <| assertSnapshotFact scope `localHomes p
          break
        catch _ => savedOne.restore
    let belowId := mkIdent belowDecl.userName
    carrySnapshotReads scope before belowId
    clearSuperseded (← scope.superseded.get)
    return some (carried, belowId)
  catch _ =>
    saved.restore
    return none

/-- Step `stloc index` into a `.root` or `.readOnlyRoot` local slot (unfolding `bind_entry` frame
    definitions if needed), reduce `List.set` on `frame.locals`, transport `LocalSnapshots` and
    `WritableHomes` via `set_slot`, and record `rootFormed` so later home stores preserve it. -/
private def snapshotRootStore? (snapshot methodFound instructionFound : Term) :
    TacticM (Option Term) := withMainContext do
  let saved ← saveState
  try
    let some runTerm := (← instantiateMVars (← getMainTarget)).find? (·.isAppOfArity ``run 8)
      | return none
    let #[_, _, _, runPc, runArgs, runFrame, runStack, memory] := runTerm.getAppArgs | return none
    let (method, op) ← snapshotFetched methodFound instructionFound
    let some #[idxExpr] := argumentsOf? (← whnf op) ``CIL.Instruction.stloc 1 | return none
    let some idx ← getNatValue? (← whnf idxExpr) | return none
    let frameW ← whnf runFrame
    let some #[act, localsExpr, owned, stackBytes, resumptions] :=
      argumentsOf? frameW ``Frame.mk 5 | return none
    let slotEntries ← listEntries localsExpr
    let some (_, curSlot) := slotEntries[idx]? | return none
    let curSlotW ← whnf curSlot
    let isRoot := curSlotW.isAppOfArity ``LocalSlot.root 1
    let isRoRoot := curSlotW.isAppOfArity ``LocalSlot.readOnlyRoot 1
    unless isRoot || isRoRoot do return none
    let stackEntries ← listEntries runStack
    let some (_, topVal) := stackEntries[0]? | return none
    let topW ← whnf topVal
    let mut isRoVal := false
    let refOpt? : Option Expr ←
      if let some #[mr] := argumentsOf? topW ``Value.reference 1 then
        pure (some mr)
      else if let some #[mr] := argumentsOf? topW ``Value.readOnlyReference 1 then
        isRoVal := true
        pure (some mr)
      else pure none
    let some mrExpr := refOpt? | return none
    let mrW ← whnf mrExpr
    let (newSlot, lemmaName, addrRef?, formProof?) :
        Expr × Name × Option Expr × Option Expr ←
      if let some #[r] := argumentsOf? mrW ``ManagedReference.address 1 then
        let some fp ← findReferenceForm memory r | return none
        let newSlot :=
          if isRoVal then mkApp (mkConst ``LocalSlot.readOnlyRoot) mrExpr
          else mkApp (mkConst ``LocalSlot.root)
            (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``ManagedReference) mrExpr)
        let lemmaName := match isRoot, isRoVal with
          | true, false => ``step_stloc_root_address
          | false, false => ``step_stloc_root_from_readOnlyRoot_address
          | true, true => ``step_stloc_readOnlyRoot_address
          | false, true => ``step_stloc_readOnlyRoot_from_readOnlyRoot_address
        pure (newSlot, lemmaName, some r, some fp)
      else if !isRoVal && isRoot && mrW.isConstOf ``ManagedReference.null then
        let newSlot := mkApp (mkConst ``LocalSlot.root)
          (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``ManagedReference)
            (mkConst ``ManagedReference.null))
        pure (newSlot, ``step_stloc_root_null, none, none)
      else return none
    let scope ← SnapshotScope.start
    let mut formTerm? : Option Term := none
    if let (some _, some fp) := (addrRef?, formProof?) then
      formTerm? := some (← assertSnapshotFact scope `rootFormed fp)
    let bodyT ← Term.exprToSyntax method
    let pcT ← Term.exprToSyntax runPc
    let argsT ← Term.exprToSyntax runArgs
    let frameT ← Term.exprToSyntax runFrame
    let idxT := Syntax.mkNumLit (toString idx)
    let stepTerm : Term ← match formTerm? with
      | some fT =>
        `(term| $(mkCIdent lemmaName) (body := $bodyT) (pc := $pcT) (index := $idxT)
          (args := $argsT) (frame := $frameT) rfl $fT)
      | none =>
        `(term| $(mkCIdent lemmaName) (body := $bodyT) (pc := $pcT) (index := $idxT)
          (args := $argsT) (frame := $frameT) rfl)
    evalTactic (← `(tactic| (
      cil_strict cil_refine_by run_next_exists (post := _) $methodFound $instructionFound
        $stepTerm ?_
      cil_stack_cleanup)))
    foldRunPc
    -- Build the reduced literal `List LocalSlot` with slot `idx` replaced by `newSlot`.
    let mut updatedSlots := slotEntries.map Prod.snd
    updatedSlots := updatedSlots.set! idx newSlot
    let slotTy := mkConst ``LocalSlot
    let newSlotsExpr := updatedSlots.foldr
      (init := mkApp (mkConst ``List.nil [Level.zero]) slotTy)
      fun s tail => mkApp3 (mkConst ``List.cons [Level.zero]) slotTy s tail
    let newFrameExpr := mkAppN (mkConst ``Frame.mk)
      #[act, newSlotsExpr, owned, stackBytes, resumptions]
    -- Replace `{ runFrame with locals := runFrame.locals.set idx newSlot }` by `newFrameExpr`.
    withMainContext do
      let curTarget ← instantiateMVars (← getMainTarget)
      let reducedTarget ← Meta.transform curTarget (pre := fun e => do
        if e.isAppOfArity ``run 8 then
          let fArg := e.getAppArgs[5]!
          if ← withNewMCtxDepth (isDefEq fArg newFrameExpr) then
            return .done (mkAppN e.getAppFn (e.getAppArgs.set! 5 newFrameExpr))
        return .continue)
      unless reducedTarget == curTarget do
        replaceMainGoal [← (← getMainGoal).replaceTargetDefEq reducedTarget]
    -- Transport `LocalSnapshots` and `WritableHomes` across `set_slot` to `newSlotsExpr`.
    let snapProof ← Term.withoutErrToSorry <| Term.elabTerm snapshot none
    let snapType ← instantiateMVars (← inferType snapProof)
    let some #[snapMem, oldSlots, known] := argumentsOf? snapType ``LocalSnapshots 3
      | saved.restore; return none
    let unknownGoal ← mkEq (mkApp known (mkNatLit idx))
      (mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``CIL.Value))
    let unknownMVar ← mkFreshExprMVar unknownGoal
    let rem ← Tactic.run unknownMVar.mvarId! (evalTactic (← `(tactic|
      first | rfl | (simp [rememberLocal, forgetLocals, knownLocals]; done))))
    unless rem.isEmpty do
      saved.restore
      return none
    let newSnapRaw ← mkAppOptM ``LocalSnapshots.set_slot
      #[some snapMem, some oldSlots, some known, some snapProof, some (mkNatLit idx),
        some newSlot, some (← instantiateMVars unknownMVar)]
    let newSnapType := mkApp3 (mkConst ``LocalSnapshots) snapMem newSlotsExpr known
    let snapName ← mkFreshUserName `localSnapshots
    replaceMainGoal [(← addFact (← getMainGoal) snapName newSnapType newSnapRaw).2]
    let notHomeMVar ← mkFreshExprMVar (← Term.elabType (← `(
      ∀ stored reference, $(← Term.exprToSyntax newSlot) ≠ LocalSlot.bytes stored reference)))
    let remNot ← Tactic.run notHomeMVar.mvarId! (evalTactic (← `(tactic|
      intro _ _ h; exact LocalSlot.noConfusion h)))
    if remNot.isEmpty then
      let notHomeProof ← instantiateMVars notHomeMVar
      let decls := (← getLCtx).decls.toArray
      let mut carriedDirectHomes := false
      let mut loopFrameAtMem : Array Expr := #[]
      let mut checkedHomesAtMem : Array Expr := #[]
      for decl? in decls do
        let some decl := decl? | continue
        if decl.isImplementationDetail then continue
        let dt := (← instantiateMVars decl.type).consumeMData
        if let some #[hMem, hLow, hKinds, hSlots] := argumentsOf? dt ``WritableHomes 4 then
          if (← exprMemEq hMem memory) && (← withNewMCtxDepth (isDefEq hSlots oldSlots)) then
            let innerSaved ← saveState
            try
              let nextHomes ← mkAppOptM ``WritableHomes.set_slot
                #[some hMem, some hLow, some hKinds, some hSlots, some decl.toExpr,
                  some (mkNatLit idx), some newSlot, some notHomeProof]
              let nextType := mkApp4 (mkConst ``WritableHomes) hMem hLow hKinds newSlotsExpr
              let hName ← if !isSnapshotStoreName decl.userName && !decl.userName.hasMacroScopes
                then pure decl.userName else mkFreshUserName `localHomes
              replaceMainGoal [(← addFact (← getMainGoal) hName nextType nextHomes).2]
              carriedDirectHomes := true
            catch _ => innerSaved.restore
        else if let some #[hMem, hLow, hKinds, hSlots] :=
            argumentsOf? dt ``CompleteWritableHomes 4 then
          if (← exprMemEq hMem memory) && (← withNewMCtxDepth (isDefEq hSlots oldSlots)) then
            let innerSaved ← saveState
            try
              let wh ← mkAppM ``CompleteWritableHomes.writable #[decl.toExpr]
              let nextHomes ← mkAppOptM ``WritableHomes.set_slot
                #[some hMem, some hLow, some hKinds, some hSlots, some wh,
                  some (mkNatLit idx), some newSlot, some notHomeProof]
              let nextType := mkApp4 (mkConst ``WritableHomes) hMem hLow hKinds newSlotsExpr
              let hName ← mkFreshUserName `localHomes
              replaceMainGoal [(← addFact (← getMainGoal) hName nextType nextHomes).2]
              carriedDirectHomes := true
            catch _ => innerSaved.restore
        else if let some #[_, _, fMem, _, fSlots, _] := argumentsOf? dt ``LoopFrame 6 then
          if (← exprMemEq fMem memory) && (← withNewMCtxDepth (isDefEq fSlots oldSlots)) then
            loopFrameAtMem := loopFrameAtMem.push decl.toExpr
        else if let some (homesExpr, hMem, _, hSlots) ← writableHomesFromDecl? decl then
          if (← exprMemEq hMem memory) && (← withNewMCtxDepth (isDefEq hSlots oldSlots)) then
            checkedHomesAtMem := checkedHomesAtMem.push homesExpr
      if !carriedDirectHomes then
        for lf in loopFrameAtMem do
          let innerSaved ← saveState
          try
            let homes ← mkAppM ``LoopFrame.homes #[lf]
            let hType := (← instantiateMVars (← inferType homes)).consumeMData
            if let some #[hMem, hLow, hKinds, hSlots] := argumentsOf? hType ``WritableHomes 4 then
              let nextHomes ← mkAppOptM ``WritableHomes.set_slot
                #[some hMem, some hLow, some hKinds, some hSlots, some homes,
                  some (mkNatLit idx), some newSlot, some notHomeProof]
              let nextType := mkApp4 (mkConst ``WritableHomes) hMem hLow hKinds newSlotsExpr
              let hName ← mkFreshUserName `localHomes
              replaceMainGoal [(← addFact (← getMainGoal) hName nextType nextHomes).2]
              carriedDirectHomes := true
              break
          catch _ => innerSaved.restore
      if !carriedDirectHomes then
        for ch in checkedHomesAtMem do
          let innerSaved ← saveState
          try
            let hType := (← instantiateMVars (← inferType ch)).consumeMData
            if let some #[hMem, hLow, hKinds, hSlots] := argumentsOf? hType ``WritableHomes 4 then
              let nextHomes ← mkAppOptM ``WritableHomes.set_slot
                #[some hMem, some hLow, some hKinds, some hSlots, some ch,
                  some (mkNatLit idx), some newSlot, some notHomeProof]
              let nextType := mkApp4 (mkConst ``WritableHomes) hMem hLow hKinds newSlotsExpr
              let hName ← mkFreshUserName `localHomes
              replaceMainGoal [(← addFact (← getMainGoal) hName nextType nextHomes).2]
              break
          catch _ => innerSaved.restore
    return some (mkIdent snapName)
  catch _ =>
    saved.restore
    return none

/-- Step `ldloc index` from a `.root` or `.readOnlyRoot` local slot using the carried `form`
    hypothesis (`rootFormed` or caller `form`). -/
private def snapshotRootLoad? (methodFound instructionFound : Term) :
    TacticM (Option Term) := withMainContext do
  let saved ← saveState
  try
    let some runTerm := (← instantiateMVars (← getMainTarget)).find? (·.isAppOfArity ``run 8)
      | return none
    let #[_, _, _, runPc, runArgs, runFrame, runStack, memory] := runTerm.getAppArgs | return none
    let (method, op) ← snapshotFetched methodFound instructionFound
    let some #[idxExpr] := argumentsOf? (← whnf op) ``CIL.Instruction.ldloc 1 | return none
    let some idx ← getNatValue? (← whnf idxExpr) | return none
    let frameW ← whnf runFrame
    let some #[_, localsExpr, _, _, _] := argumentsOf? frameW ``Frame.mk 5 | return none
    let slotEntries ← listEntries localsExpr
    let some (_, curSlot) := slotEntries[idx]? | return none
    let curSlotW ← whnf curSlot
    let bodyT ← Term.exprToSyntax method
    let pcT ← Term.exprToSyntax runPc
    let argsT ← Term.exprToSyntax runArgs
    let frameT ← Term.exprToSyntax runFrame
    let stackT ← Term.exprToSyntax runStack
    let idxT := Syntax.mkNumLit (toString idx)
    if let some #[optMr] := argumentsOf? curSlotW ``LocalSlot.root 1 then
      let some #[_, mr] := argumentsOf? (← whnf optMr) ``Option.some 2 | return none
      let mrW ← whnf mr
      if let some #[r] := argumentsOf? mrW ``ManagedReference.address 1 then
        let some fp ← findReferenceForm memory r | return none
        let fT ← Term.exprToSyntax fp
        return some (← `(term| step_ldloc_root_address (body := $bodyT) (pc := $pcT)
          (index := $idxT) (args := $argsT) (stack := $stackT) (frame := $frameT) rfl $fT))
      else if mrW.isConstOf ``ManagedReference.null then
        return some (← `(term| step_ldloc_root_null (body := $bodyT) (pc := $pcT)
          (index := $idxT) (args := $argsT) (stack := $stackT) (frame := $frameT) rfl))
    else if let some #[mr] := argumentsOf? curSlotW ``LocalSlot.readOnlyRoot 1 then
      if let some #[r] := argumentsOf? (← whnf mr) ``ManagedReference.address 1 then
        let some fp ← findReferenceForm memory r | return none
        let fT ← Term.exprToSyntax fp
        return some (← `(term| step_ldloc_readOnlyRoot_address (body := $bodyT) (pc := $pcT)
          (index := $idxT) (args := $argsT) (stack := $stackT) (frame := $frameT) rfl $fT))
    return none
  catch _ =>
    saved.restore
    return none

/-- Index element `idx` of a literal `List.cons` spine without running `whnf` on `GetElem?`. -/
private def listElementAt? (listExpr : Expr) (idx : Nat) : MetaM (Option Expr) := do
  let mut cur := listExpr.consumeMData
  for _ in [:idx] do
    if !cur.isAppOfArity ``List.cons 3 then
      cur := (← whnf cur).consumeMData
    if let some #[_, _, tl] := argumentsOf? cur ``List.cons 3 then
      cur := tl.consumeMData
    else return none
  if !cur.isAppOfArity ``List.cons 3 then
    cur := (← whnf cur).consumeMData
  if let some #[_, hd, _] := argumentsOf? cur ``List.cons 3 then
    return some hd
  return none

/-- Cached decoded method code and link program counters for a snapshot walk, avoiding repeated
    `whnf` of `CIL.Method` and quadratic `List.cons` traversals of `code` on every step. -/
private structure SnapshotWalkCodeCache where
  program : Expr
  methodIdx : Nat
  body : Expr
  bodyW : Expr
  codeOps : Array Expr
  linkPcs : Array Nat

/-- Look up or populate the cached decoded method body, instruction array, and link pcs for
    `(program, methodIdx)`. -/
private def lookupWalkCodeCache (cacheRef : IO.Ref (Option SnapshotWalkCodeCache))
    (program methodIdx : Expr) (facts : Array Term) :
    TacticM (Option SnapshotWalkCodeCache) := do
  -- `bind_method` and `bind_callee` emit ordinary definitions for the method index.
  let some mIdx ← getNatValue? (← whnf methodIdx) | return none
  if let some cached ← cacheRef.get then
    if cached.methodIdx == mIdx && cached.program == program then
      return some cached
  let body? : Option Expr ← do
    if let some b ← listElementAt? program mIdx then pure (some b)
    else
      let lctx ← getLCtx
      let lookup ← mkAppM ``GetElem?.getElem? #[program, methodIdx]
      let mut hit : Option Expr := none
      for fact in facts do
        if !fact.raw.isIdent then continue
        let some d := lctx.findFromUserName? fact.raw.getId | continue
        if let some (_, l, r) := (← instantiateMVars d.type).consumeMData.eq? then
          if l.consumeMData.isAppOf ``GetElem?.getElem? then
            if ← withNewMCtxDepth (isDefEq l lookup) then
              if let some #[_, b] := argumentsOf? (← whnfR r) ``Option.some 2 then
                hit := some b; break
      pure hit
  let some body := body? | return none
  let bodyW := (← whnf body).consumeMData
  unless bodyW.isAppOf ``CIL.Method.mk && bodyW.getAppNumArgs > 1 do return none
  let some codeOps ← try
      pure (some ((← listEntries bodyW.getAppArgs[1]!).map (·.2)))
    catch _ => pure none | return none
  let linkPcs : Array Nat ←
    if bodyW.getAppNumArgs ≥ 10 then
      try
        let mut pcs : Array Nat := #[]
        for (_, pair) in ← listEntries bodyW.getAppArgs[9]! do
          if let some #[_, _, k, _] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
            if let some pcN ← getNatValue? (← whnfR k) then
              pcs := pcs.push pcN
        pure pcs
      catch _ => pure #[]
    else pure #[]
  let entry : SnapshotWalkCodeCache := { program, methodIdx := mIdx, body, bodyW, codeOps, linkPcs }
  cacheRef.set (some entry)
  return some entry

/-- Look up or populate the cached local-slot array for `runFrame`. -/
private def lookupWalkFrameSlots (frameCacheRef : IO.Ref (Option (Expr × Array Expr)))
    (runFrame : Expr) : MetaM (Option (Array Expr)) := do
  if let some (cachedFrame, slots) ← frameCacheRef.get then
    if cachedFrame == runFrame then return some slots
  let frameW := (← whnf runFrame).consumeMData
  unless frameW.isAppOfArity ``Frame.mk 5 do return none
  let some slots ← try
      pure (some ((← listEntries frameW.getAppArgs[1]!).map (·.2)))
    catch _ => pure none | return none
  frameCacheRef.set (some (runFrame, slots))
  return some slots

/-- Whether the active `run` goal's next instruction is a pure local, stack, arithmetic, scalar
    argument load, or scalar/void return that cannot consume prepared `ValidCall` or caller-read
    step facts, allowing post-store `prepareSnapshotStepFacts` to stay deferred until a memory,
    reference, branch, or call step needs it. -/
private def nextSnapshotOpSkipsPrepare (codeCacheRef : IO.Ref (Option SnapshotWalkCodeCache))
    (frameCacheRef : IO.Ref (Option (Expr × Array Expr))) (pendingFactsChanged : Bool)
    (facts : Array Term) : TacticM Bool := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some runApp := activeRunTerm? target | return false
  let args := runApp.getAppArgs
  let program := args[0]!
  let methodIdx := args[2]!
  let pcExpr := args[3]!
  let runArgs := args[4]!
  let runFrame := args[5]!
  let runStack := args[6]!
  let some pcVal ← getNatValue? (← whnfR pcExpr) | return false
  let some cache ← lookupWalkCodeCache codeCacheRef program methodIdx facts | return false
  let some opRaw := cache.codeOps[pcVal]? | return false
  let opExpr := (← whnfR opRaw).consumeMData
  let some opName := opExpr.getAppFn.constName? | return false
  if opName == ``CIL.Instruction.stloc || opName == ``CIL.Instruction.ldloc then
    if let some #[idxExpr] := argumentsOf? opExpr opName 1 then
      if let some idx ← getNatValue? (← whnfR idxExpr) then
        if let some slots ← lookupWalkFrameSlots frameCacheRef runFrame then
          if let some slotVal := slots[idx]? then
            return (← whnfR slotVal).isAppOf ``LocalSlot.bytes
    return false
  if [``CIL.Instruction.ldloca, ``CIL.Instruction.ldarga,
      ``CIL.Instruction.ldc_i4, ``CIL.Instruction.ldc_i8,
      ``CIL.Instruction.dup, ``CIL.Instruction.pop, ``CIL.Instruction.nop,
      ``CIL.Instruction.add, ``CIL.Instruction.sub, ``CIL.Instruction.mul,
      ``CIL.Instruction.div, ``CIL.Instruction.div_un,
      ``CIL.Instruction.rem, ``CIL.Instruction.rem_un,
      ``CIL.Instruction.and, ``CIL.Instruction.or, ``CIL.Instruction.xor,
      ``CIL.Instruction.shl, ``CIL.Instruction.shr, ``CIL.Instruction.shr_un,
      ``CIL.Instruction.neg, ``CIL.Instruction.not,
      ``CIL.Instruction.conv_i1, ``CIL.Instruction.conv_i2, ``CIL.Instruction.conv_i4,
      ``CIL.Instruction.conv_i8, ``CIL.Instruction.conv_u1, ``CIL.Instruction.conv_u2,
      ``CIL.Instruction.conv_u4, ``CIL.Instruction.conv_u8,
      ``CIL.Instruction.conv_i, ``CIL.Instruction.conv_u,
      ``CIL.Instruction.ceq, ``CIL.Instruction.clt, ``CIL.Instruction.cgt,
      ``CIL.Instruction.clt_un, ``CIL.Instruction.cgt_un].contains opName then
    return true
  if opName == ``CIL.Instruction.ldarg then
    if let some #[idxExpr] := argumentsOf? opExpr ``CIL.Instruction.ldarg 1 then
      if (← ResolutionFacts.argumentHome? cache.body idxExpr).isSome then return true
      if let some idx ← getNatValue? (← whnfR idxExpr) then
        if let some argVal ← listElementAt? runArgs idx then
          return (← whnfR argVal).isAppOf ``Value.scalar
  if opName == ``CIL.Instruction.call && cache.bodyW.getAppNumArgs ≥ 10 then
    -- Pure scalar/vector calls (unlinked, no `this`, only primitive/vector parameters) never
    -- consume prepared caller-memory step facts; check syntactically without evaluating
    -- `runtimeModel` in `whnf`.
    if let some methodRef := opExpr.getAppArgs[0]? then
      if cache.linkPcs.contains pcVal then
        -- Linked managed calls compose via `run_call_of_contract` reading hypotheses from `lctx`
        -- directly; they only need re-preparation when carried user facts changed.
        if !pendingFactsChanged then return true
      else
        let refW := (← whnf methodRef).consumeMData
        if refW.isAppOf ``CIL.Extraction.MethodRef.mk && refW.getAppNumArgs ≥ 6 then
          let hasThis := (← whnfR refW.getAppArgs[2]!).consumeMData
          if hasThis.isConstOf ``Bool.false then
            let params := refW.getAppArgs[5]!
            let allScalarParams ← try
                let pEntries ← listEntries params
                pEntries.allM fun (_, pTy) => do
                  let pW := (← whnf pTy).consumeMData
                  if pW.isAppOf ``CIL.Extraction.TypeExpr.primitive then return true
                  if pW.isAppOf ``CIL.Extraction.TypeExpr.apply then
                    return (pW.find? fun s => match s with
                      | .lit (.strVal str) =>
                        str.startsWith "System.Runtime.Intrinsics.Vector"
                      | _ => false).isSome
                  return false
              catch _ => pure false
            if allScalarParams then return true
  if opName == ``CIL.Instruction.ret then
    let stackW := (← whnfR runStack).consumeMData
    if stackW.isAppOf ``List.nil then return true
    if let some #[_, hd, tl] := argumentsOf? stackW ``List.cons 3 then
      if (← whnfR tl).isAppOf ``List.nil && (← whnfR hd).isAppOf ``Value.scalar then
        return true
  return false

/-- Which step to try first given the active frame and any supplied step equations. -/
private inductive SnapshotPriority where
  | ordinary
  | localHome
  | root
  deriving BEq

/-- Walk a contract goal with numeric local snapshots: ordinary contract steps, and the numeric
    local loads and stores they do not take, through `initial` and each store's snapshots. The
    walk ends when `continuation` closes the goal, after `limit` steps, or at the first step
    that fails. After each store it crosses, the step facts are prepared again from `facts`
    at the store's memory, where the store restated the caller facts they name. Returns
    whether a step was taken. -/
private def snapshotContractWalkSteps (initial : Term) (facts : Array Term)
    (continuation : Option Term) (limit : Option Nat) (rewritePurePost : Bool := true) :
    TacticM Bool := do
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    if activeInvokeGoal target then
      evalTactic (← `(tactic| cil_unfold_contracts))
  let (initialNumIndices, initialMem?) ← withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    return ((← getLCtx).numIndices, goalExecMemory? target)
  let mut facts := facts
  let finish ← continuation.mapM fun term => do
    return (← cilContractContinuation term).2
  let isInvoke ← withMainContext do
    return activeInvokeGoal (← instantiateMVars (← getMainTarget))
  let mut basePrepared : Array Term ← do
    if !isInvoke then
      let p ← prepareSnapshotStepFacts facts
      evalTactic (← `(tactic| cil_contract_prepare [$[$p:term],*]))
      pure p
    else
      let saved ← saveState
      let entryFacts ← prepareEntryCheckedFacts facts
      evalTactic (← `(tactic| cil_contract_prepare [$[$entryFacts:term],*]))
      let stillInvoke ← withMainContext do
        return activeInvokeGoal (← instantiateMVars (← getMainTarget))
      if stillInvoke then
        saved.restore
        let p ← prepareSnapshotStepFacts facts
        evalTactic (← `(tactic| cil_contract_prepare [$[$p:term],*]))
        let enteredAllocatingFrame ← withMainContext do
          let lctx ← getLCtx
          if lctx.numIndices > initialNumIndices then
            for decl in lctx do
              if decl.index ≥ initialNumIndices && !decl.isImplementationDetail then
                if (← instantiateMVars decl.type).consumeMData.isAppOfArity ``WritableHomes 4 then
                  return true
          let afterPrepareMem? := goalExecMemory? (← instantiateMVars (← getMainTarget))
          if let (some initMem, some afterMem) := (initialMem?, afterPrepareMem?) then
            if initMem != afterMem then
              let mut preparedAtAfter := false
              for decl in lctx do
                if decl.index ≥ initialNumIndices && !decl.isImplementationDetail &&
                    decl.userName.hasMacroScopes then
                  let base := decl.userName.eraseMacroScopes
                  if base == `argumentForm || base == `argumentRead || base == `argumentAccess then
                    if ((← instantiateMVars decl.type).find? (· == afterMem)).isSome then
                      preparedAtAfter := true; break
              if !preparedAtAfter && (← snapshotEvidenceAt afterMem facts) then
                return true
          return false
        if enteredAllocatingFrame then prepareSnapshotStepFacts facts else pure p
      else
        prepareSnapshotStepFacts facts
  let mut prepared := basePrepared
  let mut snapshot ← bindInitialSnapshot initial
  foldRunPc
  let mut lastRunMem? ← snapshotRunMemory
  if let some initialMem := lastRunMem? then
    for hf in ← homeFormedFactsAt initialMem do
      prepared := prepared.push hf
  let codeCacheRef ← IO.mkRef (none : Option SnapshotWalkCodeCache)
  let frameCacheRef ← IO.mkRef (none : Option (Expr × Array Expr))
  let mut taken := 0
  let mut progressed := false
  let mut needsPrepare := false
  let mut pendingFactsChanged := false
  repeat
    if (← getGoals).isEmpty then break
    if let some finish := finish then
      let saved ← saveState
      try
        evalTactic (← `(tactic| cil_strict $finish))
        progressed := true
        break
      catch _ => saved.restore
    if limit.any (taken ≥ ·) then break
    if needsPrepare then
      unless ← nextSnapshotOpSkipsPrepare codeCacheRef frameCacheRef pendingFactsChanged facts do
        if let some current ← snapshotRunMemory then
          if pendingFactsChanged || (← snapshotEvidenceAt current facts) then
            withMainContext do
              let mut stale : Array FVarId := #[]
              for decl in ← getLCtx do
                if decl.isImplementationDetail || !decl.userName.hasMacroScopes then continue
                let base := decl.userName.eraseMacroScopes
                if base == `argumentRead || base == `argumentForm then
                  let ty := (← instantiateMVars decl.type).consumeMData
                  if (ty.find? (· == current)).isNone then
                    stale := stale.push decl.fvarId
              clearSuperseded stale
            basePrepared ← prepareSnapshotStepFacts facts
          prepared := basePrepared ++ (← homeFormedFactsAt current)
        needsPrepare := false
        pendingFactsChanged := false
    let saved ← saveState
    let stepFacts := prepared
    -- A numeric local's step through the snapshots; a store's step may be `supplied`.
    let remembered (supplied : Bool) (localHome : Bool := false) :
        TacticM (Term × Option SnapshotStored × Option Term) :=
      withNormalNodes stepFacts <| withMainContext do
        let (found, instruction, operation) ←
          cilFetchedOp ``run_next_exists some 4 stepFacts
        if !supplied && !localHome && operation == ``CIL.Instruction.stloc then
          if let some updatedSnap ← snapshotRootStore? snapshot found instruction then
            return (updatedSnap, none, none)
        if !supplied && !localHome && operation == ``CIL.Instruction.ldloc then
          if let some rootLoad ← snapshotRootLoad? found instruction then
            evalTactic (← `(tactic| (
              cil_strict cil_refine_by run_next_exists (post := _) $found $instruction $rootLoad ?_
              cil_stack_cleanup)))
            foldRunPc
            return (snapshot, none, none)
        let tracksStore ← snapshotTracks operation found instruction true
        let (updated, checked, stored, extraFact?, loadFVar?) ← if tracksStore then do
            let stored ← snapshotStore snapshot found instruction stepFacts true supplied
            pure (stored.snapshots, stored.stepped, some stored, none, none)
          else if supplied then throwError "The instruction is not a numeric store"
          else if ← snapshotTracks operation found instruction false then do
            let (loaded, fv?) ← snapshotLoad snapshot found instruction stepFacts
            pure (snapshot, loaded, none, none, fv?)
          else if operation == ``CIL.Instruction.ldloca ||
              operation == ``CIL.Instruction.ldarga then do
            let (addr, formed?) ← snapshotAddress found instruction stepFacts
            pure (snapshot, addr, none, formed?, none)
          else throwError "The instruction is not a numeric local"
        evalTactic (← `(tactic| (
          cil_strict cil_refine_by run_next_exists (post := _) $found $instruction $checked ?_
          cil_stack_cleanup)))
        if let some fv := loadFVar? then clearSuperseded #[fv]
        foldRunPc
        return (updated, stored, extraFact?)
    let before ← snapshotRunMemory
    let frameBefore ← snapshotRunFrame
    let goalsBefore := (← getGoals).length
    -- Once the frame cache identifies a byte home, a root probe would fetch the instruction
    -- and unpack the entire frame's slot list again. Supplied steps still take precedence.
    let stepKind : SnapshotPriority ← withMainContext do
      let target ← instantiateMVars (← getMainTarget)
      let some runApp := activeRunTerm? target | return .ordinary
      let args := runApp.getAppArgs
      let program := args[0]!
      let methodIdx := args[2]!
      let pcExpr := args[3]!
      let runFrame := args[5]!
      let some pcVal ← getNatValue? (← whnfR pcExpr) | return .ordinary
      let lctx ← getLCtx
      for fact in facts do
        if fact.raw.isIdent then
          if let some d := lctx.findFromUserName? fact.raw.getId then
            if let some (_, l, _) := (← instantiateMVars d.type).consumeMData.eq? then
              if l.consumeMData.isAppOf ``CIL.Safety.step then return .ordinary
      let some cache ← lookupWalkCodeCache codeCacheRef program methodIdx facts | return .ordinary
      let some opRaw := cache.codeOps[pcVal]? | return .ordinary
      let opExpr := (← whnfR opRaw).consumeMData
      let some opName := opExpr.getAppFn.constName? | return .ordinary
      if opName == ``CIL.Instruction.ldarga then
        let some #[idxExpr] := argumentsOf? opExpr ``CIL.Instruction.ldarga 1 | return .ordinary
        return if (← ResolutionFacts.argumentHome? cache.body idxExpr).isSome then .localHome
          else .ordinary
      unless opName == ``CIL.Instruction.stloc || opName == ``CIL.Instruction.ldloc ||
          opName == ``CIL.Instruction.ldloca do
        return .ordinary
      let some #[idxExpr] := argumentsOf? opExpr opName 1 | return .ordinary
      let some idx ← getNatValue? (← whnfR idxExpr) | return .ordinary
      let some slots ← lookupWalkFrameSlots frameCacheRef runFrame | return .ordinary
      let some slotVal := slots[idx]? | return .ordinary
      let slotW := (← whnfR slotVal).consumeMData
      if slotW.isAppOf ``LocalSlot.bytes then return .localHome
      if (opName == ``CIL.Instruction.stloc || opName == ``CIL.Instruction.ldloc) &&
          (slotW.isAppOf ``LocalSlot.root || slotW.isAppOf ``LocalSlot.readOnlyRoot) then
        return .root
      return .ordinary
    let numDeclsBeforeStep ← withMainContext (return (← getLCtx).numIndices)
    let mut crossed : Option SnapshotStored := none
    let mut externalWrite := false
    let mut callBelow? : Option (Expr × Ident) := none
    let mut extraFact? : Option Term := none
    let mut handledByRemembered := false
    if stepKind != .ordinary then
      let savedRem ← saveState
      try
        let (updated, stored, extra) ← remembered false (stepKind == .localHome)
        snapshot := updated
        crossed := stored
        extraFact? := extra
        handledByRemembered := true
      catch _ =>
        savedRem.restore
    let ordinary ← if handledByRemembered then pure false else try
        cilContractStepNormalized prepared (inSnapshotMode := true)
          (rewritePurePost := rewritePurePost)
        -- If a call left precondition side goals while a remembered local home's address is on
        -- the stack, retry with materialized `homeRead` facts if that leaves fewer goals.
        if (← getGoals).length > goalsBefore then
          if let some mem := before then
            let afterFirst ← saveState
            let firstCount := (← getGoals).length
            saved.restore
            let homeReads ← materializeCallSnapshotReads snapshot mem
            if homeReads.isEmpty then
              afterFirst.restore
            else
              let callFacts := prepared ++ homeReads
              try
                cilContractStepNormalized callFacts (inSnapshotMode := true)
                  (rewritePurePost := rewritePurePost)
                if (← getGoals).length ≥ firstCount then afterFirst.restore
              catch _ => afterFirst.restore
        pure true
      catch _ =>
        saved.restore
        -- Retry a failed call step with remembered local home reads materialized from snapshots
        -- so contracts taking ghost inputs read from `ref` locals can instantiate and compose.
        if let some mem := before then
          let homeReads ← materializeCallSnapshotReads snapshot mem
          if homeReads.isEmpty then
            saved.restore
            pure false
          else
            let callFacts := prepared ++ homeReads
            try
              cilContractStepNormalized callFacts (inSnapshotMode := true)
                (rewritePurePost := rewritePurePost)
              pure true
            catch _ =>
              saved.restore
              pure false
        else
          pure false
    if handledByRemembered then
      pure ()
    else if ordinary then
      foldRunPc
      -- A step that changed memory may be a supplied store, or an external write (`initobj` /
      -- caller output store) whose snapshots follow it via `after_write_below`. A step that
      -- changed `frame.locals` without changing memory may be a `.root` local store.
      let after ← snapshotRunMemory
      let frameAfter ← snapshotRunFrame
      if before.isSome && after.isSome && before != after then
        let addedCallResult ← withMainContext do
          let lctx ← getLCtx
          for idx in [numDeclsBeforeStep:lctx.numIndices] do
            if let some d := lctx.decls[idx]! then
              if !d.isImplementationDetail &&
                  (← instantiateMVars d.type).consumeMData.isAppOf ``CallResult then
                return true
          return false
        if addedCallResult then
          if let some (carriedSnap, changed, belowOpt) ←
              carrySnapshotsAcrossCall snapshot before.get! after.get! rewritePurePost then
            snapshot := carriedSnap
            externalWrite := changed
            if let some belowId := belowOpt then
              callBelow? := some (before.get!, belowId)
        else
          let stepped ← saveState
          saved.restore
          try
            let (updated, stored, extra) ← remembered true
            snapshot := updated
            crossed := stored
            extraFact? := extra
          catch error =>
            stepped.restore
            trace[CIL.snapshots] "{error.toMessageData}"
            if let some carriedSnap ← carrySnapshotsAcrossWrite snapshot before.get! after.get! then
              snapshot := carriedSnap
              externalWrite := true
            else if let some (carriedSnap, changed, belowOpt) ←
                carrySnapshotsAcrossCall snapshot before.get! after.get! rewritePurePost then
              snapshot := carriedSnap
              externalWrite := changed
              if let some belowId := belowOpt then
                callBelow? := some (before.get!, belowId)
            else if let some (carriedSnap, belowId) ←
                carrySnapshotsAcrossMemoryBelow snapshot before.get! after.get! then
              snapshot := carriedSnap
              externalWrite := true
              callBelow? := some (before.get!, belowId)
      else if before == after && frameBefore.isSome && frameAfter.isSome &&
          frameBefore != frameAfter then
        let stepped ← saveState
        saved.restore
        try
          let (updated, stored, extra) ← remembered false
          snapshot := updated
          crossed := stored
          extraFact? := extra
        catch _ =>
          stepped.restore
    else
      try
        let (updated, stored, extra) ← remembered false
        snapshot := updated
        crossed := stored
        extraFact? := extra
      catch error =>
        saved.restore
        -- Rewrite abstract call outputs from `CallResult.post` before giving up on a local step.
        let retried ← try
            let postEqs ← withMainContext do
              let target ← instantiateMVars (← getMainTarget)
              let some runApp := activeRunTerm? target | return #[]
              callPostOutputEqs runApp.getAppArgs[6]! (abstractStackOnly := true)
            if postEqs.isEmpty then pure false
            else if ← rewriteGoalWithPostEqs postEqs then
              let (updated, stored, extra) ← remembered false
              snapshot := updated
              crossed := stored
              extraFact? := extra
              pure true
            else pure false
          catch _ => pure false
        unless retried do
          saved.restore
          trace[CIL.snapshots] "{error.toMessageData}"
          break
    progressed := true
    taken := taken + 1
    if let some curMem ← snapshotRunMemory then
      lastRunMem? := some curMem
    if let some extraFact := extraFact? then
      prepared := prepared.push extraFact
    -- Facts prepared before the store or external write are about the memory it wrote to; update
    -- carried user facts immediately and defer `prepareSnapshotStepFacts` until an instruction
    -- that can consume caller/memory step facts is reached.
    if let some stored := crossed then
      let carried ← carrySuppliedReads stored.source stored.below facts
      let some current ← snapshotRunMemory | continue
      let changed := carried != facts
      if changed then
        facts := carried
        pendingFactsChanged := true
      if changed || (← snapshotEvidenceAt current facts) then
        prepared := facts ++ (← homeFormedFactsAt current)
        needsPrepare := true
      else
        prepared := basePrepared ++ (← homeFormedFactsAt current)
    else if externalWrite then
      let mut updatedFacts := facts
      if let some (callSource, callBelowId) := callBelow? then
        updatedFacts ← carrySuppliedReads callSource callBelowId facts
      let some current ← snapshotRunMemory | continue
      let changed := updatedFacts != facts
      if changed then
        facts := updatedFacts
        pendingFactsChanged := true
      if changed || (← snapshotEvidenceAt current facts) then
        prepared := facts ++ (← homeFormedFactsAt current)
        needsPrepare := true
      else
        prepared := basePrepared ++ (← homeFormedFactsAt current)
  if progressed then
    exposeWalkTailNames initialNumIndices initialMem? lastRunMem?
  return progressed

/-- `snapshotContractWalkSteps` on the record of normal-form nodes of this walk. -/
private def snapshotContractWalk (initial : Term) (facts : Array Term)
    (continuation : Option Term) (limit : Option Nat) (rewritePurePost : Bool := true) :
    TacticM Bool :=
  withNormalRun (snapshotContractWalkSteps initial facts continuation limit rewritePurePost)

/-- Build a diagnostic suffix for `cil_contract_steps (snapshots := ..)` when stepping made no
    progress, naming the stopped pc, opcode, missing context facts, and missing `form` facts for
    reference arguments on the stack when stopped at a call. -/
private def snapshotNoStepDiagnostic : TacticM MessageData := withMainContext do
  let context ← getLCtx
  let env ← getEnv
  let hasHomes ← context.anyM fun d => do
    if d.isImplementationDetail then return false
    let dt := (← instantiateMVars d.type).consumeMData
    return dt.isAppOfArity ``WritableHomes 4 ||
      dt.isAppOfArity ``CompleteWritableHomes 4 ||
      dt.isAppOfArity ``NumericHomes 4 ||
      dt.isAppOfArity ``LoopFrame 6 ||
      (dt.getAppFn.constName?.any fun n => env.contains (n ++ `writableHomes))
  let hasFormed ← context.anyM fun d => do
    if d.isImplementationDetail then return false
    let dt := (← instantiateMVars d.type).consumeMData
    return propTypeMayHaveHead env dt
      #[``Memory.WellFormed, ``ValidCall, ``EntryMemory, ``LoopFrame]
  let mut parts : Array MessageData := #[]
  if let some runApp := activeRunTerm? (← instantiateMVars (← getMainTarget)) then
    let args := runApp.getAppArgs
    let program := args[0]!
    let methodIdx := args[2]!
    let pcExpr := args[3]!
    let stackExpr := args[6]!
    let memory := args[7]!
    let pcMsg : MessageData := match ← (Meta.evalNat pcExpr).run with
      | some pc => m!"{pc}"
      | none => m!"{pcExpr}"
    let op? : Option Expr ← try
        let lookup ← mkAppM ``GetElem?.getElem? #[program, methodIdx]
        let body? : Option Expr ← match argumentsOf? (← whnf lookup) ``Option.some 2 with
          | some #[_, b] => pure (some b)
          | _ => do
            let mut foundBody : Option Expr := none
            for d in context do
              if d.isImplementationDetail then continue
              if let some (_, l, r) := (← instantiateMVars d.type).consumeMData.eq? then
                if ← withNewMCtxDepth (isDefEq l lookup) then
                  if let some #[_, b] := argumentsOf? (← whnfR r) ``Option.some 2 then
                    foundBody := some b; break
            pure foundBody
        let some body := body? | pure none
        let code ← mkAppM ``CIL.Method.code #[body]
        let instr ← mkAppM ``GetElem?.getElem? #[code, pcExpr]
        match argumentsOf? (← whnf instr) ``Option.some 2 with
        | some #[_, op] => pure (some op)
        | _ => do
          let mut foundOp : Option Expr := none
          for d in context do
            if d.isImplementationDetail then continue
            if let some (_, l, r) := (← instantiateMVars d.type).consumeMData.eq? then
              if ← withNewMCtxDepth (isDefEq l instr) then
                if let some #[_, op] := argumentsOf? (← whnfR r) ``Option.some 2 then
                  foundOp := some op; break
          pure foundOp
      catch _ => pure none
    match op? with
    | some op =>
      parts := parts.push m!"stopped at pc {pcMsg} ({op})"
      let opName := op.getAppFn.constName?.getD .anonymous
      if callsCallee opName then
        let stackEntries ← try listEntries stackExpr catch _ => pure #[]
        for (_, val) in stackEntries do
          let valW ← whnf val
          let addrOpt? :=
            (argumentsOf? valW ``Value.reference 1).bind (·[0]?) <|>
            (argumentsOf? valW ``Value.readOnlyReference 1).bind (·[0]?)
          let some addrExpr := addrOpt? | continue
          let some #[refExpr] := argumentsOf? (← whnf addrExpr) ``ManagedReference.address 1
            | continue
          if (← findReferenceForm memory refExpr).isNone then
            parts := parts.push m!"missing `form {memory} {refExpr} = .ok {refExpr}`"
    | none => parts := parts.push m!"stopped at pc {pcMsg}"
  let mut missing : Array String := #[]
  if !hasHomes then missing := missing.push "WritableHomes / CompleteWritableHomes / LoopFrame"
  if !hasFormed then missing := missing.push "Memory.WellFormed / EntryMemory / LoopFrame"
  if !missing.isEmpty then
    parts := parts.push m!"missing from context: {", ".intercalate missing.toList}"
  if parts.isEmpty then return m!""
  return m!" ({MessageData.joinSep parts.toList "; "})"

/-- Compose a finite checked execution while retaining numeric local snapshots. Supplied
    step facts take priority over generated stores, and the snapshots follow a supplied store
    to its memory when the store's premises hold. Homes stated at an earlier memory, or after
    leading slots without byte homes, justify a store once the context shows the current
    memory retains their access. Each store names its memory `storedLocal`, its step
    `storingLocal` and `localSnapshots`, `localFormed`, `localBelow`, `localAccess` and
    `localWrite` about that memory, with a shared suffix `_1`, `_2` once a name is taken, and
    restates the named caller facts of the context there; the step facts are then prepared
    again at that memory, so argument and caller reads continue in the same walk. The optional
    continuation stops the walk. -/
syntax "cil_contract_steps" "(" &"snapshots" ":=" term ")" "[" term,* "]"
  (" until " term)? (" with " ident ident ident)? : tactic
/-- As `cil_contract_steps (snapshots := ..)`, but stop silently after at most `count` steps. -/
syntax "cil_contract_steps" "(" &"snapshots" ":=" term ")" num "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| cil_contract_steps (snapshots := $initial) [$facts:term,*]
      $[until $continuation]? $[with $called:ident $output:ident $call:ident]?) => focus do
    let before := (← withMainContext getLCtx).getFVarIds
    let rewritePurePost := call.isNone
    unless ← snapshotContractWalk initial facts.getElems continuation none rewritePurePost do
      throwError "Snapshot contract stepping took no step{← snapshotNoStepDiagnostic}"
    if let (some called, some output, some call) := (called, output, call) then
      unless ← cilNameCall before called.getId output.getId call.getId do
        throwError (← cilNoCallDiagnostic)
  | `(tactic| cil_contract_steps (snapshots := $initial) $count:num [$facts:term,*]) =>
    focus do
      discard <| snapshotContractWalk initial facts.getElems none (some count.getNat)

/-- Carry `LocalSnapshots`, `CompleteWritableHomes`, `WritableHomes`, `ValidCall`,
    `StaticWorldValid`, `Memory.WellFormed`, `MemoryBelow`, `AccessBelow`, `localGrown`, and
    caller reads/access/form facts across a completed `cil_contract_construct` step using
    `ConstructStorage.confined_nil` and `FrameInvariants`. -/
private def carryFactsAcrossConstruct (snapshot? : Option Term := none) : TacticM Unit :=
  withMainContext do
    let context ← getLCtx
    -- Locate the most recent `ConstructStorage memory updated temporary size`.
    let mut storageInfo? : Option (LocalDecl × Expr × Expr × Expr × Expr) := none
    for step in [:context.numIndices] do
      let some decl := context.decls[context.numIndices - 1 - step]! | continue
      if decl.isImplementationDetail then continue
      let type := (← instantiateMVars decl.type).consumeMData
      if let some #[mem, upd, temp, sz] := argumentsOf? type ``ConstructStorage 4 then
        storageInfo? := some (decl, mem, upd, temp, sz)
        break
    let some (storageDecl, before, updated, temporary, sizeExpr) := storageInfo?
      | throwError "cil_carry_construct: no ConstructStorage hypothesis in scope"
    -- Locate matching `CallResult ... updated final _` and `FrameInvariants _ before final`.
    let mut callDecl? : Option (LocalDecl × Expr) := none
    for step in [:context.numIndices] do
      let some decl := context.decls[context.numIndices - 1 - step]! | continue
      if decl.isImplementationDetail then continue
      let type := (← instantiateMVars decl.type).consumeMData
      unless type.isAppOf ``CallResult do continue
      let args := type.getAppArgs
      if args.size < 3 then continue
      if ← exprMemEq args[args.size - 3]! updated then
        callDecl? := some (decl, args[args.size - 2]!)
        break
    let some (callDecl, after) := callDecl?
      | throwError "cil_carry_construct: no CallResult matching ConstructStorage in scope"
    let mut keptDecl? : Option LocalDecl := none
    for step in [:context.numIndices] do
      let some decl := context.decls[context.numIndices - 1 - step]! | continue
      if decl.isImplementationDetail then continue
      let type := (← instantiateMVars decl.type).consumeMData
      if let some #[_, fBefore, fAfter] := argumentsOf? type ``FrameInvariants 3 then
        if (← exprMemEq fBefore before) && (← exprMemEq fAfter after) then
          keptDecl? := some decl
          break
    let some keptDecl := keptDecl?
      | throwError "cil_carry_construct: no FrameInvariants matching ConstructStorage in scope"
    let some formedBefore ← findWellFormedAt before
      | throwError "cil_carry_construct: no Memory.WellFormed hypothesis at pre-construct memory"
    let framedRaw ← mkAppM ``CallResult.framed #[callDecl.toExpr]
    let entryType ← mkAppM ``Prod #[mkConst ``Reference, mkConst ``Nat]
    let singlePair ← mkAppM ``Prod.mk #[temporary, sizeExpr]
    let singleList := mkApp3 (mkConst ``List.cons [Level.zero]) entryType singlePair
      (mkApp (mkConst ``List.nil [Level.zero]) entryType)
    let framedClean ← mkExpectedTypeHint framedRaw
      (mkApp3 (mkConst ``Confined) singleList updated after)
    let confinedNil ← mkAppM ``ConstructStorage.confined_nil #[storageDecl.toExpr, framedClean]
    let belowProof ← mkAppM ``Confined.nil_memoryBelow #[confinedNil]
    let formedAfter ← mkAppM ``FrameInvariants.formed #[keptDecl.toExpr]
    let grownProof ← mkAppM ``Confined.grows #[confinedNil]
    let scope ← SnapshotScope.start
    discard <| assertSnapshotFact scope `localFormed formedAfter
    discard <| assertSnapshotFact scope `localGrown grownProof
    let belowTerm ← assertSnapshotFact scope `localBelow belowProof
    let belowIdent : Ident := ⟨belowTerm.raw⟩
    let confinedTerm ← Term.exprToSyntax confinedNil
    let formedAfterTerm ← Term.exprToSyntax formedAfter
    let mut carriedSnapshot := false
    let snapIdx := firstUnusedSuffix (← getLCtx) #["localSnapshots"]
    let snapOutName := suffixedName snapIdx "localSnapshots"
    -- If a specific snapshot term was given (e.g. `LocalSnapshots.empty _ _`), carry it first.
    if let some snapTerm := snapshot? then
      let savedSnap ← saveState
      try
        let snapProof ← try
            let p ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm snapTerm none
            let p ← instantiateMVars p
            if p.hasMVar then throwError "Snapshot has metavariables"
            pure p
          catch _ =>
            savedSnap.restore
            let target ← instantiateMVars (← getMainTarget)
            let some runApp := activeRunTerm? target | throwError "Not a run goal"
            let locals ← mkAppM ``Frame.locals #[runApp.getAppArgs[5]!]
            let known ← mkFreshExprMVar (← mkArrow (mkConst ``Nat)
              (mkApp (mkConst ``Option [Level.zero]) (mkConst ``CIL.Value)))
            let expected ← mkAppM ``LocalSnapshots #[before, locals, known]
            let p ← Term.withoutErrToSorry <| Term.withSynthesize <|
              Term.elabTermEnsuringType snapTerm (some expected)
            instantiateMVars p
        let snapType ← instantiateMVars (← inferType snapProof)
        if let some #[m, _, _] := argumentsOf? snapType ``LocalSnapshots 3 then
          if ← exprMemEq m before then
            let carried ← mkAppM ``LocalSnapshots.after_confined_nil
              #[snapProof, formedBefore, confinedNil]
            discard <| assertSnapshotFact scope snapOutName carried (named := true)
            carriedSnapshot := true
      catch _ => savedSnap.restore
    let env ← getEnv
    let mut carriedDirectHomes := false
    let mut loopFrameAtBefore : Array Expr := #[]
    let mut checkedCompleteAtBefore : Array Expr := #[]
    let mut checkedHomesAtBefore : Array Expr := #[]
    let chainCallerIntoConstruct (callerMem keptProof : Expr) : TacticM Unit := do
      if let some within ← proveNextIdentityLe callerMem before then
        let wTerm ← Term.exprToSyntax within
        let bW ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
          (← `(Confined.memoryBelow_of_above $confinedTerm $wTerm (fun _ h => nomatch h))) none
        let nextBelow ← mkAppM ``MemoryBelow.trans #[keptProof, bW]
        discard <| assertSnapshotFact scope `localBelow nextBelow
    let decls := (← getLCtx).decls.toArray
    for decl? in decls do
      let some decl := decl? | continue
      if decl.isImplementationDetail || isWalkTailAlias decl then continue
      let type := (← instantiateMVars decl.type).consumeMData
      let innerSaved ← saveState
      try
        if !carriedSnapshot && type.isAppOfArity ``LocalSnapshots 3 then
          let m := type.getAppArgs[0]!
          if ← exprMemEq m before then
            let carried ← mkAppM ``LocalSnapshots.after_confined_nil
              #[decl.toExpr, formedBefore, confinedNil]
            discard <| assertSnapshotFact scope snapOutName carried (named := true)
            carriedSnapshot := true
        else if let some #[m, _, _, _] := argumentsOf? type ``CompleteWritableHomes 4 then
          if ← exprMemEq m before then
            let next ← mkAppM ``CompleteWritableHomes.after_confined
              #[decl.toExpr, confinedNil, formedBefore]
            discard <| assertSnapshotFact scope decl.userName next
              (named := !isSnapshotStoreName decl.userName)
            carriedDirectHomes := true
        else if let some #[m, _, _, _] := argumentsOf? type ``WritableHomes 4 then
          if ← exprMemEq m before then
            let next ← mkAppM ``WritableHomes.after_confined
              #[decl.toExpr, confinedNil, formedBefore]
            discard <| assertSnapshotFact scope decl.userName next
              (named := !isSnapshotStoreName decl.userName)
            carriedDirectHomes := true
        else if let some #[_, _, fMem, _, _, _] := argumentsOf? type ``LoopFrame 6 then
          if ← exprMemEq fMem before then
            loopFrameAtBefore := loopFrameAtBefore.push decl.toExpr
        else if let some #[src, m] := argumentsOf? type ``EntryMemory 2 then
          if ← exprMemEq m before then
            let kept ← mkAppM ``EntryMemory.kept #[decl.toExpr]
            chainCallerIntoConstruct src kept
        else if let some #[_, m] := argumentsOf? type ``StaticWorldValid 2 then
          if ← exprMemEq m before then
            let next ← mkAppM ``FrameInvariants.staticWorld #[keptDecl.toExpr, decl.toExpr]
            discard <| assertSnapshotFact scope decl.userName next
              (named := !isSnapshotStoreName decl.userName)
        else if let some #[m, _, _] := argumentsOf? type ``ValidCall 3 then
          if ← exprMemEq m before then
            let dTerm ← Term.exprToSyntax decl.toExpr
            let next ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm (← `(
              ValidCall.after_confined $dTerm $confinedTerm $formedAfterTerm
                (fun _ _ _ h => nomatch h))) none
            discard <| assertSnapshotFact scope `localValid next
        else if let .const structName _ := type.getAppFn then
          if let some (chExpr, hMem, _, _) ← completeWritableHomesFromDecl? decl then
            if ← exprMemEq hMem before then
              checkedCompleteAtBefore := checkedCompleteAtBefore.push chExpr
          if let some (whExpr, hMem, _, _) ← writableHomesFromDecl? decl then
            if ← exprMemEq hMem before then
              checkedHomesAtBefore := checkedHomesAtBefore.push whExpr
          if let some (entryExpr, src, m) ← entryMemoryFromDecl? decl then
            if ← exprMemEq m before then
              let kept ← mkAppM ``EntryMemory.kept #[entryExpr]
              chainCallerIntoConstruct src kept
          for sf in findStructFieldsByEqLhsHead env structName ``enterFrame do
            try
              let sp ← mkProjection decl.toExpr sf
              let st := (← instantiateMVars (← inferType sp)).consumeMData
              if let some (_, lhs, rhs) := st.eq? then
                if let some #[_, _, src] := argumentsOf? lhs ``enterFrame 3 then
                  if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                    if let some #[_, _, _, m] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
                      if ← exprMemEq m before then
                        let kept ← mkAppOptM ``enterFrame_preserves_caller_memory
                          #[none, none, none, none, none, some sp]
                        chainCallerIntoConstruct src kept
            catch _ => pure ()
          for (head, subP, subT) in ← extractByHeadFromProof decl.toExpr type
              #[``ValidCall, ``StaticWorldValid] do
            if head == ``ValidCall then
              if let some #[m, _, _] := argumentsOf? subT ``ValidCall 3 then
                if ← exprMemEq m before then
                  let vTerm ← Term.exprToSyntax subP
                  let next ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm (← `(
                    ValidCall.after_confined $vTerm $confinedTerm $formedAfterTerm
                      (fun _ _ _ h => nomatch h))) none
                  discard <| assertSnapshotFact scope `localValid next
            else if head == ``StaticWorldValid then
              if let some #[_, m] := argumentsOf? subT ``StaticWorldValid 2 then
                if ← exprMemEq m before then
                  let next ← mkAppM ``FrameInvariants.staticWorld #[keptDecl.toExpr, subP]
                  discard <| assertSnapshotFact scope `localWorld next
        else if let some #[w, _, m] := argumentsOf? type ``MemoryBelow 3 then
          if ← exprMemEq m before then
            let step? : Option Expr ← do
              let bNext := mkApp (mkConst ``Memory.nextIdentity) before
              if ← withNewMCtxDepth (isDefEq w bNext) then
                pure (some belowProof)
              else if let some #[srcMem] := argumentsOf? w ``Memory.nextIdentity 1 then
                match ← proveNextIdentityLe srcMem before with
                | some within =>
                  let wTerm ← Term.exprToSyntax within
                  pure (some (← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
                    (← `(Confined.memoryBelow_of_above $confinedTerm $wTerm (fun _ h => nomatch h)))
                    none))
                | none => pure none
              else pure none
            if let some step := step? then
              let nextBelow ← mkAppM ``MemoryBelow.trans #[decl.toExpr, step]
              let keepEarlier := !isSnapshotStoreName decl.userName && !decl.userName.hasMacroScopes
              if keepEarlier then
                let base := decl.userName.toString
                let archiveIdx := firstUnusedSuffix (← getLCtx) #[base]
                let archiveName := suffixedName archiveIdx base
                replaceMainGoal [← (← getMainGoal).rename decl.fvarId archiveName]
              discard <| assertSnapshotFact scope decl.userName nextBelow
                (named := !isSnapshotStoreName decl.userName)
        else if let some #[w, _, m] := argumentsOf? type ``AccessBelow 3 then
          if ← exprMemEq m before then
            let bNext := mkApp (mkConst ``Memory.nextIdentity) before
            let step? : Option Expr ← do
              if ← withNewMCtxDepth (isDefEq w bNext) then
                pure (some (← mkAppM ``MemoryBelow.accessBelow #[belowProof]))
              else if let some #[srcMem] := argumentsOf? w ``Memory.nextIdentity 1 then
                match ← proveNextIdentityLe srcMem before with
                | some within =>
                  let wTerm ← Term.exprToSyntax within
                  let bW ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
                    (← `(Confined.memoryBelow_of_above $confinedTerm $wTerm (fun _ h => nomatch h)))
                    none
                  pure (some (← mkAppM ``MemoryBelow.accessBelow #[bW]))
                | none => pure none
              else pure none
            if let some step := step? then
              let nextAcc ← mkAppM ``AccessBelow.trans #[decl.toExpr, step]
              discard <| assertSnapshotFact scope decl.userName nextAcc
                (named := !isSnapshotStoreName decl.userName)
        else if let some (_, op, rhs) := type.eq? then
          if let some #[m, _, _, _, _] := argumentsOf? op ``access 5 then
            if ← exprMemEq m before then
              let old ← mkAppM ``Memory.WellFormed.access_bound #[formedBefore, decl.toExpr]
              let nextAcc ← mkAppM ``ConstructStorage.after_construct_access
                #[storageDecl.toExpr, framedClean, decl.toExpr, old]
              let isOwn := isSnapshotOwnName decl.userName || decl.userName.hasMacroScopes
              let base := if isOwn then `snapshotAccess else decl.userName
              discard <| assertSnapshotFact scope base nextAcc (named := !isOwn)
          else if let some #[m, _] := argumentsOf? op ``form 2 then
            if ← exprMemEq m before then
              let erased := decl.userName.eraseMacroScopes
              if erased == `rootFormed || erased == `homeFormed || !decl.userName.hasMacroScopes
              then
                let nextForm ← mkAppM ``Confined.form #[confinedNil, formedBefore, decl.toExpr]
                let isOwn := erased == `rootFormed || erased == `homeFormed ||
                  decl.userName.hasMacroScopes
                let base := if isOwn then erased else decl.userName
                discard <| assertSnapshotFact scope base nextForm (named := !isOwn)
          else if let some #[_, _, src] := argumentsOf? op ``enterFrame 3 then
            if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
              if let some #[_, _, _, m] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
                if ← exprMemEq m before then
                  let kept ← mkAppOptM ``enterFrame_preserves_caller_memory
                    #[none, none, none, none, none, some decl.toExpr]
                  chainCallerIntoConstruct src kept
      catch _ => innerSaved.restore
    if !carriedDirectHomes then
      for ch in checkedCompleteAtBefore do
        let savedOne ← saveState
        try
          let next ← mkAppM ``CompleteWritableHomes.after_confined #[ch, confinedNil, formedBefore]
          discard <| assertSnapshotFact scope `localHomes next
          carriedDirectHomes := true
          break
        catch _ => savedOne.restore
    if !carriedDirectHomes then
      for lf in loopFrameAtBefore do
        let savedOne ← saveState
        try
          let homes ← mkAppM ``LoopFrame.homes #[lf]
          let next ← mkAppM ``WritableHomes.after_confined #[homes, confinedNil, formedBefore]
          discard <| assertSnapshotFact scope `localHomes next
          carriedDirectHomes := true
          break
        catch _ => savedOne.restore
    if !carriedDirectHomes then
      for wh in checkedHomesAtBefore do
        let savedOne ← saveState
        try
          let next ← mkAppM ``WritableHomes.after_confined #[wh, confinedNil, formedBefore]
          discard <| assertSnapshotFact scope `localHomes next
          break
        catch _ => savedOne.restore
    loopCarryBelow before belowIdent scope.superseded
    carrySnapshotReads scope before belowIdent
    clearSuperseded (← scope.superseded.get)

/-- Carry snapshot/walk state (`LocalSnapshots`, `WritableHomes`, `ValidCall`, `StaticWorldValid`,
    `Memory.WellFormed`, `MemoryBelow`, `AccessBelow`, caller reads/access/form) across the most
    recent `cil_contract_construct` step. -/
elab "cil_carry_construct" : tactic => carryFactsAcrossConstruct none

/-- Apply a constructor contract at `newobj` in snapshot mode: discharges `wellFormed` and
    standard storage preconditions (`storage.formed`, `storage.writable`, `storage.zeroed`),
    introduces the constructed continuation state, and carries `LocalSnapshots` and all walk
    invariants to the post-construction memory. Leaves each `wellFormed`, `issued` or
    `precondition` goal it cannot prove beside the continuation. -/
syntax "cil_contract_construct" "(" &"snapshots" ":=" term ")"
  term:max term:max term:max "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| cil_contract_construct (snapshots := $snap)
        $holds $constructs $input [$facts:term,*]) => focus do
    evalTactic (← `(tactic|
      cil_contract_construct $holds $constructs $input [$facts,*]))
    let goals ← getGoals
    let mut remaining : List MVarId := []
    let mut continuation? : Option MVarId := none
    for g in goals do
      -- An obligation taken for the continuation is overwritten by it and never shown.
      if [`wellFormed, `issued, `precondition].contains (← g.getTag).getRoot then
        remaining := remaining ++ [g]
      else
        continuation? := some g
    if let some cont := continuation? then
      let idx := firstUnusedSuffix (← cont.withContext getLCtx)
        #["temporary", "allocated", "constructed", "constructedOut",
          "storage", "constructedCall", "kept"]
      let tempId := mkIdent (suffixedName idx "temporary")
      let allocId := mkIdent (suffixedName idx "allocated")
      let finalId := mkIdent (suffixedName idx "constructed")
      let outId := mkIdent (suffixedName idx "constructedOut")
      let storageId := mkIdent (suffixedName idx "storage")
      let callId := mkIdent (suffixedName idx "constructedCall")
      let keptId := mkIdent (suffixedName idx "kept")
      let rem ← Tactic.run cont do
        let (initIdx, initMem?) ← withMainContext do
          return ((← getLCtx).numIndices, goalExecMemory? (← instantiateMVars (← getMainTarget)))
        evalTactic (← `(tactic| (
          intro $tempId $allocId $finalId $outId $storageId $callId $keptId
          try dsimp only [Nat.reduceAdd, Prod.fst, Prod.snd])))
        carryFactsAcrossConstruct (some snap)
        exposeWalkTailNames initIdx initMem? none
      setGoals (remaining ++ rem)
    else
      setGoals remaining

end CIL.Safety
