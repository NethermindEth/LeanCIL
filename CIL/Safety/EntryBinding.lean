import CIL.Safety.LoopAutomation
import CIL.Safety.FrameProgress
import CIL.Safety.FrameStaticWorld
import CIL.Safety.NumericLocals
import CIL.Safety.LoopFrames
import CIL.Safety.UnknownHomes
import CIL.Safety.FrameMemoryBelow
import CIL.Safety.FrameSetupLemmas
import CIL.Safety.StructHomes
import CIL.MethodIdentity
import CIL.TermAccess
import Lean.Elab.Command

/-!
# Checked frame-entry binding

Proof-local `bind_entry` command deriving parameterized entry frames, memories and local homes
from extracted methods. Generated equations are checked by the kernel; no frame layout or slot
position is assumed. Re-exported by `CIL` so non-loop contract proofs can bind allocating frames
without importing the opt-in loop cutpoint scaffold (`CIL.Safety.LoopScaffold`).
-/

namespace CIL.Safety
open Lean Elab Command

/-- A successful checked entry's projections describe exactly the returned frame and memory. -/
theorem entry_result_checked (result : ExecutionResult (Frame × Memory))
    (success : result.toOption.isSome = true) : result = .ok (result.toOption.get success) := by
  cases result with
  | error fault => cases success
  | ok pair => rfl
#print axioms entry_result_checked

/-- Existing frame-validity premises justify symbolic entry without evaluating caller storage. -/
theorem enterFrame_isSome (body : CIL.Method) (args : List Value) (memory : Memory)
    (wellFormed : memory.WellFormed) (valid : ValuesValid memory args)
    (fits : FrameSetupFits body args) : (enterFrame body args memory).toOption.isSome = true := by
  obtain ⟨frame, entered, checked⟩ := enterFrame_succeeds body args memory wellFormed valid fits
  rw [checked]
  rfl
#print axioms enterFrame_isSome

/-- A null object local is a slot holding null; it allocates nothing and keeps memory. -/
theorem makeLocal_object_null (activation : Nat) (memory : Memory) :
    makeLocal activation .object .nullRef memory = .ok (.object (some .null), [], memory) := rfl
#print axioms makeLocal_object_null

/-- A null managed-reference local is a root slot holding null; it allocates nothing and keeps
    memory. -/
theorem makeLocal_reference_null (activation : Nat) (memory : Memory) :
    makeLocal activation .reference .nullRef memory = .ok (.root (some .null), [], memory) := rfl
#print axioms makeLocal_reference_null

/-- A default span local is a slot holding the null span; it allocates nothing and keeps memory.
    Its width conditions are literal comparisons, which `Nat.reduceLT` discharges. -/
theorem makeLocal_span_null (activation width : Nat) (writable : Bool) (memory : Memory)
    (positive : 0 < width) (bounded : width < 2 ^ 64) :
    makeLocal activation (.span width writable) .nullRef memory =
      .ok (.span width writable (some ⟨.null, 0, width, writable⟩), [], memory) := by
  simp [makeLocal, positive, bounded]
#print axioms makeLocal_span_null

/-- A default array local is a slot holding the null array; it allocates nothing and keeps
    memory. Its element width conditions are literal comparisons once the element's width
    unfolds, which `Nat.reduceLT` decides. -/
theorem makeLocal_array_null (activation : Nat) (element : CIL.ArrayElement) (memory : Memory) :
    makeLocal activation (.array element) .nullRef memory =
      if 0 < element.width then
        if element.width < 2 ^ 64 then .ok (.array element (some ⟨.null, 0, element⟩), [], memory)
        else .error .invalidState
      else .error .invalidState := by
  by_cases positive : 0 < element.width <;> by_cases bounded : element.width < 2 ^ 64 <;>
    simp [makeLocal, positive, bounded]
#print axioms makeLocal_array_null

/-- An array local without an initial value is a slot holding no array; it allocates nothing
    and keeps memory. -/
theorem makeLocal_array_unmodeled (activation : Nat) (element : CIL.ArrayElement)
    (memory : Memory) :
    makeLocal activation (.array element) .unmodeled memory =
      .ok (.array element none, [], memory) := rfl
#print axioms makeLocal_array_unmodeled

/-- An empty parameter-home list allocates nothing and keeps memory. -/
theorem makeParameterHomes_nil (activation : Nat) (args : List Value) (m : Memory) :
    makeParameterHomes activation [] args m = .ok ([], [], m) := rfl
#print axioms makeParameterHomes_nil

/-- Allocating a byte-backed parameter home and storing a scalar argument is identical to
    `makeLocal` initialized with that scalar. -/
theorem makeParameterHome_eq_makeLocal (activation : Nat) (kind : CIL.LocalKind)
    (scalar : CIL.Value) (m : Memory)
    (notReference : kind ≠ .reference)
    (notSpan : ∀ width writable, kind ≠ .span width writable)
    (notArray : ∀ element, kind ≠ .array element)
    (notPointer : ∀ signature, kind ≠ .methodPointer signature)
    (notTable : ∀ signature, kind ≠ .methodTable signature)
    (notObject : kind ≠ .object)
    (notStruct : ∀ size spans, kind ≠ .structWithSpans size spans)
    (initialized : scalar ≠ .unmodeled) :
    (do
      let (slot, owned, memory) ← makeLocal activation kind .unmodeled m
      let (slot, memory) ← storeLocal memory slot (.scalar scalar)
      return (slot, owned, memory)) = makeLocal activation kind scalar m := by
  cases kind with
  | reference => exact (notReference rfl).elim
  | span width writable => exact (notSpan width writable rfl).elim
  | array element => exact (notArray element rfl).elim
  | methodPointer signature => exact (notPointer signature rfl).elim
  | methodTable signature => exact (notTable signature rfl).elim
  | object => exact (notObject rfl).elim
  | structWithSpans size spans => exact (notStruct size spans rfl).elim
  | _ =>
    simp only [makeLocal, ite_true, initialized, ite_false, Bind.bind, Except.bind, Pure.pure,
      Except.pure]
    cases allocateHome m activation (localWidth _) (localAlignment _) with
    | error _ => rfl
    | ok pair => rfl
#print axioms makeParameterHome_eq_makeLocal

/-- One byte-backed scalar parameter home in `makeParameterHomes` reduces via a `makeLocal`
    equation without unfolding allocation. -/
theorem makeParameterHomes_cons_of_makeLocal {activation : Nat} (paramIndex : Nat)
    {kind : CIL.LocalKind} {rest : List (Nat × CIL.LocalKind)} {args : List Value}
    {scalar : CIL.Value} {m allocated : Memory} {reference : Reference}
    (argAt : args[paramIndex]? = some (.scalar scalar))
    (notReference : kind ≠ .reference)
    (notSpan : ∀ width writable, kind ≠ .span width writable)
    (notArray : ∀ element, kind ≠ .array element)
    (notPointer : ∀ signature, kind ≠ .methodPointer signature)
    (notTable : ∀ signature, kind ≠ .methodTable signature)
    (notObject : kind ≠ .object)
    (notStruct : ∀ size spans, kind ≠ .structWithSpans size spans)
    (initialized : scalar ≠ .unmodeled)
    (made : makeLocal activation kind scalar m =
      .ok (.bytes kind reference, [reference.allocation], allocated)) :
    makeParameterHomes activation ((paramIndex, kind) :: rest) args m =
      (do
        let (homes, other, memory) ← makeParameterHomes activation rest args allocated
        return ((paramIndex, .bytes kind reference) :: homes,
          reference.allocation :: other, memory)) := by
  have stepEq := makeParameterHome_eq_makeLocal activation kind scalar m
    notReference notSpan notArray notPointer notTable notObject notStruct initialized
  rw [made] at stepEq
  simp only [makeParameterHomes, argAt, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases hAlloc : makeLocal activation kind .unmodeled m with
  | error fault =>
    simp [hAlloc, Bind.bind, Except.bind] at stepEq
  | ok allocTriple =>
    obtain ⟨slot1, owned1, mid⟩ := allocTriple
    cases hStore : storeLocal mid slot1 (.scalar scalar) with
    | error fault =>
      simp [hAlloc, hStore, Bind.bind, Except.bind] at stepEq
    | ok storedPair =>
      obtain ⟨slot2, after⟩ := storedPair
      simp only [hAlloc, hStore, Bind.bind, Except.bind, Pure.pure, Except.pure] at stepEq
      cases stepEq
      simp [hStore]
#print axioms makeParameterHomes_cons_of_makeLocal

/-- A store into a slot without backing storage keeps memory. -/
theorem storeLocal_memory_of_unallocated {memory after : Memory} {slot stored : LocalSlot}
    {value : Value} (notBytes : ∀ kind reference, slot ≠ .bytes kind reference)
    (notStruct : ∀ size spans home, slot ≠ .structWithSpans size spans home)
    (result : storeLocal memory slot value = .ok (stored, after)) : after = memory := by
  cases slot
  case bytes kind reference => exact absurd rfl (notBytes kind reference)
  case structWithSpans size spans home => exact absurd rfl (notStruct size spans home)
  all_goals
    unfold storeLocal at result
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at result
    repeat' (first | contradiction | split at result)
    all_goals (cases result; simp_all)
#print axioms storeLocal_memory_of_unallocated

/-- A parameter home that `makeLocal` creates without allocating, and whose store keeps memory,
    leaves the homes after it to start from the same memory, so a later byte-backed home's
    `makeLocal` equation still applies. -/
theorem makeParameterHomes_cons_unallocated {activation : Nat} (paramIndex : Nat)
    {kind : CIL.LocalKind} {rest : List (Nat × CIL.LocalKind)} {args : List Value}
    {value : Value} {m : Memory} {empty : LocalSlot}
    (argAt : args[paramIndex]? = some value)
    (made : makeLocal activation kind .unmodeled m = .ok (empty, [], m))
    (kept : ∀ {slot after}, storeLocal m empty value = .ok (slot, after) → after = m) :
    makeParameterHomes activation ((paramIndex, kind) :: rest) args m =
      (do
        let (slot, _) ← storeLocal m empty value
        let (homes, other, memory) ← makeParameterHomes activation rest args m
        return ((paramIndex, slot) :: homes, other, memory)) := by
  conv => lhs; unfold makeParameterHomes
  cases stored : storeLocal m empty value with
  | error fault => simp [argAt, made, stored, Bind.bind, Except.bind]
  | ok pair =>
    obtain ⟨slot, after⟩ := pair
    obtain rfl := kept stored
    simp [argAt, made, stored, Bind.bind, Except.bind, Pure.pure, Except.pure]
#print axioms makeParameterHomes_cons_unallocated

/-- Frame setup through one more local home keeps the caller's memory below its watermark and
    does not lower that watermark. -/
theorem MemoryBelow.makeLocal_after {memory current allocated : Memory} {activation : Nat}
    {kind : CIL.LocalKind} {initial : CIL.Value} {slot : LocalSlot} {owned : List AllocationId}
    (below : MemoryBelow memory.nextIdentity memory current ∧
      memory.nextIdentity ≤ current.nextIdentity)
    (made : makeLocal activation kind initial current = .ok (slot, owned, allocated)) :
    MemoryBelow memory.nextIdentity memory allocated ∧
      memory.nextIdentity ≤ allocated.nextIdentity :=
  let setup := makeLocal_setup _ _ _ _ _ _ _ made
  ⟨below.1.trans (setup.below.weaken below.2), Nat.le_trans below.2 setup.fresh.1.next⟩
#print axioms MemoryBelow.makeLocal_after

/-- A reference formed in well-formed memory forms in any memory that keeps everything below that
    memory's watermark. -/
theorem form_of_below {before after : Memory} {reference : Reference}
    (valid : form before reference = .ok reference) (wellFormed : before.WellFormed)
    (kept : MemoryBelow before.nextIdentity before after) : form after reference = .ok reference :=
  (kept.form reference (wellFormed.form_bound valid)).trans valid
#print axioms form_of_below

/-- A reference that forms is stored in a root as itself. -/
theorem formValue_of_form {memory : Memory} {reference : Reference}
    (formed : form memory reference = .ok reference) :
    formValue memory (.address reference) = .ok (.reference (.address reference)) := by
  simp [formValue, checkedAt, formed, Except.mapError, Bind.bind, Except.bind, Pure.pure,
    Except.pure]
#print axioms formValue_of_form

/-- Derive parameterized frames, memory and local homes from checked allocation; an
    allocating entry also proves `wellFormed`, `writableHomes`, `completeHomes` (when every slot
    is a byte home), and the `LoopFrame` of all its homes for every footprint, and
    `name.checked` yields its home references and entered memory with their `name.Checked`
    evidence, whose facts are selected by field.
    Entry must reduce to success or have an explicit proof; no failure receives a default.
    The frame, slot facts and a normalized entry's result and memory unfold in the loop
    tactics in this scope. A docstring before the command documents `name.checked`. -/
syntax (docComment)? "bind_entry " ident bracketedBinder* " := " term:max
  " with " term:max " from " term:max (" using " term:max)? (" allocating " term:max)?
  (" simplifying " "[" term,* "]")? : command

/-- Whether `value` is a concrete `CIL.Method.mk` literal whose `code` list has at most `limit`
    explicit `List.cons` elements. Small literals unfold cheaply in `simp`; larger or computed
    code lists use field projections so `simp` never traverses `body.code`. -/
private def isShortMethodLiteral (value : Expr) (limit : Nat := 64) : Bool :=
  let (fn, args) := value.consumeMData.getAppFnArgs
  if fn != ``CIL.Method.mk || args.size < 2 then false
  else
    let rec count (list : Expr) : Nat → Bool
      | 0 => (list.consumeMData.getAppFnArgs).1 == ``List.nil
      | remaining + 1 =>
        match list.consumeMData.getAppFnArgs with
        | (``List.nil, _) => true
        | (``List.cons, #[_, _, tail]) => count tail remaining
        | _ => false
    count args[1]! limit

/-- Rewrites for the four `CIL.Method` fields that `enterFrame` reads (`opaqueVectorLocals`,
    `localKinds`, `locals`, `parameterHomes`), avoiding unfolding a large method body's `code`
    list inside `simp` (which would exceed default `maxRecDepth` on ~740-instruction methods).
    Small concrete method literals unfold directly as before to avoid per-field elaboration
    overhead. -/
private def bodyDefinitions (body : Term) : CommandElabM (Array Term) := do
  unless body.raw.isIdent do return #[]
  let mut name ← liftCoreM <| realizeGlobalConstNoOverload body
  let mut terms : Array Term := #[body]
  repeat
    match (← getEnv).find? name with
    | some (.defnInfo info) =>
      match info.value with
      | .const next _ =>
        terms := terms.push ⟨(mkCIdent next).raw⟩
        name := next
      | _ => break
    | _ => break
  let env ← getEnv
  -- Prefer kernel-checked field theorems already emitted by `cil_decoded_method` when present.
  let suffixNames := #["opaqueVectorLocals", "localKinds", "locals", "parameterHomes"]
  let generated := suffixNames.map fun suffix =>
    Lean.Name.str name.getPrefix (name.getString! ++ "_" ++ suffix)
  if generated.all env.contains then
    let aliases := terms.pop
    return aliases ++ generated.map fun thm => ⟨(mkCIdent thm).raw⟩
  -- For large or computed concrete `CIL.Method` definitions without generated field theorems,
  -- project the four fields via `whnf` so `simp` rewrites each projection without traversing
  -- `body.code`.
  if let some (.defnInfo info) := env.find? name then
    if info.levelParams.isEmpty && info.type == mkConst ``CIL.Method &&
        !isShortMethodLiteral info.value then
      let bodyExpr := mkConst name
      let fields := #[
        ``CIL.Method.opaqueVectorLocals,
        ``CIL.Method.localKinds,
        ``CIL.Method.locals,
        ``CIL.Method.parameterHomes]
      let eqs? : Option (Array Term) ← liftTermElabM do
        let mut eqs : Array Term := #[]
        for field in fields do
          let proj := mkApp (mkConst field) bodyExpr
          let val ← Meta.whnf proj
          if val.isAppOf field then return none
          let valTerm ← PrettyPrinter.delab val
          let fieldId := mkCIdent field
          let nameId : Term := ⟨(mkCIdent name).raw⟩
          eqs := eqs.push (← `(show $fieldId $nameId = $valTerm from rfl))
        return some eqs
      if let some eqs := eqs? then
        return terms.pop ++ eqs
  return terms

/-- Normalize frame setup with explicit storage facts, retaining checked allocation semantics;
    `definitions` unfold the method body. -/
private def entrySimplifier {m : Type → Type} [Monad m] [MonadQuotation m]
    (definitions facts : Array (TSyntax `term)) : m (TSyntax `tactic) := do
  let facts := definitions ++ facts
  `(tactic| (simp [enterFrame, makeSelectedLocals, makeLocals,
    makeParameterHomes, makeLocal, storeLocal, Value.hasUnspecified,
    checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure,
    $[$facts:term],*]; try rfl))

/-- Rewrite each allocated local and byte-backed parameter home by its equation before
    `makeLocal` is unfolded, then normalize the rest of frame setup; an unmatched equation leaves
    allocation unresolved. Object and span locals reduce first, so a later home's equation meets
    the memory it was stated over. -/
private def allocationSimplifier {m : Type → Type} [Monad m] [MonadQuotation m]
    (definitions facts made : Array (TSyntax `term)) : m (TSyntax `tactic) := do
  let unfolded := definitions ++ facts ++ made
  let normalizer ← entrySimplifier definitions (facts ++ made)
  `(tactic| ((simp only [enterFrame, makeSelectedLocals, makeLocals, makeParameterHomes_nil,
    List.isEmpty, ite_true, makeLocal_object_null, makeLocal_reference_null, makeLocal_span_null,
    makeLocal_array_null, makeLocal_array_unmodeled, CIL.ArrayElement.width,
    Nat.reduceLT, Nat.reducePow, Bind.bind, Except.bind, Pure.pure, Except.pure,
    $[$unfolded:term],*]) <;> $normalizer:tactic))

/-- A local slot's generated facts: its index and slot, typed load and store facts for span, root
    and object slots, the address of a byte home, and whether the storage kind mentions binders. -/
private abbrev SlotFacts :=
  Nat × Term × Option Term × Option Term × Option Term × Bool

/-- Read the generated facts for each local of a frame whose local list reduces. -/
private def frameSlots (frame : Expr) : TermElabM (Array SlotFacts) := do
  let mut locals := mkApp (mkConst ``Frame.locals) frame
  let mut homes := #[]
  let mut index := 0
  repeat
    match (← Meta.whnf locals).getAppFnArgs with
    | (``List.cons, #[_, slot, tail]) =>
      let slotValue ← Meta.whnf slot
      let (loaded, stored, address) ← match slotValue.getAppFnArgs with
      | (``LocalSlot.bytes, #[_, address]) =>
        pure (none, none, some (← PrettyPrinter.delab address))
      | (``LocalSlot.span, #[width, writable, _]) =>
        let width ← PrettyPrinter.delab width
        let writable ← PrettyPrinter.delab writable
        pure (some (← `(loadLocal_span (width := $width) (writable := $writable))),
          some (← `(storeLocal_span (width := $width) (writable := $writable))), none)
      | (``LocalSlot.root, _) =>
        pure (some (← `(loadLocal_root)), some (← `(storeLocal_root)), none)
      | (``LocalSlot.readOnlyRoot, _) =>
        pure (some (← `(loadLocal_readOnlyRoot)),
          some (← `(storeLocal_readOnlyRoot_readOnly)), none)
      | (``LocalSlot.object, _) =>
        pure (some (← `(loadLocal_object)), some (← `(storeLocal_object)), none)
      | _ => pure (none, none, none)
      let symbolic := match slotValue.getAppFnArgs with
        | (``LocalSlot.span, #[width, writable, _]) => width.hasFVar || writable.hasFVar
        | _ => false
      homes := homes.push (index, ← PrettyPrinter.delab slot, loaded, stored, address, symbolic)
      locals := tail
      index := index + 1
    | _ => break
  return homes

/-- Emit `homeN` for byte homes when `addresses` holds, and `slotN`, `loadN` and `storeN` for
    span, root and object slots. Stepping needs no `loadN` or `storeN`: they instantiate
    `cil_checked` lemmas. -/
private def emitSlots (name : Ident)
    (binders : TSyntaxArray ``Lean.Parser.Term.bracketedBinder)
    (slots : Array SlotFacts) (addresses : Bool) : CommandElabM Unit := do
  for (index, slot, loaded, stored, address, symbolic) in slots do
    if let some address := address then
      if addresses then
        let home := mkIdent (name.getId ++ Name.mkSimple s!"home{index}")
        elabCommand (← `(abbrev $home $binders* : Reference := $address))
    if let (some loaded, some stored) := (loaded, stored) then
      let slotName := mkIdent (name.getId ++ Name.mkSimple s!"slot{index}")
      elabCommand (← `(abbrev $slotName $binders* : LocalSlot := $slot))
      let loadedName := mkIdent (name.getId ++ Name.mkSimple s!"load{index}")
      let storedName := mkIdent (name.getId ++ Name.mkSimple s!"store{index}")
      let factBinders := if symbolic then binders else #[]
      elabCommand (← `(abbrev $loadedName $factBinders* := $loaded))
      elabCommand (← `(abbrev $storedName $factBinders* := $stored))

/-- A home that frame entry allocates: its slot index, kind, initializer and parameter index.
    A byte-backed home may know its `(number, result, fitsProof)`.
    A struct local's home has its `(size, spans, zero)`; `zero` holds when it starts zeroed. -/
private structure AllocatedLocal where
  index : Nat
  kind : Term
  value : Term
  paramIndex : Option Nat
  known : Option (Term × Term × Term)
  structHome : Option (Term × Term × Bool)

/-- The kinds `makeLocal` creates without allocating memory. -/
private def unallocatedKinds : List Name :=
  [``CIL.LocalKind.span, ``CIL.LocalKind.reference, ``CIL.LocalKind.array,
    ``CIL.LocalKind.methodPointer, ``CIL.LocalKind.methodTable, ``CIL.LocalKind.object]

/-- Determine a byte-backed home's known `(number, result, fitsProof)`, using `facts` when
    symbolic lengths or byte bounds do not reduce by `whnf`. -/
private def resolveKnownHome (kind value : Expr) (facts : Array Term) :
    TermElabM (Option (Term × Term × Term)) := do
  let kindTerm ← PrettyPrinter.delab kind
  let valueTerm ← PrettyPrinter.delab value
  let storage ← Meta.whnf kind
  let result ← if storage.isAppOf ``CIL.LocalKind.narrow then
      `(localResult $kindTerm $valueTerm) else pure valueTerm
  -- Keep symbolic aggregate byte encodings (such as `numberBytes v.toNat 32`) opaque rather than
  -- reducing `localNumber` or `byteNumber` in `whnf`. Concrete literals fall through to `rfl`.
  if let (``CIL.LocalKind.aggregate, #[_]) := storage.getAppFnArgs then
    let scalar ← Meta.whnf value
    if let (``CIL.Value.aggregate, #[bytes]) := scalar.getAppFnArgs then
      if bytes.hasFVar || (bytes.find? (·.isConstOf ``CIL.Safety.numberBytes)).isSome then
        let bytesTerm ← PrettyPrinter.delab bytes
        let numberTerm ← `(byteNumber $bytesTerm)
        let fitsProof ← `(by
          change localNumber $kindTerm (CIL.Value.aggregate $bytesTerm) = .ok $numberTerm
          simp only [localNumber, CIL.Value.hasUnspecified, Bool.false_eq_true, ite_false,
            numberBytes_length, $[$facts:term],*]
          first | rfl | (simp only [ite_true]) | decide)
        let saved ← saveState
        let ok ← try
            let _ ← Term.withoutErrToSorry <|
              Term.elabTermEnsuringType fitsProof
                (← Term.elabType (← `(localNumber $kindTerm $valueTerm = .ok $numberTerm)))
            Term.synthesizeSyntheticMVarsNoPostponing
            pure true
          catch _ => pure false
        saved.restore
        if ok then return some (numberTerm, result, fitsProof)
        return none
  let outcome ← Meta.whnf (mkApp2 (mkConst ``localNumber) kind value)
  match outcome.getAppFnArgs with
  | (``Except.ok, #[_, _, number]) =>
    let compact ← if number.hasFVar then pure number else Meta.reduce number
    return some (← PrettyPrinter.delab compact, result, ← `(rfl))
  | _ =>
    let scalar ← Meta.whnf value
    let candidate? : Option Term ← match storage.getAppFnArgs, scalar.getAppFnArgs with
      | (``CIL.LocalKind.aggregate, #[_]), (``CIL.Value.aggregate, #[bytes]) =>
        let bytesTerm ← PrettyPrinter.delab bytes
        pure (some (← `(byteNumber $bytesTerm)))
      | (``CIL.LocalKind.byte, #[]), (``CIL.Value.i32, #[bits]) =>
        let bitsTerm ← PrettyPrinter.delab bits
        pure (some (← `(($bitsTerm).toNat)))
      | _, _ => pure none
    let some numberTerm := candidate? | return none
    let fitsProof ←
      `(by simp [localNumber, CIL.Value.hasUnspecified, $[$facts:term],*]; try decide)
    let saved ← saveState
    let ok ← try
        let _ ← Term.withoutErrToSorry <|
          Term.elabTermEnsuringType fitsProof
            (← Term.elabType (← `(localNumber $kindTerm $valueTerm = .ok $numberTerm)))
        Term.synthesizeSyntheticMVarsNoPostponing
        pure true
      catch _ => pure false
    saved.restore
    if ok then return some (numberTerm, result, fitsProof)
    return none

/-- A parameter home that allocates nothing: its parameter index, its kind, and how many
    allocating homes precede it. -/
private structure UnallocatedHome where
  paramIndex : Nat
  kind : Term
  before : Nat

/-- Find every allocating local and byte-backed parameter home of `body`, retaining an
    initializer only when it fits its kind, and every parameter home that allocates nothing. -/
private def allocatedLocals (body args : Term) (facts : Array Term) :
    TermElabM (Array AllocatedLocal × Array UnallocatedHome) := do
  let kinds ← Term.elabTerm (← `(CIL.Method.localKinds $body)) none
  let values ← Term.elabTerm (← `(CIL.Method.locals $body)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let mut kinds ← instantiateMVars kinds
  let mut values ← instantiateMVars values
  let mut found := #[]
  let mut index := 0
  repeat
    match (← Meta.whnf kinds).getAppFnArgs, (← Meta.whnf values).getAppFnArgs with
    | (``List.cons, #[_, kind, kindTail]), (``List.cons, #[_, value, valueTail]) =>
      let storage ← Meta.whnf kind
      if let (``CIL.LocalKind.structWithSpans, #[size, spans]) := storage.getAppFnArgs then
        let zero ← match (← Meta.whnf value).getAppFnArgs with
          | (``CIL.Value.unmodeled, _) => pure false
          | (``CIL.Value.aggregate, _) => pure true
          | _ => throwError "Local {index} holds span fields without a default or unknown value"
        found := found.push ⟨index, ← PrettyPrinter.delab kind, ← PrettyPrinter.delab value,
          none, none, some (← PrettyPrinter.delab size, ← PrettyPrinter.delab spans, zero)⟩
      else if let some known ← resolveKnownHome kind value facts then
        found := found.push ⟨index, ← PrettyPrinter.delab kind, ← PrettyPrinter.delab value,
          none, some known, none⟩
      else
        unless unallocatedKinds.any storage.isAppOf do
          if (← Meta.whnf value).isConstOf ``CIL.Value.unmodeled then
            found := found.push ⟨index, ← PrettyPrinter.delab kind,
              ← PrettyPrinter.delab value, none, none, none⟩
          else throwError "Local {index} allocates a home without a fitting initializer"
      kinds := kindTail
      values := valueTail
      index := index + 1
    | (``List.nil, _), (``List.nil, _) => break
    | _, _ => throwError "Local kinds and initializers must reduce to lists of equal length"
  let params ← Term.elabTerm (← `(CIL.Method.parameterHomes $body)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let mut params ← instantiateMVars params
  let mut unallocated : Array UnallocatedHome := #[]
  repeat
    match (← Meta.whnf params).getAppFnArgs with
    | (``List.cons, #[_, pair, paramTail]) =>
      let (``Prod.mk, #[_, _, paramIdxExpr, kind]) := (← Meta.whnf pair).getAppFnArgs
        | throwError "Parameter home entry must reduce to an index-kind pair"
      let storage ← Meta.whnf kind
      let some paramIdx ← (Meta.evalNat (← Meta.reduce paramIdxExpr)).run
        | throwError "Parameter home index must reduce to a natural number"
      if unallocatedKinds.any storage.isAppOf then
        unallocated := unallocated.push ⟨paramIdx, ← PrettyPrinter.delab kind, found.size⟩
      else
        let argEntry ← Term.elabTerm (← `(($args : List Value)[$(quote paramIdx)]?)) none
        Term.synthesizeSyntheticMVarsNoPostponing
        let argEntry ← Meta.whnf (← instantiateMVars argEntry)
        let (``Option.some, #[_, argVal]) := argEntry.getAppFnArgs
          | throwError "Parameter home {paramIdx} must index an explicit argument"
        let (``Value.scalar, #[scalar]) := (← Meta.whnf argVal).getAppFnArgs
          | throwError "Byte-backed parameter home {paramIdx} requires a scalar argument"
        if let some known ← resolveKnownHome kind scalar facts then
          found := found.push ⟨index, ← PrettyPrinter.delab kind, ← PrettyPrinter.delab scalar,
            some paramIdx, some known, none⟩
        else if (← Meta.whnf scalar).isConstOf ``CIL.Value.unmodeled then
          found := found.push ⟨index, ← PrettyPrinter.delab kind, ← PrettyPrinter.delab scalar,
            some paramIdx, none, none⟩
        else throwError "Parameter home {paramIdx} allocates a home without a fitting argument"
      params := paramTail
      index := index + 1
    | (``List.nil, _) => break
    | _ => throwError "Parameter homes must reduce to a list"
  return (found, unallocated)

/-- The kind of each slot of the entered frame of `body`: its declared locals, then its parameter
    homes, as `enterFrame` appends them. -/
private def frameKinds (body : Term) : TermElabM (Array Term) := do
  let kinds ← Term.elabTerm
    (← `(CIL.Method.localKinds $body ++ (CIL.Method.parameterHomes $body).map Prod.snd)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let mut cell ← instantiateMVars kinds
  let mut found := #[]
  repeat
    match (← Meta.whnf cell).getAppFnArgs with
    | (``List.cons, #[_, kind, tail]) =>
      found := found.push (← PrettyPrinter.delab (← Meta.whnf kind))
      cell := tail
    | (``List.nil, _) => break
    | _ => throwError "Local and parameter home kinds must reduce to a list"
  return found

/-- Introduce each local home, the memory after it and its allocation equation, passing them
    to `continuation` in that order, three per home. -/
private partial def withAllocatedHomes {α : Type} (memory : Term) (homes : Array AllocatedLocal)
    (position : Nat) (current : Term) (introduced : Array Expr)
    (continuation : Array Expr → Term → TermElabM α) : TermElabM α := do
  if h : position < homes.size then
    let home := homes[position]
    let reference := mkIdent (Name.mkSimple s!"home{home.index}")
    let allocated := mkIdent (Name.mkSimple s!"allocated{home.index}")
    Meta.withLocalDeclD reference.getId (mkConst ``Reference) fun referenceVar =>
    Meta.withLocalDeclD allocated.getId (mkConst ``Memory) fun allocatedVar => do
      let slot ← match home.structHome with
        | some (size, spans, _) => `(LocalSlot.structWithSpans $size $spans $reference)
        | none => `(LocalSlot.bytes $(home.kind) $reference)
      let made ← Term.elabTerm (← `(makeLocal ($memory).nextIdentity $(home.kind) $(home.value)
        $current = Except.ok ($slot, [($reference).allocation], $allocated)))
        (some (mkSort .zero))
      Term.synthesizeSyntheticMVarsNoPostponing
      Meta.withLocalDeclD (Name.mkSimple s!"made{home.index}") (← instantiateMVars made)
        fun madeVar => withAllocatedHomes memory homes (position + 1) allocated
          (introduced ++ #[referenceVar, allocatedVar, madeVar]) continuation
  else continuation introduced current

/-- Add the theorem `name : ∀ context, statement` proved by `proof`, both closed over the
    local `context`; frame setup is normalized once and this proof reused, not re-simplified. -/
private def addClosedTheorem (name : Name) (context : Array Expr) (statement proof : Expr) :
    TermElabM Unit := do
  -- Binder types keep assigned universe metavariables until the abstraction is instantiated.
  let type ← instantiateMVars (← Meta.mkForallFVars context (← instantiateMVars statement))
  let value ← instantiateMVars (← Meta.mkLambdaFVars context (← instantiateMVars proof))
  if type.hasMVar || value.hasMVar then
    throwError "Entry normalization left metavariables in its setup proof"
  addDecl (.thmDecl { name, levelParams := [], type, value })

/-- Introduce the allocated local references alone. -/
private partial def withHomeReferences {α : Type} (homes : List AllocatedLocal)
    (continuation : TermElabM α) : TermElabM α :=
  match homes with
  | [] => continuation
  | home :: rest =>
    Meta.withLocalDeclD (Name.mkSimple s!"home{home.index}") (mkConst ``Reference) fun _ =>
      withHomeReferences rest continuation

/-- The local a `bind_entry` binder or home reference is, or an error showing a term that is
    not a local. -/
private def localOf {m : Type → Type} [Monad m] [MonadError m] (binder : Expr) : m FVarId := do
  let .fvar id := binder | throwError "bind_entry: expected a local, but found{indentExpr binder}"
  return id

/-- The binders among `variables` that `value` mentions, with the binders their types mention,
    as binder syntax and as arguments: a frame takes only what its layout depends on. -/
private def mentionedBinders (variables : Array Expr) (value : Expr) :
    TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinderF) × Array Ident) := do
  let userIds ← variables.mapM localOf
  let mut needed := (collectFVars {} (← instantiateMVars value)).fvarIds.filter userIds.contains
  for binder in userIds.reverse do
    if needed.contains binder then
      let dependencies := (collectFVars {} (← binder.getType)).fvarIds
      needed := needed ++ dependencies.filter userIds.contains
  let selected := userIds.filter needed.contains
  let binders ← selected.mapM fun selection => do
    let declaration ← selection.getDecl
    let type ← PrettyPrinter.delab declaration.type
    `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent declaration.userName) : $type))
  let arguments ← selected.mapM fun selection => do
    return mkIdent (← selection.getDecl).userName
  return (binders, arguments)

/-- Derive an entry whose locals allocate homes in symbolic memory. The frame is
    explicit in opaque home references; the checked theorem yields them existentially with the
    entry's `Checked` structure. -/
private def elabAllocatingEntry (name : Ident)
    (binders : TSyntaxArray ``Lean.Parser.Term.bracketedBinder)
    (body args memory wellFormed : Term) (facts : Array Term)
    (doc : Option (TSyntax ``Lean.Parser.Command.docComment)) : CommandElabM Unit := do
  let indexed (base : String) (index : Nat) := mkIdent (Name.mkSimple s!"{base}{index}")
  let evidenceName (home : AllocatedLocal) :=
    indexed (if home.structHome.isSome then "struct"
      else if home.known.isSome then "numeric" else "storage") home.index
  let storageFact (home : AllocatedLocal) (fact : Term) : CommandElabM Term :=
    if home.known.isSome then `(($fact).storage) else pure fact
  let definitions ← bodyDefinitions body
  let kept := mkIdent `kept
  let setupName := (← getCurrNamespace) ++ name.getId ++ `setup
  let (homes, frameBinders, frameParameters, frameValue, parameters) ←
      liftTermElabM <| Term.elabBinders binders fun variables => do
    let (homes, unallocated) ← allocatedLocals body args facts
    -- A home that allocates nothing must reduce before a later byte-backed parameter home's
    -- `makeLocal` equation can apply.
    let unallocated := unallocated.filter fun home =>
      homes[home.before:].any (·.paramIndex.isSome)
    withAllocatedHomes memory homes 0
        (← `(($memory).enterActivation)) #[] fun introduced final => do
      let references ← (List.range homes.size).toArray.mapM fun position =>
        entryAt "bind_entry" introduced (3 * position)
      let finalValue ← Term.elabTerm final (some (mkConst ``Memory))
      let keptType ← Term.elabTerm (← `(MemoryBelow ($memory).nextIdentity $memory $final))
        (some (mkSort .zero))
      Term.synthesizeSyntheticMVarsNoPostponing
      Meta.withLocalDeclD kept.getId (← instantiateMVars keptType) fun keptVar => do
        -- Caller span validity survives earlier frame allocations; other facts are kept as is.
        let mut transported := #[]
        for fact in facts do
          let candidate ← `(SpanView.validate_below _ $fact $wellFormed $kept)
          let saved ← saveState
          let accepted ← try
              let _ ← Term.withoutErrToSorry <| Term.elabTerm candidate none
              Term.synthesizeSyntheticMVarsNoPostponing
              pure true
            catch _ => pure false
          saved.restore
          if accepted then transported := transported.push candidate
        -- Such a home stores its argument in the memory after the homes before it, so the caller's
        -- facts are also transported there along the `madeN` equations.
        let mut stops : Array Nat := #[]
        for home in unallocated do
          unless stops.contains home.before do stops := stops.push home.before
        for before in stops do
          let mut below ← `((⟨($memory).enterActivation_setup.below, Nat.le_succ _⟩ :
            MemoryBelow ($memory).nextIdentity $memory ($memory).enterActivation ∧
              ($memory).nextIdentity ≤ ($memory).enterActivation.nextIdentity))
          for home in homes[:before] do
            below ← `(MemoryBelow.makeLocal_after $below $(indexed "made" home.index))
          for fact in facts do
            for candidate in #[← `(SpanView.validate_below _ $fact $wellFormed ($below).1),
                ← `(formValue_of_form (form_of_below $fact $wellFormed ($below).1))] do
              let saved ← saveState
              let accepted ← try
                  let _ ← Term.withoutErrToSorry <| Term.elabTerm candidate none
                  Term.synthesizeSyntheticMVarsNoPostponing
                  pure true
                catch _ => pure false
              saved.restore
              if accepted then transported := transported.push candidate
        let mut made : Array Term := #[]
        unless unallocated.isEmpty do made := made.push (← `(formValue_null))
        for home in unallocated do
          made := made.push (← `(makeParameterHomes_cons_unallocated $(quote home.paramIndex)
            (kind := $(home.kind)) (args := $args) rfl rfl
            fun stored => storeLocal_memory_of_unallocated (by intro _ _ e; cases e)
              (by intro _ _ _ e; cases e) stored))
        for home in homes do
          let madeId := indexed "made" home.index
          match home.paramIndex with
          | none => made := made.push madeId
          | some paramIdx =>
            made := made.push (← `(makeParameterHomes_cons_of_makeLocal $(quote paramIdx)
              (args := $args) (by rfl) (by decide) (by intro _ _ e; cases e)
              (by intro _ e; cases e) (by intro _ e; cases e) (by intro _ e; cases e)
              (by decide) (by intro _ _ e; cases e) (by intro e; cases e) $madeId))
        let normalizer ← allocationSimplifier definitions (facts ++ transported) made
        let outcome ← Term.elabTermEnsuringType (← `(enterFrame $body $args $memory)) none
        Term.synthesizeSyntheticMVarsNoPostponing
        let pair ← Meta.mkFreshExprMVar (← Term.elabTerm (← `(Frame × Memory)) none)
        let success ← Meta.mkAppOptM ``Except.ok
          #[some (mkConst ``ExecutionFault), some (← Meta.inferType pair), some pair]
        let equality ← Meta.mkFreshExprMVar (← Meta.mkEq (← instantiateMVars outcome) success)
        let .mvar equalityGoal := equality
          | throwError "bind_entry: expected a metavariable, but found{indentExpr equality}"
        let remaining ← Tactic.run equalityGoal (Tactic.evalTactic normalizer)
        unless remaining.isEmpty do
          throwError "Entry facts do not establish a successful allocation"
        let pair ← instantiateMVars pair
        let (``Prod.mk, #[_, _, frame, entered]) := pair.getAppFnArgs
          | throwError "Entry facts leave the allocated frame unresolved"
        if frame.hasMVar then throwError "Entry facts leave the allocated frame unresolved"
        unless ← Meta.isDefEq entered (← instantiateMVars finalValue) do
          throwError "Frame entry allocates storage other than its local homes"
        let homeIds ← references.mapM localOf
        let userIds ← variables.mapM localOf
        let mentioned := (collectFVars {} frame).fvarIds
        for fvar in mentioned do
          unless homeIds.contains fvar || userIds.contains fvar do
            throwError "The entered frame depends on intermediate allocation state"
        let (frameBinders, frameParameters) ← mentionedBinders variables frame
        addClosedTheorem setupName (variables ++ introduced.push keptVar)
          (← equalityGoal.getType) equality
        let parameters ← userIds.mapM fun binder => do
          return mkIdent (← binder.getDecl).userName
        return (homes, frameBinders, frameParameters, ← PrettyPrinter.delab frame, parameters)
  let frameName := mkIdent (name.getId ++ `frame)
  let homeNames := homes.map fun home => indexed "home" home.index
  let homeBinders ← homeNames.mapM fun home =>
    `(Lean.Parser.Term.bracketedBinderF| ($home : Reference))
  let allBinders : TSyntaxArray ``Lean.Parser.Term.bracketedBinder :=
    (frameBinders ++ homeBinders).map (⟨·.raw⟩)
  elabCommand (← `(def $frameName $allBinders* : Frame := $frameValue))
  elabCommand (← `(attribute [local cil_loop_unfold] $frameName))
  let frameApplied ← `($frameName $(frameParameters ++ homeNames)*)
  let entered := mkIdent `entered
  let initialMemory ← `(($memory).enterActivation)
  let final : Term := match homes.back? with
    | some home => indexed "allocated" home.index
    | none => initialMemory
  -- The frame facts follow the frame's local indices: every slot, a home or not, in order.
  let (slots, kinds) ← liftTermElabM <| Term.elabBinders binders fun _ =>
    withHomeReferences homes.toList do
      return (← frameSlots (← Term.elabTerm frameApplied (some (mkConst ``Frame))),
        ← frameKinds body)
  unless slots.size == kinds.size do
    throwError "The entered frame has {slots.size} locals but {kinds.size} local kinds"
  let homeAt (index : Nat) := homes.zipIdx.find? (·.1.index == index)
  let mut slotTerms : Array Term := #[]
  let mut remembered : Array Term := #[]
  for (slot, index) in slots.zipIdx do
    match homeAt index with
    | some (home, _) =>
      slotTerms := slotTerms.push (← match home.structHome with
        | some (size, spans, _) => `(LocalSlot.structWithSpans $size $spans
            $(indexed "home" home.index))
        | none => `(LocalSlot.bytes $(home.kind) $(indexed "home" home.index)))
      remembered := remembered.push (← match home.known with
        | some (_, result, _) => `(some $result)
        | none => `(none))
    | none =>
      slotTerms := slotTerms.push slot.2.1
      remembered := remembered.push (← `(none))
  let allByteHomes := homes.size == slots.size && homes.all (·.structHome.isNone)
  -- The evidence is a structure, so a proof selects a fact by name whatever else it holds.
  let evidence := mkIdent (name.getId ++ `Checked)
  let mut fieldNames : Array Ident := #[mkIdent `setup]
  let mut fieldTypes : Array Term :=
    #[← `(enterFrame $body $args $memory = .ok ($frameApplied, $entered))]
  for home in homes do
    fieldNames := fieldNames.push (evidenceName home)
    fieldTypes := fieldTypes.push (← match home.structHome, home.known with
      | some (size, spans, zero), _ => `(StructEntryHome $memory $entered ($memory).nextIdentity
          $size $spans $(quote zero) $(indexed "home" home.index))
      | none, some (number, _, _) => `(NumericEntryHome $memory $entered $(home.kind)
          $number $(indexed "home" home.index))
      | none, none => `(EntryHome $memory $entered $(home.kind) $(indexed "home" home.index)))
  -- Each struct home's allocation is apart from every byte home's, as a span field store needs.
  let byteHomes := homes.zipIdx.filter (·.1.structHome.isNone)
  let apartHomes := if byteHomes.isEmpty then #[] else homes.zipIdx.filter (·.1.structHome.isSome)
  for (home, _) in apartHomes do
    fieldNames := fieldNames.push (indexed "apart" home.index)
    let separate ← byteHomes.mapM fun (byte, _) =>
      `(($(indexed "home" byte.index)).allocation ≠ ($(indexed "home" home.index)).allocation)
    let mut conjunction := separate.back!
    for conjunct in separate.pop.reverse do
      conjunction ← `($conjunct ∧ $conjunction)
    fieldTypes := fieldTypes.push conjunction
  fieldNames := fieldNames ++ #[mkIdent `entryMemory, mkIdent `frame]
  fieldTypes := fieldTypes ++ #[
    ← `(EntryMemory $memory $entered),
    ← `(∀ footprint : List (Reference × Nat),
      LoopFrame footprint $memory $entered [$kinds,*] [$slotTerms,*]
        (knownLocals [$remembered,*]))]
  let enteredBinder ← `(Lean.Parser.Term.bracketedBinderF| ($entered : Memory))
  let evidenceBinders : TSyntaxArray ``Lean.Parser.Term.bracketedBinder :=
    binders ++ (homeBinders.push enteredBinder).map (⟨·.raw⟩)
  elabCommand (← `(
    /-- What entering the frame establishes for its home references and entered memory.
        It holds the checked `setup` and each numeric home's `numericN`.
        It holds each struct home's `structN` and its `apartN` from the byte homes.
        It holds the `entryMemory` relation.
        It holds the `frame` of all homes for every footprint.
        Derived theorems `wellFormed` and `writableHomes` are added in the same namespace.
        So is `completeHomes`, when every slot is a byte home. -/
    structure $evidence $evidenceBinders* : Prop where
      $[$fieldNames:ident : $fieldTypes:term]*))
  let evidenceFullName := (← getCurrNamespace) ++ evidence.getId
  -- Emit `wellFormed`, `writableHomes`, and `completeHomes` as direct theorems from `entryMemory`
  -- and `frame` instead of extra structure fields so `bind_entry` avoids re-elaborating lists.
  liftTermElabM do
    let env ← getEnv
    if let some entryInfo := env.find? (evidenceFullName ++ `entryMemory) then
      Meta.forallTelescope entryInfo.type fun xs _ => do
        let levels := entryInfo.levelParams.map Level.param
        let entryApp := mkAppN (mkConst (evidenceFullName ++ `entryMemory) levels) xs
        let proof ← Meta.mkAppM ``EntryMemory.wellFormed #[entryApp]
        let type ← Meta.mkForallFVars xs (← Meta.inferType proof)
        let value ← Meta.mkLambdaFVars xs proof
        Lean.addDecl (.thmDecl {
          name := evidenceFullName ++ `wellFormed
          levelParams := entryInfo.levelParams, type, value })
    if let some setupInfo := env.find? (evidenceFullName ++ `setup) then
      Meta.forallTelescope setupInfo.type fun xs setupTarget => do
        if let some (_, lhs, rhs) := setupTarget.consumeMData.eq? then
          if lhs.isAppOfArity ``enterFrame 3 then
            let #[bodyExpr, argsExpr, memExpr] := lhs.getAppArgs | pure ()
            let rhs := rhs.consumeMData
            if rhs.isAppOfArity ``Except.ok 3 then
              let pair := (rhs.getArg! 2).consumeMData
              if pair.isAppOfArity ``Prod.mk 4 then
                let frameExpr := pair.getArg! 2
                let enteredExpr := pair.getArg! 3
                let levels := setupInfo.levelParams.map Level.param
                let setupApp := mkAppN (mkConst (evidenceFullName ++ `setup) levels) xs
                let descType :=
                  mkApp (mkConst ``List [Level.zero]) (mkConst ``CIL.StaticDescriptor)
                Meta.withLocalDeclD `descriptors descType fun descriptors => do
                  let formedType := mkApp (mkConst ``Memory.WellFormed) memExpr
                  Meta.withLocalDeclD `formed formedType fun formed => do
                    let worldType := mkApp2 (mkConst ``StaticWorldValid) descriptors memExpr
                    Meta.withLocalDeclD `world worldType fun world => do
                      let proof := mkAppN (mkConst ``enterFrame_preserves_static_world)
                        #[descriptors, bodyExpr, argsExpr, memExpr, enteredExpr, frameExpr,
                          formed, world, setupApp]
                      let binders := xs ++ #[descriptors, formed, world]
                      let target := mkApp2 (mkConst ``StaticWorldValid) descriptors enteredExpr
                      let type ← Meta.mkForallFVars binders target
                      let value ← Meta.mkLambdaFVars binders proof
                      Lean.addDecl (.thmDecl {
                        name := evidenceFullName ++ `staticWorld
                        levelParams := setupInfo.levelParams, type, value })
    if let some frameInfo := env.find? (evidenceFullName ++ `frame) then
      Meta.forallTelescope frameInfo.type fun allXs _ => do
        -- `frame` takes the structure parameters, `self`, and then `footprint`.
        let xs := allXs.pop
        let levels := frameInfo.levelParams.map Level.param
        let nilFootprint ← Meta.mkAppOptM ``List.nil
          #[some (← Meta.mkAppM ``Prod #[mkConst ``Reference, mkConst ``Nat])]
        let frameApp := mkAppN (mkConst (evidenceFullName ++ `frame) levels) (xs.push nilFootprint)
        let writableProof ← Meta.mkAppM ``LoopFrame.homes #[frameApp]
        let writableType ← Meta.inferType writableProof
        let type ← Meta.mkForallFVars xs writableType
        let value ← Meta.mkLambdaFVars xs writableProof
        Lean.addDecl (.thmDecl {
          name := evidenceFullName ++ `writableHomes
          levelParams := frameInfo.levelParams, type, value })
        if allByteHomes then
          let #[enteredExpr, lowerExpr, kindsExpr, slotsExpr] := writableType.getAppArgs
            | throwError "bind_entry: unexpected WritableHomes type {writableType}"
          let mut pairs : Array (Expr × Expr × Expr × Expr) := #[]
          let mut ks := kindsExpr
          let mut ss := slotsExpr
          repeat
            -- Long list literals elaborate into `have` chunks; reduce them to the next cell.
            ks ← Meta.whnfR ks
            ss ← Meta.whnfR ss
            match ks.getAppFnArgs, ss.getAppFnArgs with
            | (``List.nil, _), (``List.nil, _) => break
            | (``List.cons, #[_, kind, restKinds]), (``List.cons, #[_, slot, restSlots]) =>
              let (``LocalSlot.bytes, #[_, ref]) := slot.consumeMData.getAppFnArgs
                | throwError "bind_entry: expected byte slot, got {slot}"
              pairs := pairs.push (kind, ref, restKinds, restSlots)
              ks := restKinds
              ss := restSlots
            | _, _ => throwError "bind_entry: mismatched kinds and slots"
          let mut completeBody := mkConst ``CompleteWritableHomes.allByteSlots_nil
          for (kind, ref, restKinds, restSlots) in pairs.reverse do
            completeBody := mkAppN (mkConst ``CompleteWritableHomes.allByteSlots_cons)
              #[kind, ref, restKinds, restSlots, completeBody]
          let completeProof := mkAppN (mkConst ``CompleteWritableHomes.mk)
            #[enteredExpr, lowerExpr, kindsExpr, slotsExpr, writableProof, completeBody]
          let completeType ← Meta.mkForallFVars xs (← Meta.inferType completeProof)
          let completeValue ← Meta.mkLambdaFVars xs completeProof
          Lean.addDecl (.thmDecl {
            name := evidenceFullName ++ `completeHomes
            levelParams := frameInfo.levelParams, type := completeType, value := completeValue })
  -- The loop tactics read these fields as they read hypotheses.
  modifyEnv (entryEvidence.addEntry · evidenceFullName)
  let mut statement ← `(@$evidence $(parameters ++ homeNames.push entered)*)
  statement ← `(∃ $entered:ident : Memory, $statement)
  for home in homes.reverse do
    statement ← `(∃ $(indexed "home" home.index):ident : Reference, $statement)
  let mut progress := mkIdent `entryMemory
  let mut steps : Array (TSyntax `tactic) :=
    #[← `(tactic| have $progress:ident := EntryMemory.start $wellFormed)]
  for home in homes do
    let step := indexed "step" home.index
    let allocation ← match home.structHome, home.known with
      | some (size, spans, zero), _ => `(make_struct_entry_local $progress ($memory).nextIdentity
          $size $spans $(home.value) $(quote zero)
          (by first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩) (by decide)
          ($progress).grown)
      | none, some (number, _, fitsProof) => `(make_numeric_entry_local $progress
          ($memory).nextIdentity $(home.kind) $(home.value) $number $fitsProof ($progress).grown)
      | none, none => `(make_unknown_entry_local $progress ($memory).nextIdentity $(home.kind)
          (by decide) (by intro _ _ equal; cases equal) (by intro _ equal; cases equal)
          (by intro _ equal; cases equal) (by intro _ equal; cases equal) (by decide)
          (by intro _ _ equal; cases equal) ($progress).grown)
    steps := steps.push (← `(tactic| obtain ⟨$(indexed "home" home.index):ident,
      $(indexed "allocated" home.index):ident, $(indexed "made" home.index):ident,
      $(evidenceName home):ident, $step:ident⟩ := $allocation))
    let next := indexed "entryMemory" home.index
    steps := steps.push (← `(tactic| have $next:ident := EntryMemory.trans $progress $step))
    progress := next
  steps := steps.push (← `(tactic| have $kept:ident := ($progress).kept))
  let setup := mkIdent `setup
  let mut setupArguments : Array Term := parameters
  for home in homes do
    setupArguments := setupArguments ++ #[indexed "home" home.index,
      indexed "allocated" home.index, indexed "made" home.index]
  steps := steps.push (← `(tactic| have $setup:ident :
    enterFrame $body $args $memory = .ok ($frameApplied, $final) :=
      @$(mkCIdent setupName) $(setupArguments.push kept)*))
  let mut fieldValues : Array Term := #[setup]
  let mut entryHomes : Array Term := #[]
  for (home, position) in homes.zipIdx do
    let mut fact : Term := evidenceName home
    for later in homes.extract (position + 1) homes.size do
      fact ← if home.structHome.isSome then
        `(StructEntryHome.after $fact $(indexed "step" later.index))
      else if home.known.isSome then
        `(NumericEntryHome.after $fact $(indexed "step" later.index))
      else `(EntryHome.after $fact $(indexed "step" later.index))
    entryHomes := entryHomes.push fact
  fieldValues := fieldValues ++ entryHomes
  -- A home allocated later lies at or above the memory every earlier home lies below.
  for (home, position) in apartHomes do
    let mut proofs : Array Term := #[]
    for (byte, bytePosition) in byteHomes do
      if bytePosition < position then
        let mut held ← storageFact byte (evidenceName byte)
        for between in homes.extract (bytePosition + 1) position do
          held ← `(EntryHome.after $held $(indexed "step" between.index))
        proofs := proofs.push (← `(Nat.ne_of_lt (Nat.lt_of_lt_of_le ($held).bounded
          (makeLocal_above $(indexed "made" home.index)))))
      else
        let mut held : Term := evidenceName home
        for between in homes.extract (position + 1) bytePosition do
          held ← `(StructEntryHome.after $held $(indexed "step" between.index))
        proofs := proofs.push (← `(Nat.ne_of_gt (Nat.lt_of_lt_of_le ($held).bounded
          (makeLocal_above $(indexed "made" byte.index)))))
    fieldValues := fieldValues.push (← if proofs.size == 1 then pure proofs[0]!
      else `(⟨$proofs,*⟩))
  -- Each home lies below the next, as `WritableHomes` orders them, from its allocation.
  let mut writableHomes : Term ← `(WritableHomes.nil _)
  let mut snapshots : Term ← `(LocalSnapshots.knownLocals_nil _ _)
  for index in (List.range slots.size).reverse do
    let some (home, position) := homeAt index
      | writableHomes ← `(WritableHomes.skip (by intro _ _ same; cases same) $writableHomes)
        snapshots ← `(LocalSnapshots.skip $snapshots)
    if home.structHome.isSome then
      writableHomes ← `(WritableHomes.skip (by intro _ _ same; cases same) $writableHomes)
      snapshots ← `(LocalSnapshots.skip $snapshots)
      continue
    let fact ← entryAt "bind_entry" entryHomes position
    let storage ← storageFact home fact
    -- The previous byte home bounds this one, and struct homes between them are skipped slots.
    -- Its storage is carried over their allocations to the memory this home is allocated from.
    let prior? := (homes.extract 0 position).zipIdx.reverse.find? (·.1.structHome.isNone)
    let fresh ← match prior? with
      | some (prior, priorPosition) => do
        let mut held ← storageFact prior (evidenceName prior)
        for between in homes.extract (priorPosition + 1) position do
          held ← `(EntryHome.after $held $(indexed "step" between.index))
        `(EntryHome.before_made $held $(indexed "made" home.index))
      | none => `(($fact).fresh)
    writableHomes ← `(WritableHomes.cons $(indexed "home" home.index) $(home.kind)
      $fresh ($storage).writable $writableHomes)
    snapshots ← match home.known with
      | some (_, _, fitsProof) =>
        `(LocalSnapshots.entry (stored := $(home.value)) $fact $fitsProof rfl $snapshots)
      | none => `(LocalSnapshots.skip $snapshots)
  fieldValues := fieldValues.push progress
  fieldValues := fieldValues.push (← `(fun footprint =>
    LoopFrame.ofEntry footprint $progress $writableHomes $snapshots))
  let witnesses : Array Term := homeNames.map (⟨·.raw⟩) ++ #[final,
    ← `({ $[$fieldNames:ident := $fieldValues:term],* })]
  steps := steps.push (← `(tactic| exact ⟨$witnesses,*⟩))
  let checked := mkIdent (name.getId ++ `checked)
  elabCommand (← `($[$doc]? theorem $checked $binders* : $statement := by $steps*))
  elabCommand (← `(#print axioms $checked))
  emitSlots name binders slots false

elab_rules : command
  | `($[$doc:docComment]? bind_entry $name $binders* := $body with $args from $memory
      $[using $witness]? $[allocating $wellFormed]? $[simplifying [$facts,*]]?) => do
    if let some wellFormed := wellFormed then
      if witness.isSome then throwError "Choose a success witness or allocation, not both"
      return ← elabAllocatingEntry name binders body args memory wellFormed
        (facts.map (·.getElems) |>.getD #[]) doc
    if witness.isSome && facts.isSome then
      throwError "Choose a success witness or simplifying facts, not both"
    let normalizer ← entrySimplifier (← bodyDefinitions body) (facts.map (·.getElems) |>.getD #[])
    let (parameters, computed) ← liftTermElabM <| Term.elabBinders binders fun variables => do
      let outcome ← Term.elabTermEnsuringType (← `(enterFrame $body $args $memory)) none
      Term.synthesizeSyntheticMVarsNoPostponing
      let computed ← if facts.isSome then do
        let pair ← Meta.mkFreshExprMVar (← Term.elabTerm (← `(Frame × Memory)) none)
        let success ← Meta.mkAppOptM ``Except.ok
          #[some (mkConst ``ExecutionFault), some (← Meta.inferType pair), some pair]
        let equality ← Meta.mkFreshExprMVar (← Meta.mkEq outcome success)
        let .mvar equalityGoal := equality
          | throwError "bind_entry: expected a metavariable, but found{indentExpr equality}"
        let remaining ← Tactic.run equalityGoal (Tactic.evalTactic normalizer)
        unless remaining.isEmpty do
          throwError "Entry facts do not establish a successful allocation"
        let pair ← instantiateMVars pair
        if pair.hasMVar then throwError "Entry facts leave the allocated frame unresolved"
        let proof ← Meta.mkLambdaFVars variables (← instantiateMVars equality)
        pure (some (← PrettyPrinter.delab pair, proof))
      else pure none
      unless computed.isSome || witness.isSome ||
          (← Meta.whnf (← instantiateMVars outcome)).isAppOf ``Except.ok do
        throwError "Frame entry must reduce to a successful checked allocation"
      let parameters ← variables.mapM fun parameter => do
        return mkIdent (← (← localOf parameter).getDecl).userName
      return (parameters, computed)
    let result := mkIdent (name.getId ++ `result)
    let frame := mkIdent (name.getId ++ `frame)
    let entered := mkIdent (name.getId ++ `memory)
    let equation := mkIdent (name.getId ++ `checked)
    let success ← match witness with
      | some proof => pure proof
      | none => `(by rfl)
    let resultValue ← match computed with
      | some (pair, _) => pure pair
      | none => `(((enterFrame $body $args $memory).toOption).get $success)
    elabCommand (← `(def $result $binders* : Frame × Memory := $resultValue))
    -- A normalized frame takes only the binders its layout mentions.
    let (frameBinders, frameParameters, frameValue) ←
      if witness.isSome && computed.isNone then
        pure (binders, parameters, ← `((@$result $parameters*).1))
      else liftTermElabM <| Term.elabBinders binders fun variables => do
        let value ← Term.elabTerm (← `((@$result $parameters*).1)) (some (mkConst ``Frame))
        let value ← Meta.reduce (← instantiateMVars value)
        let delaborated ← PrettyPrinter.delab value
        if computed.isNone then return (binders, parameters, delaborated)
        let (selected, arguments) ← mentionedBinders variables value
        return (selected.map (⟨·.raw⟩), arguments, delaborated)
    elabCommand (← `(def $frame $frameBinders* : Frame := $frameValue))
    elabCommand (← `(def $entered $binders* : Memory := (@$result $parameters*).2))
    elabCommand (← `(attribute [local cil_loop_unfold] $frame))
    -- Only a normalized pair unfolds to a literal memory; `Option.get` of setup would not.
    if computed.isSome then
      elabCommand (← `(attribute [local cil_loop_unfold] $result $entered))
    let statement ← `(enterFrame $body $args $memory =
      .ok (@$frame $frameParameters*, @$entered $parameters*))
    if let some (_, proof) := computed then
      -- The kernel unfolds the frame and memory definitions to the normalized pair.
      let equationName := (← getCurrNamespace) ++ equation.getId
      liftTermElabM <| Term.elabBinders binders fun variables => do
        let type ← Term.elabType statement
        Term.synthesizeSyntheticMVarsNoPostponing
        addClosedTheorem equationName variables type (proof.beta variables)
      CIL.MethodIdentity.documentBinding doc equation
    else
      elabCommand (← `($[$doc]? theorem $equation $binders* : $statement :=
        entry_result_checked _ $success))
    elabCommand (← `(#print axioms $equation))
    let slots ← liftTermElabM <| Term.elabBinders binders fun _ => do
      frameSlots (← Term.elabTerm (← `(@$frame $frameParameters*)) none)
    emitSlots name binders slots true

end CIL.Safety
