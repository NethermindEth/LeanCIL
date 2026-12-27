import CIL.Safety.HandlerSteps
import CIL.Safety.ValueSteps

/-!
# Steps into and out of finally handlers

`leave` and `endfinally` choose where they continue from the exception clauses of their body.
This file names those choices (`CIL.Method.leaveFinally`, `CIL.Method.finallyHolding` and, for a
raised exception, `CIL.Method.finallyAt`), states the step of each instruction once the choice is
known, and adds the `cil_step` simprocs that make the choice for a closed body, so the stepping
tactics take a `leave` into a finally handler and the `endfinally` that resumes it like any other
instruction. An `endfinally` entered by an exception steps to a `raise` of it.
-/

namespace CIL.Safety

/-- The finally clause a `leave` at `pc` to `target` runs first: the index and handler start of
    the innermost finally whose protected range holds `pc` but not `target`, or `none` when the
    leave reaches `target` directly. -/
def _root_.CIL.Method.leaveFinally (body : CIL.Method) (pc target : Nat) :
    Option (Nat × Nat) :=
  (findClause (fun clause => clause.isFinally && clause.protects pc && !clause.protects target)
    0 body.handlers).map fun (index, clause) => (index, clause.handlerStart)

/-- Whether a `leave` at `pc` to `target` would leave a finally handler, which only `endfinally`
    may end, so the leave is an invalid state. -/
def _root_.CIL.Method.leavesHandler (body : CIL.Method) (pc target : Nat) : Bool :=
  body.handlers.any fun clause => clause.isFinally && clause.handles pc && !clause.handles target

/-- The index of the innermost finally clause whose handler holds `pc`, the clause an
    `endfinally` at `pc` ends. -/
def _root_.CIL.Method.finallyHolding (body : CIL.Method) (pc : Nat) : Option Nat :=
  (findClause (fun clause => clause.isFinally && clause.handles pc) 0 body.handlers).map
    Prod.fst

/-- The finally handler an exception raised at `pc` enters, as its clause's index and handler
    start: the first clause whose protected range holds `pc`, when that clause is a finally.
    A body lists nested clauses first, so it is the innermost. -/
def _root_.CIL.Method.finallyAt (body : CIL.Method) (pc : Nat) : Option (Nat × Nat) :=
  match findClause (fun clause => clause.protects pc) 0 body.handlers with
  | some (index, clause) => if clause.isFinally then some (index, clause.handlerStart) else none
  | none => none

/-- A clause `findClause` returns is one of the clauses it searched, and passes the test. -/
theorem findClause_mem {test : CIL.ExceptionClause → Bool} :
    ∀ {start index : Nat} {clauses : List CIL.ExceptionClause} {clause : CIL.ExceptionClause},
      findClause test start clauses = some (index, clause) → clause ∈ clauses ∧ test clause
  | _, _, [], _, found => by simp [findClause] at found
  | start, index, head :: rest, clause, found => by
    unfold findClause at found
    split at found
    · cases found
      exact ⟨List.mem_cons_self, by assumption⟩
    · obtain ⟨member, passes⟩ := findClause_mem found
      exact ⟨List.mem_cons_of_mem _ member, passes⟩
#print axioms findClause_mem

/-- `leave` steps as `leaveStep` decides, whatever the stack. -/
theorem step_leave_eq (body : CIL.Method) (target pc : Nat) (args : List Value) (frame : Frame)
    (stack : List Value) (memory : Memory) :
    step body (.leave target) pc args frame stack memory =
      leaveStep body pc target frame memory := id rfl
#print axioms step_leave_eq

/-- `endfinally` steps as `endFinallyStep` decides, whatever the stack. -/
theorem step_endfinally_eq (body : CIL.Method) (pc : Nat) (args : List Value) (frame : Frame)
    (stack : List Value) (memory : Memory) :
    step body .endfinally pc args frame stack memory = endFinallyStep body pc frame memory :=
  id rfl
#print axioms step_endfinally_eq

/-- A leave that `leaveFinally` sends to no finally clause continues at `target`. -/
theorem leaveFrom_direct {body : CIL.Method} {pc target : Nat} (frame : Frame) (memory : Memory)
    (direct : body.leaveFinally pc target = none) :
    leaveFrom body pc target frame memory = .next target [] frame memory := by
  unfold CIL.Method.leaveFinally at direct
  unfold leaveFrom
  split
  · rfl
  · rename_i found
    simp [found] at direct
#print axioms leaveFrom_direct

/-- A leave that `leaveFinally` sends to clause `index` enters its handler at `start`, recording
    the leave for the handler's `endfinally`. -/
theorem leaveFrom_finally {body : CIL.Method} {pc target index start : Nat} (frame : Frame)
    (memory : Memory) (entered : body.leaveFinally pc target = some (index, start)) :
    leaveFrom body pc target frame memory =
      .next start [] { frame with resumptions := (index, .leave target) :: frame.resumptions }
        memory := by
  unfold CIL.Method.leaveFinally at entered
  unfold leaveFrom
  split
  · rename_i found
    simp [found] at entered
  · rename_i found
    simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at entered
    obtain ⟨rfl, rfl⟩ := entered
    rfl
#print axioms leaveFrom_finally

/-- A `leave` that leaves no handler and runs no finally clause jumps to `target` with an empty
    stack. -/
theorem step_leave_direct {body : CIL.Method} {target pc : Nat} (args : List Value)
    (frame : Frame) (stack : List Value) (memory : Memory)
    (inside : body.leavesHandler pc target = false)
    (direct : body.leaveFinally pc target = none) :
    step body (.leave target) pc args frame stack memory = .ok (.next target [] frame memory) := by
  rw [step_leave_eq, leaveStep]
  unfold CIL.Method.leavesHandler at inside
  rw [inside, leaveFrom_direct frame memory direct]
  rfl
#print axioms step_leave_direct

/-- A `leave` that leaves no handler first runs the finally handler `leaveFinally` names, with an
    empty stack, recording the leave for its `endfinally`. -/
theorem step_leave_finally {body : CIL.Method} {target pc index start : Nat} (args : List Value)
    (frame : Frame) (stack : List Value) (memory : Memory)
    (inside : body.leavesHandler pc target = false)
    (entered : body.leaveFinally pc target = some (index, start)) :
    step body (.leave target) pc args frame stack memory =
      .ok (.next start []
        { frame with resumptions := (index, .leave target) :: frame.resumptions } memory) := by
  rw [step_leave_eq, leaveStep]
  unfold CIL.Method.leavesHandler at inside
  rw [inside, leaveFrom_finally frame memory entered]
  rfl
#print axioms step_leave_finally

/-- `endfinally` in the handler of clause `index`, entered by a `leave`, ends it and continues
    the leave, which `leaveFinally` sends to `target` directly. -/
theorem step_endfinally_direct {body : CIL.Method} {pc index target : Nat} (args : List Value)
    (activation : Nat) (locals : List LocalSlot) (owned : List AllocationId) (stackBytes : Nat)
    (rest : List (Nat × Resumption)) (stack : List Value) (memory : Memory)
    (holding : body.finallyHolding pc = some index)
    (direct : body.leaveFinally pc target = none) :
    step body .endfinally pc args
        ⟨activation, locals, owned, stackBytes, (index, .leave target) :: rest⟩ stack memory =
      .ok (.next target [] ⟨activation, locals, owned, stackBytes, rest⟩ memory) := by
  rw [step_endfinally_eq]
  unfold CIL.Method.finallyHolding at holding
  cases found : findClause (fun clause => clause.isFinally && clause.handles pc) 0
      body.handlers with
  | none => simp [found] at holding
  | some pair =>
    obtain ⟨clauseIndex, clause⟩ := pair
    simp only [found, Option.map_some, Option.some.injEq] at holding
    subst holding
    simp only [endFinallyStep, found, bne_self_eq_false, Bool.false_eq_true, ite_false,
      leaveFrom_direct _ memory direct]
#print axioms step_endfinally_direct

/-- `endfinally` in the handler of clause `index`, entered by a `leave`, continues the leave into
    the next finally handler it runs, `leaveFinally`'s clause. -/
theorem step_endfinally_finally {body : CIL.Method} {pc index target next start : Nat}
    (args : List Value) (activation : Nat) (locals : List LocalSlot) (owned : List AllocationId)
    (stackBytes : Nat) (rest : List (Nat × Resumption)) (stack : List Value) (memory : Memory)
    (holding : body.finallyHolding pc = some index)
    (entered : body.leaveFinally pc target = some (next, start)) :
    step body .endfinally pc args
        ⟨activation, locals, owned, stackBytes, (index, .leave target) :: rest⟩ stack memory =
      .ok (.next start []
        ⟨activation, locals, owned, stackBytes, (next, .leave target) :: rest⟩ memory) := by
  rw [step_endfinally_eq]
  unfold CIL.Method.finallyHolding at holding
  cases found : findClause (fun clause => clause.isFinally && clause.handles pc) 0
      body.handlers with
  | none => simp [found] at holding
  | some pair =>
    obtain ⟨clauseIndex, clause⟩ := pair
    simp only [found, Option.map_some, Option.some.injEq] at holding
    subst holding
    simp only [endFinallyStep, found, bne_self_eq_false, Bool.false_eq_true, ite_false,
      leaveFrom_finally ⟨activation, locals, owned, stackBytes, rest⟩ memory entered]
#print axioms step_endfinally_finally

/-- `endfinally` in the handler of clause `index`, entered by an exception, raises it again,
    located where it was first raised, in the frame without that resumption. -/
theorem step_endfinally_raise {body : CIL.Method} {pc index : Nat} {location : LocatedFault}
    {object : Option Reference} (args : List Value) (activation : Nat) (locals : List LocalSlot)
    (owned : List AllocationId) (stackBytes : Nat) (rest : List (Nat × Resumption))
    (stack : List Value) (memory : Memory) (holding : body.finallyHolding pc = some index) :
    step body .endfinally pc args
        ⟨activation, locals, owned, stackBytes, (index, .raise location object) :: rest⟩ stack
        memory =
      .ok (.raise location object ⟨activation, locals, owned, stackBytes, rest⟩ memory) := by
  rw [step_endfinally_eq]
  unfold CIL.Method.finallyHolding at holding
  cases found : findClause (fun clause => clause.isFinally && clause.handles pc) 0
      body.handlers with
  | none => simp [found] at holding
  | some pair =>
    obtain ⟨clauseIndex, clause⟩ := pair
    simp only [found, Option.map_some, Option.some.injEq] at holding
    subst holding
    simp only [endFinallyStep, found, bne_self_eq_false, Bool.false_eq_true, ite_false]
#print axioms step_endfinally_raise

open Lean Meta in
/-- The literal value of a closed natural-number term. -/
def closedNat? (term : Expr) : MetaM (Option Nat) := do
  let term ← instantiateMVars term
  if term.hasFVar || term.hasMVar then return none
  let value ← withDefault <| whnf term
  if let some literal := value.rawNatLit? <|> value.nat? then return some literal
  (Meta.evalNat (← withDefault <| Meta.reduce value (skipTypes := true))).run

open Lean Meta in
/-- `term`, a closed `Option` query about a body, evaluated: `none`, or `some` of its payload. -/
def closedOption? (term : Expr) : MetaM (Option (Option Expr)) := do
  let term ← instantiateMVars term
  if term.hasFVar || term.hasMVar then return none
  let value ← withDefault <| whnf term
  match_expr value with
  | Option.none _ => return some none
  | Option.some _ payload => return some (some payload)
  | _ => return none

open Lean Meta in
/-- The literal pair of naturals `term` denotes, when it is closed. -/
def closedNatPair? (term : Expr) : MetaM (Option (Nat × Nat)) := do
  let value ← withDefault <| whnf term
  let_expr Prod.mk _ _ first second := value | return none
  let some first ← closedNat? first | return none
  let some second ← closedNat? second | return none
  return some (first, second)

open Lean Meta in
/-- The proof by evaluation that the closed query `read` is `value`. -/
def evaluatedFact (read value : Expr) : MetaM Expr := do
  mkExpectedTypeHint (← mkEqRefl read) (← mkEq read value)

open Lean Meta in
/-- `some (first, second)` over naturals, as a term. -/
def natPairSome (first second : Nat) : Expr :=
  let natType := mkConst ``Nat
  let pairType := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) natType natType
  mkApp2 (mkConst ``Option.some [Level.zero]) pairType
    (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) natType natType (mkNatLit first)
      (mkNatLit second))

open Lean Meta in
/-- `none : Option (Nat × Nat)`, as a term. -/
def natPairNone : Expr :=
  let natType := mkConst ``Nat
  mkApp (mkConst ``Option.none [Level.zero])
    (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) natType natType)

open Lean Meta in
/-- A `leave` of a closed body at a literal pc and target steps by `step_leave_direct` or
    `step_leave_finally`, with the clause choices evaluated; a leave out of a handler is left.
    The frame entering a handler is written as an update of the frame, which simp reduces for a
    literal one. -/
simproc [cil_step] reduceLeaveStep (step _ (.leave _) _ _ _ _ _) := fun expression => do
  let_expr CIL.Safety.step body operation pc args frame stack memory := expression
    | return .continue
  let_expr CIL.Instruction.leave target := operation | return .continue
  let exits := mkApp3 (mkConst ``CIL.Method.leavesHandler) body pc target
  if exits.hasFVar || exits.hasMVar then return .continue
  unless (← withDefault <| whnf exits).isConstOf ``Bool.false do return .continue
  let inside ← evaluatedFact exits (mkConst ``Bool.false)
  let route := mkApp3 (mkConst ``CIL.Method.leaveFinally) body pc target
  let some choice ← closedOption? route | return .continue
  match choice with
  | none =>
    let direct ← evaluatedFact route natPairNone
    equationStep (mkAppN (mkConst ``step_leave_direct)
      #[body, target, pc, args, frame, stack, memory, inside, direct])
  | some pair =>
    let some (index, start) ← closedNatPair? pair | return .continue
    let entered ← evaluatedFact route (natPairSome index start)
    equationStep (mkAppN (mkConst ``step_leave_finally)
      #[body, target, pc, mkNatLit index, mkNatLit start, args, frame, stack, memory, inside,
        entered])

open Lean Meta in
/-- An `endfinally` of a closed body at a literal pc, in a literal frame whose first resumption
    is the clause's, steps by `step_endfinally_direct`, `step_endfinally_finally` or
    `step_endfinally_raise`, with the clause choices evaluated. -/
simproc [cil_step] reduceEndFinallyStep (step _ .endfinally _ _ _ _ _) := fun expression => do
  let_expr CIL.Safety.step body _ pc args frame stack memory := expression | return .continue
  let frame ← whnfR frame
  let_expr Frame.mk activation locals owned stackBytes resumptions := frame | return .continue
  let resumptions ← whnfR resumptions
  let_expr List.cons _ first rest := resumptions | return .continue
  let first ← whnfR first
  let_expr Prod.mk _ _ pending resumption := first | return .continue
  let some pending ← closedNat? pending | return .continue
  let holdingRead := mkApp2 (mkConst ``CIL.Method.finallyHolding) body pc
  let some (some index) ← closedOption? holdingRead | return .continue
  let some index ← closedNat? index | return .continue
  unless index == pending do return .continue
  let holding ← evaluatedFact holdingRead
    (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Nat) (mkNatLit index))
  let resumption ← whnfR resumption
  let leading := #[body, pc, mkNatLit index]
  let frameParts := #[args, activation, locals, owned, stackBytes, rest, stack, memory, holding]
  match_expr resumption with
  | Resumption.leave target =>
    let route := mkApp3 (mkConst ``CIL.Method.leaveFinally) body pc target
    let some choice ← closedOption? route | return .continue
    match choice with
    | none =>
      let direct ← evaluatedFact route natPairNone
      equationStep (mkAppN (mkConst ``step_endfinally_direct)
        (leading ++ #[target] ++ frameParts.push direct))
    | some pair =>
      let some (next, start) ← closedNatPair? pair | return .continue
      let entered ← evaluatedFact route (natPairSome next start)
      equationStep (mkAppN (mkConst ``step_endfinally_finally)
        (leading ++ #[target, mkNatLit next, mkNatLit start] ++ frameParts.push entered))
  | Resumption.raise location object =>
    equationStep (mkAppN (mkConst ``step_endfinally_raise)
      (leading ++ #[location, object] ++ frameParts))
  | _ => return .continue

end CIL.Safety
