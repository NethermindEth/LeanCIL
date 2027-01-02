import CIL.Safety.StepFlow
import Std.Data.TreeMap.Lemmas

/-!
# Runs confined to a code region

Programs agreeing on a region run identically from it when ordinary control flow stays inside
and the region includes every pc of each method with exception clauses it touches.
`regionClosedCheck` and `regionHandlersCheck` check these conditions for method suffixes.
-/

namespace CIL.Safety

/-- Fallthroughs and code targets of every region instruction stay in the region, and every
    method a region pc's link table entry may enter is in the region from its entry. -/
def RegionClosed (program : CIL.Program) (region : Nat → Nat → Prop) : Prop :=
  (∀ method pc body op, region method pc → program[method]? = some body →
    body.code[pc]? = some op →
    (op.continues = true → region method (pc + 1)) ∧ ∀ target ∈ op.targets, region method target) ∧
  ∀ method body, program[method]? = some body → ∀ entry ∈ body.links, region method entry.1 →
    ∀ callee ∈ entry.2.callees, region callee 0

/-- A region that meets a method with exception clauses covers it in full. A handler may
    start outside the ordinary control flow, and `endfinally` may resume a pending leave
    whose destination comes from the input frame. -/
def RegionCoversHandlers (program : CIL.Program) (region : Nat → Nat → Prop) : Prop :=
  ∀ method pc body, region method pc → program[method]? = some body →
    body.handlers = [] ∨ ∀ target, region method target

/-- Any region of a program without exception clauses covers its handlers. -/
theorem RegionCoversHandlers.of_free {program : CIL.Program} {region : Nat → Nat → Prop}
    (free : HandlerFree program) : RegionCoversHandlers program region :=
  fun _ _ body _ found => .inl (free body (List.mem_of_getElem? found))

#print axioms RegionCoversHandlers.of_free

/-- `other` has `program`'s methods with the same metadata and the same instruction at every
    region pc. -/
def AgreesOn (program other : CIL.Program) (region : Nat → Nat → Prop) : Prop :=
  other.length = program.length ∧
    ∀ method pc body, region method pc → program[method]? = some body →
      ∃ body', other[method]? = some body' ∧ body' = { body with code := body'.code } ∧
        body'.code[pc]? = body.code[pc]?

/-- An instruction that reads its link, other than a tail call, falls through to the next pc. -/
theorem Instruction.continues_of_linked {op : CIL.Instruction}
    (linked : op.readsLink = true)
    (notTail : ∀ method prefixes, op = .call method prefixes → prefixes.tail = false)
    (notManagedTail : ∀ signature, op ≠ .calli signature true) :
    op.continues = true := by
  cases op <;> simp_all [CIL.Instruction.readsLink, CIL.Instruction.continues]

#print axioms Instruction.continues_of_linked

private theorem AgreesOn.found {program other : CIL.Program} {region : Nat → Nat → Prop}
    (agrees : AgreesOn program other region) {method pc : Nat} (inside : region method pc) :
    (program[method]? = none ∧ other[method]? = none) ∨
      ∃ body body', program[method]? = some body ∧
        other[method]? = some body' ∧ body' = { body with code := body'.code } ∧
        body'.code[pc]? = body.code[pc]? := by
  cases found : program[method]? with
  | none =>
    refine .inl ⟨rfl, ?_⟩
    simp only [List.getElem?_eq_none_iff] at found ⊢
    exact agrees.1 ▸ found
  | some body =>
    obtain ⟨body', other', same, code⟩ := agrees.2 method pc body inside found
    exact .inr ⟨body, body', rfl, other', same, code⟩

/-- Agreement on a closed region covering handlers preserves the full execution result,
    including the stopped and unwound memories and the object supplied to a calling handler. -/
theorem runFaulting_congr_region {program other : CIL.Program} {region : Nat → Nat → Prop}
    (closed : RegionClosed program region) (agrees : AgreesOn program other region)
    (fuel method pc : Nat) (args : List Value) (frame : Frame) (stack : List Value)
    (memory : Memory) (inside : region method pc)
    (coverage : RegionCoversHandlers program region := by
      first | assumption | exact RegionCoversHandlers.of_free (by handler_free)) :
    runFaulting (other[·]?) fuel method pc args frame stack memory =
      runFaulting (program[·]?) fuel method pc args frame stack memory := by
  induction fuel generalizing method pc args frame stack memory with
  | zero => rfl
  | succ fuel ih =>
    rw [runFaulting_succ, runFaulting_succ]
    rcases agrees.found inside with ⟨hb, hb'⟩ | ⟨body, body', hb, hb', same, code⟩
    · simp only [hb, hb']
    have covered := coverage method pc body inside hb
    have recovering (active : Frame) (current : Memory) (state : FaultState) :
        (do
          let (target, values, next, updated) ← recover method body pc active current state
          runFaulting (other[·]?) fuel method target args next values updated) =
        (do
          let (target, values, next, updated) ← recover method body pc active current state
          runFaulting (program[·]?) fuel method target args next values updated) := by
      cases resumed : recover method body pc active current state with
      | error => rfl
      | ok result =>
        obtain ⟨target, values, next, updated⟩ := result
        rcases covered with empty | full
        · have clear : body.unprotectedAt pc = true := by
            simp [CIL.Method.unprotectedAt, empty]
          rw [recover_of_unprotected clear] at resumed
          cases resumed
        exact ih method target args next values updated (full target)
    cases fetched : body.code[pc]? with
    | none => simp only [hb, hb', code, fetched]
    | some op =>
      obtain ⟨continues, targets⟩ := closed.1 method pc body op inside hb fetched
      have callees : ∀ callee ∈ body.calleesAt pc, region callee 0 := fun callee member => by
        obtain ⟨entry, listed, located, member⟩ := CIL.Method.calleesAt_mem member
        exact closed.2 method body hb entry listed (located ▸ inside) callee member
      have resumes {action : FrameAction} (stepped : step body op pc args frame stack memory =
          .ok action) (linked : op.readsLink = true)
          (notTail : ∀ callee arguments updated, action ≠ .tailCall callee arguments updated) :
          region method (pc + 1) := by
        apply continues
        apply Instruction.continues_of_linked linked
        · intro called prefixes equal
          subst op
          rcases step_call_action stepped with
            ⟨_, _, chosen⟩ | ⟨_, untailed, _⟩ | ⟨_, _, untailed, _⟩
          · cases tail : prefixes.tail
            · rfl
            · simp only [tail, ite_true] at chosen
              obtain ⟨_, _, impossible⟩ := chosen
              exact (notTail _ _ _ impossible).elim
          · exact untailed
          · exact untailed
        · intro signature equal
          subst op
          obtain ⟨_, _, _, impossible⟩ := step_managed_tail_action stepped
          exact notTail _ _ _ impossible
      simp only [hb, hb', code, fetched]
      rw [same, show step { body with code := body'.code } op pc args frame stack memory =
        step body op pc args frame stack memory from rfl]
      cases stepped : step body op pc args frame stack memory with
      | error fault =>
        exact recovering frame memory ⟨⟨method, pc, fault⟩, memory, leaveFrame frame memory,
          raisedException body pc op stack fault (thrownReference memory op stack)⟩
      | ok action =>
        cases action with
        | next target values nextFrame updated =>
          apply ih method target args nextFrame values updated
          rcases covered with empty | full
          · rcases step_next_target stepped (fun _ => empty) with ⟨go, rfl⟩ | member
            · exact continues go
            · exact targets target member
          exact full target
        | returned => rfl
        | raise location object raised after =>
          exact recovering raised after ⟨location, after, leaveFrame raised after,
            raisedException body pc op stack location.fault object⟩
        | call callee arguments rest updated =>
          obtain ⟨linked, entered⟩ := step_callee stepped rfl
          have child := callees callee entered
          have resume := resumes stepped linked (by intro _ _ _ impossible; cases impossible)
          rcases agrees.found child with ⟨cb, cb'⟩ | ⟨cbody, cbody', cb, cb', csame, _⟩
          · simp only [cb, cb']
          rw [csame] at cb'
          simp only [cb, cb', show enterFrame { cbody with code := cbody'.code } arguments
            updated = enterFrame cbody arguments updated from rfl]
          cases enterFrame cbody arguments updated with
          | error => rfl
          | ok setup =>
            simp only [Except.mapError, Bind.bind, Except.bind, ih callee 0 _ _ _ _ child]
            cases runFaulting (program[·]?) fuel callee 0 arguments setup.1 [] setup.2 with
            | error state => exact recovering frame state.unwoundMemory (state.unwind frame)
            | ok result =>
              exact ih method (pc + 1) args frame (result.2 ++ rest) result.1 resume
        | tailCall callee arguments updated =>
          have child := callees callee (step_callee stepped rfl).2
          rcases agrees.found child with ⟨cb, cb'⟩ | ⟨cbody, cbody', cb, cb', csame, _⟩
          · simp only [cb, cb']
          rw [csame] at cb'
          simp only [cb, cb', ih callee 0 _ _ _ _ child]
          rfl
        | construct callee arguments rest nextFrame temporary kind updated =>
          obtain ⟨linked, entered⟩ := step_callee stepped rfl
          have child := callees callee entered
          have resume := resumes stepped linked (by intro _ _ _ impossible; cases impossible)
          rcases agrees.found child with ⟨cb, cb'⟩ | ⟨cbody, cbody', cb, cb', csame, _⟩
          · simp only [cb, cb']
          rw [csame] at cb'
          simp only [cb, cb', show enterFrame { cbody with code := cbody'.code } arguments
            updated = enterFrame cbody arguments updated from rfl]
          cases enterFrame cbody arguments updated with
          | error => rfl
          | ok setup =>
            simp only [Except.mapError, Bind.bind, Except.bind, ih callee 0 _ _ _ _ child]
            cases runFaulting (program[·]?) fuel callee 0 arguments setup.1 [] setup.2 with
            | error state =>
              exact recovering nextFrame state.unwoundMemory (state.unwind nextFrame)
            | ok result =>
              simp only
              split
              · rfl
              · cases loadLocal result.1 (constructorSlot kind temporary) with
                | error => rfl
                | ok value => exact ih method (pc + 1) args nextFrame (value :: rest) _ resume

#print axioms runFaulting_congr_region

/-- Programs that agree on a closed region covering handlers run identically from any of its
    pcs, including the location of a fault. -/
theorem run_congr_region {program other : CIL.Program} {region : Nat → Nat → Prop}
    (closed : RegionClosed program region) (agrees : AgreesOn program other region)
    (fuel method pc : Nat) (args : List Value) (frame : Frame) (stack : List Value) (m : Memory)
    (inside : region method pc)
    (coverage : RegionCoversHandlers program region := by
      first | assumption | exact RegionCoversHandlers.of_free (by handler_free)) :
    run other fuel method pc args frame stack m =
      run program fuel method pc args frame stack m := by
  unfold run runWith
  rw [runFaulting_congr_region closed agrees fuel method pc args frame stack m inside coverage]

#print axioms run_congr_region

/-- Replacing one method's code keeps agreement where the new code matches the old. -/
theorem AgreesOn.set {program : CIL.Program} {region : Nat → Nat → Prop} {index : Nat}
    {body : CIL.Method}
    (found : program[index]? = some body) (code : List CIL.Instruction)
    (agree : ∀ pc, region index pc → code[pc]? = body.code[pc]?) :
    AgreesOn program (program.set index { body with code := code }) region := by
  refine ⟨List.length_set .., fun method pc candidate inside fetched => ?_⟩
  by_cases same : method = index
  · subst same
    rw [found] at fetched
    cases fetched
    have bound : method < program.length := (List.getElem?_eq_some_iff.mp found).1
    exact ⟨{ body with code := code }, List.getElem?_set_self bound, rfl, agree pc inside⟩
  · exact ⟨candidate, by rw [List.getElem?_set_ne (Ne.symm same), fetched], rfl, rfl⟩

/-- Code that agrees from `lower` on agrees at every pc at or after it. -/
theorem code_agrees_of_drop {a b : List CIL.Instruction} {lower pc : Nat}
    (same : a.drop lower = b.drop lower) (after : lower ≤ pc) : a[pc]? = b[pc]? := by
  have := congrArg (·[pc - lower]?) same
  simpa only [List.getElem?_drop, Nat.add_sub_cancel' after] using this

/-- Method `method` from pc `lower` on, for each `(method, lower)`; a callee entry needs
    `lower = 0`. -/
def inStarts (starts : List (Nat × Nat)) (method pc : Nat) : Bool :=
  starts.any fun start => start.1 == method && start.2 ≤ pc

/-- Earliest included pc for each method, including methods absent from the program. -/
def regionStartsIndex : List (Nat × Nat) → Std.TreeMap Nat Nat
  | [] => ∅
  | (method, lower) :: rest =>
    let index := regionStartsIndex rest
    index.insert method (match index[method]? with
      | none => lower
      | some previous => min lower previous)
/-- Membership in the union of indexed method suffixes. -/
def indexedInStarts (index : Std.TreeMap Nat Nat) (method pc : Nat) : Bool :=
  match index[method]? with
  | none => false
  | some lower => lower ≤ pc
/-- The minimum start preserves the union of suffixes, including duplicate starts. -/
theorem indexedInStarts_eq (starts : List (Nat × Nat)) (method pc : Nat) :
    indexedInStarts (regionStartsIndex starts) method pc = inStarts starts method pc := by
  induction starts with
  | nil => simp [regionStartsIndex, indexedInStarts, inStarts]
  | cons start rest ih =>
    rcases start with ⟨owner, lower⟩
    simp only [inStarts, List.any_cons] at ih ⊢
    simp only [indexedInStarts] at ih
    simp only [regionStartsIndex, indexedInStarts, Std.TreeMap.getElem?_insert, Nat.compare_eq_eq]
    by_cases same : owner = method
    · subst owner
      simp only [ite_true, beq_self_eq_true, Bool.true_and]
      cases found : (regionStartsIndex rest)[method]? with
      | none =>
        simp only [found] at ih
        simp [← ih]
      | some previous =>
        simp only [found] at ih
        rw [← ih]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.or_eq_true]
        omega
    · simpa [same, beq_eq_false_iff_ne.mpr same] using ih

#print axioms indexedInStarts_eq

/-- Each method with exception clauses is either absent from the suffixes or included
    from pc zero. Duplicate starts contribute their minimum. -/
def regionHandlersCheck (program : CIL.Program) (starts : List (Nat × Nat)) : Bool :=
  let index := regionStartsIndex starts
  program.zipIdx.all fun (body, method) =>
    body.handlers.isEmpty || index[method]?.all (· == 0)

/-- A successful suffix check covers every possible handler entry and resumption. -/
theorem RegionCoversHandlers.of_check {program : CIL.Program} {starts : List (Nat × Nat)}
    (checked : regionHandlersCheck program starts = true) :
    RegionCoversHandlers program fun method pc => inStarts starts method pc = true := by
  intro method pc body inside found
  simp only [regionHandlersCheck, List.all_eq_true, Bool.or_eq_true] at checked
  rcases checked (body, method) (List.mk_mem_zipIdx_iff_getElem?.mpr found) with empty | full
  · exact .inl (List.isEmpty_iff.mp empty)
  right
  intro target
  rw [← indexedInStarts_eq] at inside ⊢
  cases lower : (regionStartsIndex starts)[method]? with
  | none => simp [indexedInStarts, lower] at inside
  | some start =>
    have zero : start = 0 := by simpa [lower] using full
    simp [indexedInStarts, lower, zero]

#print axioms RegionCoversHandlers.of_check

/-- Skip absent methods; check each instruction and each link entry against the earliest included
    pc. -/
def regionBodyCheck (index : Std.TreeMap Nat Nat) (method : Nat) (body : CIL.Method) : Bool :=
  match index[method]? with
  | none => true
  | some lower =>
    (body.code.zipIdx.all fun (op, pc) =>
      !(lower ≤ pc) || op.targets.all (indexedInStarts index method)) &&
    body.links.all fun (pc, link) =>
      !(lower ≤ pc) || link.callees.all (indexedInStarts index · 0)

/-- Skipping absent methods agrees with testing membership at each instruction and entry. -/
theorem regionBodyCheck_eq (index : Std.TreeMap Nat Nat) (method : Nat) (body : CIL.Method) :
    regionBodyCheck index method body =
      ((body.code.zipIdx.all fun (op, pc) =>
        !indexedInStarts index method pc ||
          ((!op.continues || indexedInStarts index method (pc + 1)) &&
            op.targets.all (indexedInStarts index method))) &&
        body.links.all fun (pc, link) =>
          !indexedInStarts index method pc || link.callees.all (indexedInStarts index · 0)) := by
  cases found : index[method]? with
  | none => simp [regionBodyCheck, indexedInStarts, found]
  | some lower =>
    simp only [regionBodyCheck, found]
    congr 1
    · congr 1
      funext (op, pc)
      by_cases inside : lower ≤ pc
      · have next : lower ≤ pc + 1 := by omega
        simp [indexedInStarts, found, inside, next]
      · simp [indexedInStarts, found, inside]
    · congr 1
      funext (pc, link)
      simp [indexedInStarts, found]

#print axioms regionBodyCheck_eq

/-- Check each included method once, even when several starts describe overlapping suffixes. -/
def regionClosedCheck (program : CIL.Program) (starts : List (Nat × Nat)) : Bool :=
  if starts.isEmpty then true else
  let index := regionStartsIndex starts
  program.zipIdx.all fun (body, method) => regionBodyCheck index method body
/-- The executable check is exactly closure of the union of supplied method suffixes. -/
theorem regionClosedCheck_iff (program : CIL.Program) (starts : List (Nat × Nat)) :
    regionClosedCheck program starts = true ↔
      RegionClosed program (fun method pc => inStarts starts method pc = true) := by
  by_cases empty : starts = []
  · subst starts
    simp [regionClosedCheck, RegionClosed, inStarts]
  have nonempty : starts.isEmpty = false := by cases starts <;> simp_all
  simp only [regionClosedCheck, nonempty, Bool.false_eq_true, ↓reduceIte,
    regionBodyCheck_eq, indexedInStarts_eq, List.all_eq_true]
  constructor
  · intro checked
    refine ⟨fun method pc body op inside found fetched => ?_,
      fun method body found entry listed inside => ?_⟩
    · have bodyCheck := checked (body, method) (List.mk_mem_zipIdx_iff_getElem?.mpr found)
      simp only [Bool.and_eq_true, List.all_eq_true] at bodyCheck
      have opCheck := bodyCheck.1 (op, pc) (List.mk_mem_zipIdx_iff_getElem?.mpr fetched)
      simp only [inside, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, indexedInStarts_eq] at opCheck
      refine ⟨?_, opCheck.2⟩
      intro continues
      rcases opCheck.1 with stopped | next
      · simp_all
      · exact next
    · have bodyCheck := checked (body, method) (List.mk_mem_zipIdx_iff_getElem?.mpr found)
      simp only [Bool.and_eq_true, List.all_eq_true] at bodyCheck
      rcases entry with ⟨pc, link⟩
      have entryCheck := bodyCheck.2 (pc, link) listed
      simp only [inside, Bool.not_true, Bool.false_or, List.all_eq_true,
        indexedInStarts_eq] at entryCheck
      exact entryCheck
  · intro closed entry present
    rcases entry with ⟨body, method⟩
    have found := List.mk_mem_zipIdx_iff_getElem?.mp present
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun instruction fetched => ?_, fun entry listed => ?_⟩
    · rcases instruction with ⟨op, pc⟩
      have code := List.mk_mem_zipIdx_iff_getElem?.mp fetched
      by_cases inside : inStarts starts method pc = true
      · obtain ⟨next, targets⟩ := closed.1 method pc body op inside found code
        simp only [inside, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, indexedInStarts_eq]
        exact ⟨by cases continues : op.continues <;> simp_all, targets⟩
      · simp [inside]
    · rcases entry with ⟨pc, link⟩
      by_cases inside : inStarts starts method pc = true
      · simp only [inside, Bool.not_true, Bool.false_or, List.all_eq_true, indexedInStarts_eq]
        exact closed.2 method body found (pc, link) listed inside
      · simp [inside]

#print axioms regionClosedCheck_iff

/-- Indexed closure accepts exactly the per-start check that scans every position and every link
    entry. -/
theorem regionClosedCheck_eq_original (program : CIL.Program) (starts : List (Nat × Nat)) :
    regionClosedCheck program starts = (starts.all fun start => match program[start.1]? with
      | none => true
      | some body => ((List.range body.code.length).all fun pc =>
        !(start.2 ≤ pc) || match body.code[pc]? with
        | none => true
        | some op => (!op.continues || inStarts starts start.1 (pc + 1)) &&
          op.targets.all (inStarts starts start.1)) &&
        body.links.all fun entry =>
          !(start.2 ≤ entry.1) || entry.2.callees.all (inStarts starts · 0)) := by
  apply Bool.eq_iff_iff.mpr
  rw [regionClosedCheck_iff]
  constructor
  · intro closed
    simp only [List.all_eq_true]
    intro start member
    have startInside : ∀ pc, start.2 ≤ pc → inStarts starts start.1 pc = true := fun pc below => by
      simp only [inStarts, List.any_eq_true]
      exact ⟨start, member, by simp [below]⟩
    cases found : program[start.1]? with
    | none => rfl
    | some body =>
      simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun pc bound => ?_, fun entry listed => ?_⟩
      · by_cases below : start.2 ≤ pc
        · cases fetched : body.code[pc]? with
          | none => simp
          | some op =>
            obtain ⟨next, targets⟩ := closed.1 _ _ _ _ (startInside pc below) found fetched
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              List.all_eq_true]
            right
            exact ⟨by cases continues : op.continues <;> simp_all, targets⟩
        · simp [below]
      · by_cases below : start.2 ≤ entry.1
        · simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true]
          exact .inr (closed.2 _ _ found entry listed (startInside entry.1 below))
        · simp [below]
  · intro checked
    simp only [List.all_eq_true] at checked
    refine ⟨fun method pc body op inside found fetched => ?_,
      fun method body found entry listed inside => ?_⟩
    · simp only [inStarts, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at inside
      obtain ⟨⟨start, lower⟩, member, rfl, below⟩ := inside
      have bound : pc < body.code.length := (List.getElem?_eq_some_iff.mp fetched).1
      have scanned := checked _ member
      simp only [found, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le] at scanned
      rcases scanned.1 pc bound with early | late
      · omega
      · simp only [fetched, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          List.all_eq_true] at late
        obtain ⟨go, targets⟩ := late
        refine ⟨fun continues => ?_, targets⟩
        rcases go with stop | next
        · simp_all
        · exact next
    · simp only [inStarts, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at inside
      obtain ⟨⟨start, lower⟩, member, rfl, below⟩ := inside
      have scanned := checked _ member
      simp only [found, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le] at scanned
      rcases scanned.2 entry listed with early | late
      · omega
      · exact late

#print axioms regionClosedCheck_eq_original
/-- `regionClosedCheck` is sound for `RegionClosed`. -/
theorem RegionClosed.of_check {program : CIL.Program} {starts : List (Nat × Nat)}
    (checked : regionClosedCheck program starts = true) :
    RegionClosed program fun method pc => inStarts starts method pc = true :=
  (regionClosedCheck_iff program starts).mp checked

#print axioms RegionClosed.of_check

end CIL.Safety
