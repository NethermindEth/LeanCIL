import CIL.Safety.RunCut
import CIL.Safety.LoopFrames
import CIL.Safety.LocalSnapshotSteps

/-!
# Cuts inside a method

A body branches on its argument and both arms rejoin before the return. The code after the join
is proved once, as a `RunCut`, and each arm reaches it with `cil_contract_steps ... until`. A cut
whose invariant an arm breaks leaves that arm an obligation nothing proves. A second body loads
one of two remembered locals in each arm, and a snapshot walk reaches a cut whose `LoopFrame`
invariant names only the first local.
-/

namespace Tests.RunCut
open CIL.Safety

/-- Pushes `3` when the argument is nonzero and `2` otherwise, then returns it. Both arms reach
    the `ret` at pc 5. -/
@[cil_code] def selectBody : CIL.Method :=
  { locals := [], code := [.ldarg 0, .brtrue 4, .ldc_i8 2, .br 5, .ldc_i8 3, .ret],
    returnsValue := true }

/-- What both arms promise: the caller memory, and `2` or `3`. -/
abbrev selected (frame : Frame) (memory result : Memory) (returned : List Value) : Prop :=
  result = leaveFrame frame memory ∧
    (returned = [.scalar (.i64 2)] ∨ returned = [.scalar (.i64 3)])

/-- The join, proved once: from `2` or `3` on the stack, the body returns it. -/
theorem join {program : CIL.Program} {method : Nat} (found : program[method]? = some selectBody)
    (flag : CIL.W32) (memory : Memory) (frame : Frame) :
    RunCut program method 5 [.scalar (.i32 flag)] frame
      (fun stack current => current = memory ∧
        (stack = [.scalar (.i64 2)] ∨ stack = [.scalar (.i64 3)]))
      (selected frame memory) := by
  rintro stack current ⟨rfl, rfl | rfl⟩
  · cil_contract_steps [found]
    all_goals exact ⟨rfl, Or.inl rfl⟩
  · cil_contract_steps [found]
    all_goals exact ⟨rfl, Or.inr rfl⟩

#print axioms join

/-- A cut that admits only `3`. -/
theorem onlyThree {program : CIL.Program} {method : Nat}
    (found : program[method]? = some selectBody) (flag : CIL.W32) (memory : Memory)
    (frame : Frame) :
    RunCut program method 5 [.scalar (.i32 flag)] frame
      (fun stack current => current = memory ∧ stack = [.scalar (.i64 3)])
      (selected frame memory) := by
  rintro stack current ⟨rfl, rfl⟩
  cil_contract_steps [found]
  all_goals exact ⟨rfl, Or.inr rfl⟩

#print axioms onlyThree

/-- Both arms stop at the cut and owe only its invariant. -/
theorem select_returns {program : CIL.Program} {method : Nat}
    (found : program[method]? = some selectBody) (flag : CIL.W32) (memory : Memory)
    (frame : Frame) :
    ∃ fuel result returned,
      run program fuel method 0 [.scalar (.i32 flag)] frame [] memory = .ok (result, returned) ∧
        selected frame memory result returned := by
  cil_contract_steps [found]
  split <;> cil_contract_steps [found] until (join found flag memory frame)
  all_goals first | exact ⟨rfl, Or.inl rfl⟩ | exact ⟨rfl, Or.inr rfl⟩

#print axioms select_returns

/-- From the fall-through arm, which pushes `2`, a walk to `onlyThree` stops owing `[2] = [3]`,
    which nothing proves; the same arm returns through `join`. -/
theorem broken_invariant_left_open {program : CIL.Program} {method : Nat}
    (found : program[method]? = some selectBody) (flag : CIL.W32) (memory : Memory)
    (frame : Frame) :
    ∃ fuel result returned,
      run program fuel method 2 [.scalar (.i32 flag)] frame [] memory = .ok (result, returned) ∧
        selected frame memory result returned := by
  fail_if_success
    cil_contract_steps [found] until (onlyThree found flag memory frame)
    exact ⟨rfl, rfl⟩
  cil_contract_steps [found] until (join found flag memory frame)
  exact ⟨rfl, Or.inl rfl⟩

#print axioms broken_invariant_left_open

/-- The arm that pushes `3` meets `onlyThree`. The walk stops at the cut: `⟨rfl, rfl⟩` proves
    its invariant, not the disjunction the return would leave, so this is the positive control
    for `broken_invariant_left_open`. -/
theorem three_meets_cut {program : CIL.Program} {method : Nat}
    (found : program[method]? = some selectBody) (flag : CIL.W32) (memory : Memory)
    (frame : Frame) :
    ∃ fuel result returned,
      run program fuel method 4 [.scalar (.i32 flag)] frame [] memory = .ok (result, returned) ∧
        selected frame memory result returned := by
  cil_contract_steps [found] until (onlyThree found flag memory frame)
  exact ⟨rfl, rfl⟩

#print axioms three_meets_cut

/-- The invariant asks for a run with a stronger postcondition. Leave it at the join even though
    the walk could step its return instruction. -/
theorem stops_at_run_invariant {program : CIL.Program} {method : Nat}
    (found : program[method]? = some selectBody)
    (flag : CIL.W32) (memory : Memory) (frame : Frame) :
    ∃ fuel result returned,
      run program fuel method 4 [.scalar (.i32 flag)] frame [] memory = .ok (result, returned) ∧
        result = leaveFrame frame memory := by
  have cut : RunCut program method 5 [.scalar (.i32 flag)] frame
      (fun stack current => ∃ fuel result returned,
        run program fuel method 5 [.scalar (.i32 flag)] frame stack current =
          .ok (result, returned) ∧ selected frame memory result returned)
      (fun result _ => result = leaveFrame frame memory) := by
    rintro stack current ⟨fuel, result, returned, ran, post⟩
    exact ⟨fuel, result, returned, ran, post.1⟩
  cil_contract_steps [found] until cut
  exact (onlyThree found flag memory frame).apply _ _ ⟨rfl, rfl⟩

#print axioms stops_at_run_invariant

/-- The join as a `WP` goal, from `2` on the stack. -/
example {program : CIL.Program} {method : Nat} (found : program[method]? = some selectBody)
    (flag : CIL.W32) (memory : Memory) (frame : Frame) :
    WP (Execution (fun fuel =>
      run program fuel method 5 [.scalar (.i32 flag)] frame [.scalar (.i64 2)] memory))
      (Function.uncurry (selected frame memory)) :=
  (join found flag memory frame).wp _ _ ⟨rfl, Or.inl rfl⟩

/-- The join admits a stronger invariant and promises a weaker postcondition. -/
theorem threeReturns {program : CIL.Program} {method : Nat}
    (found : program[method]? = some selectBody) (flag : CIL.W32) (memory : Memory)
    (frame : Frame) :
    RunCut program method 5 [.scalar (.i32 flag)] frame
      (fun stack current => current = memory ∧ stack = [.scalar (.i64 3)])
      (fun result _ => result = leaveFrame frame memory) :=
  (join found flag memory frame).consequence (fun _ _ held => ⟨held.1, Or.inr held.2⟩)
    (fun _ _ held => held.1)

#print axioms threeReturns

/-- Loads local `0` when the argument is zero and local `1` otherwise, then returns it. Both
    arms reach the `ret` at pc 5. -/
@[cil_code] def loadBody : CIL.Method :=
  { locals := [.i32 0, .i32 0], localKinds := [.word32, .word32],
    code := [.ldarg 0, .brtrue 4, .ldloc 0, .br 5, .ldloc 1, .ret], returnsValue := true }

/-- Local `0` holds `5`; the frame is entered from `caller`. -/
abbrev firstListed (caller current : Memory) (frame : Frame) : Prop :=
  LoopFrame [] caller current [.word32, .word32] frame.locals
    (rememberLocal (fun _ => none) 0 (.i32 5))

/-- What both arms of `loadBody` promise: the caller memory, and `5` or `7`. -/
abbrev loaded (frame : Frame) (memory result : Memory) (returned : List Value) : Prop :=
  result = leaveFrame frame memory ∧
    (returned = [.scalar (.i32 5)] ∨ returned = [.scalar (.i32 7)])

/-- The join of `loadBody`, whose invariant carries the frame facts with local `0` alone. -/
theorem loadJoin {program : CIL.Program} {method : Nat} (found : program[method]? = some loadBody)
    (flag : CIL.W32) (caller memory : Memory) (frame : Frame) :
    RunCut program method 5 [.scalar (.i32 flag)] frame
      (fun stack current => firstListed caller current frame ∧ current = memory ∧
        (stack = [.scalar (.i32 5)] ∨ stack = [.scalar (.i32 7)]))
      (loaded frame memory) := by
  rintro stack current ⟨-, rfl, rfl | rfl⟩
  · cil_contract_steps [found]
    all_goals exact ⟨rfl, Or.inl rfl⟩
  · cil_contract_steps [found]
    all_goals exact ⟨rfl, Or.inr rfl⟩

#print axioms loadJoin

/-- Each arm loads its local through the snapshots, stops at the cut, and meets its `LoopFrame`
    invariant by forgetting local `1`. -/
theorem load_returns {program : CIL.Program} {method : Nat}
    (found : program[method]? = some loadBody) (flag : CIL.W32) (caller memory : Memory)
    (frame : Frame)
    (entered : LoopFrame [] caller memory [.word32, .word32] frame.locals
      (rememberLocal (rememberLocal (fun _ => none) 0 (.i32 5)) 1 (.i32 7))) :
    ∃ fuel result returned,
      run program fuel method 0 [.scalar (.i32 flag)] frame [] memory = .ok (result, returned) ∧
        loaded frame memory result returned := by
  have snapshots := entered.snapshots
  have listed : firstListed caller memory frame := entered.forget fun index value remembered => by
    unfold rememberLocal at remembered ⊢
    split at remembered <;> simp_all
  cil_contract_steps [found]
  split <;> cil_contract_steps (snapshots := snapshots) [found]
    until (loadJoin found flag caller memory frame)
  all_goals first | exact ⟨listed, rfl, Or.inl rfl⟩ | exact ⟨listed, rfl, Or.inr rfl⟩

#print axioms load_returns

/-- Forgetting a remembered local keeps the rest. -/
example (memory : Memory) (slots : List LocalSlot) (known : Nat → Option CIL.Value)
    (snapshots : LocalSnapshots memory slots (rememberLocal known 0 (.i64 7))) :
    LocalSnapshots memory slots (rememberLocal (fun _ => none) 0 (.i64 7)) :=
  snapshots.forget fun index value listed => by
    unfold rememberLocal at listed ⊢
    split at listed <;> simp_all

/-- Two confined steps chain into one confinement of the caller. -/
example (first middle last : Memory) (target : Reference)
    (before : Confined [(target, 8)] first middle) (after : Confined [(target, 8)] middle last) :
    Confined [(target, 8)] first last := by
  cil_confined

/-- `cil_confined` does not widen a footprint the context does not cover. -/
example (first middle last : Memory) (target other : Reference)
    (before : Confined [(target, 8)] first middle) (after : Confined [(other, 8)] middle last)
    (covered : Confined [(target, 8), (other, 8)] first last) :
    Confined [(target, 8), (other, 8)] first last := by
  fail_if_success
    have : Confined [(target, 8)] first last := by cil_confined
  exact covered

end Tests.RunCut
