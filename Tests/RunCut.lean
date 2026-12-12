import CIL.Safety.RunCut

/-!
# Cuts inside a method

A body branches on its argument and both arms rejoin before the return. The code after the join
is proved once, as a `RunCut`, and each arm reaches it with `cil_contract_steps ... until`. A cut
whose invariant an arm breaks leaves that arm an obligation nothing proves.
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

/-- The arm that pushes `3` meets `onlyThree`. -/
example {program : CIL.Program} {method : Nat}
    (found : program[method]? = some selectBody) (flag : CIL.W32) (memory : Memory)
    (frame : Frame) :
    ∃ fuel result returned,
      run program fuel method 4 [.scalar (.i32 flag)] frame [] memory = .ok (result, returned) ∧
        selected frame memory result returned := by
  cil_contract_steps [found] until (onlyThree found flag memory frame)
  exact ⟨rfl, rfl⟩

/-- Forgetting a remembered local keeps the rest. -/
example (memory : Memory) (slots : List LocalSlot) (known : Nat → Option CIL.Value)
    (snapshots : LocalSnapshots memory slots (rememberLocal known 0 (.i64 7))) :
    LocalSnapshots memory slots (rememberLocal (fun _ => none) 0 (.i64 7)) :=
  snapshots.weaken fun index value listed => by
    unfold rememberLocal at listed ⊢
    split at listed
    · exact listed
    · cases listed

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
