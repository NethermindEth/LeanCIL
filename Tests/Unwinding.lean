import Tests.FinallySteps

/-!
# Unwinding tests

Exceptions raised inside a `try`/`finally` around a local store. A `throw`, a division by zero
and a callee that raises through its `UnwindContract` each enter the finally handler, whose
`endfinally` raises the exception again out of the method, so `RaisesLeaving` holds with the
caller's memory kept. The unwound memory is the one the handler's store left, a callee that
returns through its `MethodContract` is crossed on the way, and a raise of an exception the goal
does not name is refused.
-/

namespace Tests.Unwinding

open CIL.Safety
open Tests.FinallySteps (guarded direct)

/-- `try { local = 1; Quiet(); Throw(); } finally { local = 2; }` -/
@[cil_code] def caller : CIL.Method := {
  code := [.ldc_i4 1, .stloc 0, .call (Tests.callee 0) {}, .call (Tests.callee 0) {}, .leave 8,
    .ldc_i4 2, .stloc 0, .endfinally, .ret]
  locals := [.i32 0], localKinds := [.word32], returnsValue := false,
  links := [(2, .direct 3), (3, .direct 2)],
  handlers := [{ guarded with tryEnd := 5, handlerStart := 5, handlerEnd := 8 }] }

/-- `throw new InvalidOperationException();` -/
@[cil_code] def thrower : CIL.Method := {
  code := [.throw (some .invalidOperation)], locals := [], returnsValue := false }

/-- An empty method. -/
@[cil_code] def quiet : CIL.Method := { code := [.ret], locals := [], returnsValue := false }

/-- `Throw();` -/
@[cil_code] def forwarder : CIL.Method := {
  code := [.call (Tests.callee 0) {}, .ret], locals := [], returnsValue := false,
  links := [(0, .direct 2)] }

/-- `try { local = 1 / 0; } finally { local = 2; }` -/
@[cil_code] def divider : CIL.Method := {
  code := [.ldc_i4 1, .ldc_i4 0, .div, .stloc 0, .leave 8, .ldc_i4 2, .stloc 0, .endfinally, .ret]
  locals := [.i32 0], localKinds := [.word32], returnsValue := false,
  handlers := [{ guarded with tryEnd := 5, handlerStart := 5, handlerEnd := 8 }] }

/-- The handler throws a different exception from the one raised by the call. -/
@[cil_code] def replacing : CIL.Method := {
  code := [.call (Tests.callee 0) {}, .leave 3, .throw (some .argument), .ret]
  locals := [], returnsValue := false, links := [(0, .direct 2)],
  handlers := [{ guarded with tryEnd := 2, handlerStart := 2, handlerEnd := 3 }] }

/-- The program of the methods, by index. -/
@[cil_code] def program : CIL.Program :=
  [direct, caller, thrower, quiet, forwarder, divider, replacing]

bind_entry replacingEntry (memory : Memory) (wellFormed : memory.WellFormed) := replacing
  with [] from memory allocating wellFormed

bind_entry directEntry (memory : Memory) (wellFormed : memory.WellFormed) := direct
  with [] from memory allocating wellFormed

bind_entry callerEntry (memory : Memory) (wellFormed : memory.WellFormed) := caller
  with [] from memory allocating wellFormed

bind_entry forwarderEntry (memory : Memory) (wellFormed : memory.WellFormed) := forwarder
  with [] from memory allocating wellFormed

bind_entry dividerEntry (memory : Memory) (wellFormed : memory.WellFormed) := divider
  with [] from memory allocating wellFormed

/-- The `throw` enters the finally handler, and its `endfinally` raises the exception out of
    the method; the unwound memory keeps the caller's. -/
theorem direct_raises (memory : Memory) (wellFormed : memory.WellFormed) :
    RaisesLeaving program 0 [] memory (.runtime .invalidOperation) fun final =>
      Confined [] memory final := by
  obtain ⟨home, entered, enter⟩ := directEntry.checked memory wellFormed
  refine raises_leaving_of_loop rfl rfl enter.setup ?_
  cil_loop_unwind
#print axioms direct_raises

/-- The method raises no other exception: the raise out of it is refused. -/
example (memory : Memory) (wellFormed : memory.WellFormed) : True := by
  obtain ⟨home, entered, enter⟩ := directEntry.checked memory wellFormed
  fail_if_success
    have : LoopUnwinds program 0 [] (.runtime .argument) (fun final => Confined [] memory final)
        ⟨0, directEntry.frame memory home, [], entered⟩ := by
      cil_loop_unwind
  trivial

/-- The handler runs before the exception leaves: the unwound memory is the memory its store
    left, with the frame expired. -/
theorem direct_runs_handler (memory : Memory) (wellFormed : memory.WellFormed) :
    ∃ home, RaisesLeaving program 0 [] memory (.runtime .invalidOperation) fun final =>
      ∃ stored, final = leaveFrame (directEntry.frame memory home) stored ∧
        loadLocal stored (.bytes .word32 home) = .ok (.scalar (.i32 2)) := by
  obtain ⟨home, entered, enter⟩ := directEntry.checked memory wellFormed
  refine ⟨home, raises_leaving_of_loop rfl rfl enter.setup ?_⟩
  cil_loop_unwind
  exact ⟨_, rfl, by assumption⟩
#print axioms direct_runs_handler

/-- Never returns; raises `InvalidOperationException` and keeps the caller's memory. -/
def throwerContract : UnwindContract Unit Unit where
  args _ := []
  results _ := []
  pre _ _ := True
  footprint _ := []
  post _ _ _ _ := False
  raises _ _ := some (.runtime .invalidOperation)
  unwound _ initial final := MemoryBelow initial.nextIdentity initial final

/-- `thrower` meets `throwerContract`. -/
theorem thrower_holds : throwerContract.Holds program 2 := by
  intro _ initial _
  refine raises_leaving_of_loop rfl rfl rfl ?_
  cil_loop_unwind
  case postcondition.part1 => exact Confined.enterActivation _ _
  case postcondition.part2 => exact initial.enterActivation_setup.below
#print axioms thrower_holds

/-- Returns and changes nothing. -/
def quietContract : MethodContract Unit Unit where
  args _ := []
  results _ := []
  pre _ _ := True
  footprint _ := []
  post _ _ _ _ := True

/-- `quiet` meets `quietContract`. -/
theorem quiet_holds : quietContract.Holds program 3 := by
  intro _ initial _
  exact MethodContract.Holds.intro initial.enterActivation () ⟨1, rfl⟩
    (Confined.enterActivation _ _) trivial
#print axioms quiet_holds

/-- The returning callee crosses through its contract, and the raising one enters the finally
    handler in the memory it unwound to; the handler's `endfinally` raises the exception out. -/
theorem caller_raises (memory : Memory) (wellFormed : memory.WellFormed) :
    RaisesLeaving program 1 [] memory (.runtime .invalidOperation) fun final =>
      Confined [] memory final := by
  obtain ⟨home, entered, enter⟩ := callerEntry.checked memory wellFormed
  refine raises_leaving_of_loop rfl rfl enter.setup ?_
  cil_loop_unwind
  cil_loop_call quiet_holds ()
  cil_loop_raise thrower_holds ()
  cil_loop_unwind
#print axioms caller_raises

/-- A raising callee at a pc no clause protects raises its exception out of the caller. -/
theorem forwarder_raises (memory : Memory) (wellFormed : memory.WellFormed) :
    RaisesLeaving program 4 [] memory (.runtime .invalidOperation) fun final =>
      Confined [] memory final := by
  obtain ⟨entered, enter⟩ := forwarderEntry.checked memory wellFormed
  refine raises_leaving_of_loop rfl rfl enter.setup ?_
  cil_loop_raise thrower_holds ()
#print axioms forwarder_raises

/-- The callee's exception suffices when the caller ignores the unwound memory. -/
theorem forwarder_exception (memory : Memory) (wellFormed : memory.WellFormed) :
    RaisesLeaving program 4 [] memory (.runtime .invalidOperation) fun _ => True := by
  obtain ⟨entered, enter⟩ := forwarderEntry.checked memory wellFormed
  refine raises_leaving_of_loop rfl rfl enter.setup ?_
  cil_loop_raise thrower_holds ()
#print axioms forwarder_exception

/-- The handler's exception escapes, and a memory-independent obligation remains open. -/
theorem replacing_raises (memory : Memory) (wellFormed : memory.WellFormed)
    (n : Nat) (large : 101 < n) :
    RaisesLeaving program 6 [] memory (.runtime .argument) fun _ => 100 < n := by
  obtain ⟨entered, enter⟩ := replacingEntry.checked memory wellFormed
  refine raises_leaving_of_loop rfl rfl enter.setup ?_
  cil_loop_raise thrower_holds ()
  cil_loop_unwind
  case postcondition => exact Nat.lt_trans (by decide : 100 < 101) large
#print axioms replacing_raises

/-- A division by zero in the protected range enters the finally handler, and the exception it
    raises again is `DivideByZeroException`. -/
theorem divider_raises (memory : Memory) (wellFormed : memory.WellFormed) :
    RaisesLeaving program 5 [] memory (.runtime .divideByZero) fun final =>
      Confined [] memory final := by
  obtain ⟨home, entered, enter⟩ := dividerEntry.checked memory wellFormed
  refine raises_leaving_of_loop rfl rfl enter.setup ?_
  cil_loop_unwind
#print axioms divider_raises

end Tests.Unwinding
