import CIL.Safety.ResumableSchedules

/-! Checked CIL workers with scheduling points at a shared counter's read and write calls. -/

namespace Tests.ResumableSchedules
open CIL CIL.Safety CIL.Safety.Resumable

/-- Read the current shared value. -/
private def readMethod : Extraction.MethodRef :=
  { owner := .atom "Lib" "Counter" .classType, name := name!"Read", hasThis := false,
    genericArity := 0, returnType := .primitive .int32, parameters := [] }

/-- Store and return the value computed by the worker. -/
private def writeMethod : Extraction.MethodRef :=
  { readMethod with name := name!"Write", parameters := [.primitive .int32] }

/-- A static counter import after the single managed method. -/
private def slot (name : String) (method : Extraction.MethodRef) : ImportSlot :=
  { identity := "Lib::Counter." ++ name, closureDigest := "fixture",
    parameterCount := method.parameters.length, hasThis := false, returnsValue := true,
    signature := some ⟨method.owner, name, [], method.returnType, method.parameters⟩ }

/-- Each worker increments its own copy of the value returned by the read. -/
private def increment (fuel : Nat) : Execution :=
  let body : Method :=
    { locals := [], returnsValue := true, links := [(0, .direct 1), (3, .direct 2)],
      code := [.call readMethod {}, .ldc_i4 1, .add, .call writeMethod {}, .ret] }
  Resumable.invoke [body] [slot "Read" readMethod, slot "Write" writeMethod] fuel 0 [] .empty

/-- Both workers have fuel for all five instructions, including the final return. -/
private def worker : Execution := increment 5

/-- The world stores the counter shared by both workers. -/
private def counter : Handler W32 := fun call total =>
  match call.index, call.arguments with
  | 0, [] => (total, some (.returned call.memory [.scalar (.i32 total)]))
  | 1, [.scalar (.i32 value)] => (value, some (.returned call.memory [.scalar (.i32 value)]))
  | _, _ => (total, some (.raised call.memory .invalidState))

/-- Both schedules start with the same two requests to read zero. -/
private def initial : Schedule W32 2 :=
  Schedule.start 0 (fun _ => worker) (fun _ => counter)

/-- Check both returned values and the final counter, including a replay of the recorded log. -/
private def checkOrder (tail : List (Fin 2)) (last : W32) : Option Bool := do
  let saved ← initial.step? 0
  let result ← saved.replay? tail
  let replayed ← initial.replay? result.choices
  let correct := fun (state : Schedule W32 2) =>
    state.status == .completed && state.world == last &&
    match state.workers[0], state.workers[1] with
    | .finished (.ok (_, [.scalar (.i32 first)])), .finished (.ok (_, [.scalar (.i32 second)])) =>
      first == 1 && second == last
    | _, _ => false
  return result.choices == (0 :: tail) && correct result && correct replayed

/-- Writing before the other worker reads preserves both increments. -/
theorem serial : checkOrder [0, 1, 1] 2 = some true := by decide +kernel
#print axioms serial

/-- Reading twice before either write loses one increment. -/
theorem overlapping : checkOrder [1, 0, 1] 1 = some true := by decide +kernel
#print axioms overlapping

/-- Worker zero registers a wait on its first read. The world counts outstanding waits. -/
private def register (worker : Fin 2) : Handler (W32 × Nat) := fun call world =>
  if worker == 0 && call.index == 0 then ((world.1, world.2 + 1), none)
  else
    let (total, answer) := counter call world.1
    ((total, world.2), answer)

/-- After the first write, answering a read removes its registration. -/
private def wake : Wake (W32 × Nat) := fun call world =>
  if world.1 == 0 then none
  else some ((world.1, world.2 - 1), .returned call.memory [.scalar (.i32 world.1)])

/-- A wake consumes the saved call without repeating its registration. -/
private def waitForWrite : Option Bool := do
  let start : Schedule (W32 × Nat) 2 :=
    Schedule.start (0, 0) (fun _ => worker) register (fun _ => wake)
  let pending ← start.step? 0
  let written ← pending.replay? [1, 1]
  let result ← written.replay? [0, 0]
  return pending.enabled == [1] && pending.world == (0, 1) && (pending.step? 0).isNone &&
    written.enabled == [0] && written.world == (1, 1) && (written.step? 1).isNone &&
    result.status == .completed && result.world == (2, 0)

/-- A waiting worker can run after a shared update. A finished worker stays disabled. -/
theorem wake_once : waitForWrite = some true := by decide +kernel
#print axioms wake_once

/-- With both reads waiting, neither worker can advance or repeat the registration. -/
private def stalled : Option Bool := do
  let start : Schedule Nat 2 :=
    Schedule.start 0 (fun _ => worker) (fun _ _ waits => (waits + 1, none))
  let pending ← start.replay? [0, 1]
  return pending.status == .blocked && pending.world == 2 && pending.enabled.isEmpty &&
    (pending.replay? [0]).isNone

/-- A schedule with outstanding requests and no enabled workers is blocked. -/
theorem all_waiting : stalled = some true := by decide +kernel
#print axioms all_waiting

/-- Faults and exhausted invocation fuel produce distinct, terminal outcomes. -/
private def failures : Option Bool := do
  let start : Schedule Unit 1 := Schedule.start () (fun _ => worker)
    (fun _ call _ => ((), some (.raised call.memory .invalidState)))
  let failed ← start.step? 0
  let limited : Schedule W32 1 := Schedule.start 0 (fun _ => increment 1) (fun _ => counter)
  let exhausted ← limited.step? 0
  return failed.status == .faulted && (failed.step? 0).isNone &&
    exhausted.status == .fuelExhausted && (exhausted.step? 0).isNone

/-- Neither fault nor fuel exhaustion counts as successful completion or a blocked call. -/
theorem distinct_failures : failures = some true := by decide +kernel
#print axioms distinct_failures

end Tests.ResumableSchedules
