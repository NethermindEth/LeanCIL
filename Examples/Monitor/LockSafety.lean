/-! Ownership of both objects across normal and exceptional exits of the compiled lock. -/

namespace MonitorExample
open CIL CIL.Safety CIL.Safety.Resumable

/-- A second gate remains held throughout every successful execution. -/
private def unlocked : World := World.setLock {} 1 (.held rival 1)

/-- Invoke the compiled division with a supplied object and divisor. -/
private def divide (object : ManagedReference) (divisor : BitVec 32) : Execution :=
  start [.object object, .scalar (.i32 divisor)]

/-- Enter is the first call in the protected range. -/
private def enterPc := Extracted.method0.code.findIdx fun op => op matches .call _ _

/-- The original division is the source of the fault propagated through the handler. -/
private def dividePc := Extracted.method0.code.findIdx fun op => op matches .div

/-- The caller restores the outer level of a lock it already owns. -/
theorem reentrant :
    (let world := unlocked.setLock 0 (.held actor 0)
     balanced world (resume (handle actor) world (divide gate 3))) = true := by decide +kernel
#print axioms reentrant

/-- A fault in the protected body releases one level and propagates the same fault. -/
theorem exceptional :
    (let world := unlocked.setLock 0 (.held actor 1)
     let (after, result) := resume (handle actor) world (divide gate 0)
     after.acquired == 1 && after.exits == 1 && after.locks 0 == world.locks 0 &&
       after.locks 1 == world.locks 1 &&
       failedAt result dividePc (.arithmetic .divideByZero)) = true := by decide +kernel
#print axioms exceptional

/-- A null gate faults before acquisition. The false local skips Exit in the finally. -/
theorem null_gate :
    (let (after, result) := resume (handle actor) unlocked (divide .null 3)
     after.attempts == 1 && after.acquired == 0 && after.exits == 0 &&
       after.locks 0 == .free && failedAt result enterPc (.thrown .argumentNull)) = true := by
  decide +kernel
#print axioms null_gate

/-- The blocked request still carries the false flag from the original frame. -/
private def waiting (call : Request) : Bool :=
  call.pc == enterPc && call.caller == 0 &&
  match call.arguments with
  | [.object object, .reference (.address flag)] =>
    object == gate &&
    match Safety.read call.memory flag 1 1 with
    | .ok [taken] => taken == 0
    | _ => false
  | _ => false

/-- A competitor releases its lock between attempts. The caller retries the saved request. -/
theorem contended :
    (let occupied := unlocked.setLock 0 (.held rival 0)
     let (blocked, pending) := resume (handle actor) occupied (divide gate 3)
     match pending, blocked.release? rival 0 with
     | .request call _, some ready =>
       let outcome := resume (handle actor) ready pending
       blocked.attempts == 1 && blocked.acquired == 0 && blocked.exits == 0 &&
         blocked.locks 0 == .held rival 0 && waiting call &&
         outcome.1.attempts == 2 && balanced unlocked outcome
     | _, _ => false) = true := by decide +kernel
#print axioms contended

/-- A free gate is acquired once and released once on the ordinary return path. -/
theorem correctness :
    balanced unlocked (resume (handle actor) unlocked (divide gate 3)) = true := by decide +kernel
#print axioms correctness

end MonitorExample
