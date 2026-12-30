/-! Replacing the compiled Exit with pop preserves the quotient but violates lock balance. -/

namespace MonitorExample
open CIL CIL.Safety CIL.Safety.Resumable

/-- The same starting state and postcondition expose the omitted cleanup. -/
theorem correctness :
    (let before := World.setLock {} 1 (.held rival 1)
     let outcome := resume (handle actor) before (start [.object gate, .scalar (.i32 3)])
     match outcome with
     | (after, .done (.ok (_, [.scalar (.i32 4)]))) =>
       after.acquired == 1 && after.exits == 0 && after.locks 0 == .held actor 0 &&
         after.locks 1 == before.locks 1 && !balanced before outcome
     | _ => false) = true := by decide +kernel
#print axioms correctness

end MonitorExample
