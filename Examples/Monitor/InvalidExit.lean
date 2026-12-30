/-! The compiled Exit wrapper fails if the caller holds no level on the selected object. -/

namespace MonitorExample
open CIL CIL.Safety CIL.Safety.Resumable

/-- One rejected release at the call site, preserving ownership on both objects. -/
private def rejected (state : Ownership) : Bool :=
  let before := World.setLock (World.setLock {} 0 state) 1 (.held actor 0)
  let (after, result) := resume (handle actor) before (start [.object gate])
  let pc := Extracted.method0.code.findIdx fun op => op matches .call _ _
  after.exits == 1 && after.locks 0 == state && after.locks 1 == before.locks 1 &&
    failedAt result pc .invalidState

/-- Owning a distinct object cannot authorize release of a free or contended lock. -/
theorem correctness :
    (rejected .free && rejected (.held rival 0)) = true := by decide +kernel
#print axioms correctness

end MonitorExample
