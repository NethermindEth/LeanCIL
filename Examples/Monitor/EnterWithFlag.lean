/-! The compiled Enter wrapper requires a writable Boolean and sets it on success. -/

namespace MonitorExample
open CIL CIL.Safety CIL.Safety.Resumable

/-- The caller passes a byref to a separate one-byte allocation. -/
private def flag : Reference := ⟨2, 0⟩

/-- A refused argument produces a checked fault before the consumer sees a request. -/
private def refused (object : ManagedReference) (value : Safety.Value)
    (memory : Safety.Memory) : Bool :=
  match start [.object object, value] memory with
  | .done (.error _) => true
  | _ => false

/-- A readonly byref or missing write authority prevents acquisition. -/
theorem read_only :
    (refused gate (.readOnlyReference (.address flag)) (initial true) &&
     refused gate (.reference (.address flag)) (initial false)) = true := by decide +kernel
#print axioms read_only

/-- Write permission alone cannot justify reading the initial flag. -/
theorem write_only :
    (let memory := initial true
     refused gate (.reference (.address flag))
       { memory with views := [⟨2, 0, 1, false, true⟩] }) = true := by decide +kernel
#print axioms write_only

/-- The operand must be a live object at its origin, not a byref or an interior address. -/
theorem invalid_object :
    (let value : Safety.Value := .reference (.address flag)
     refused (.address flag) value (initial true) &&
       refused (.address ⟨0, 1⟩) value (initial true) &&
       refused (.address ⟨9, 0⟩) value (initial true)) = true := by decide +kernel
#print axioms invalid_object

/-- An already-set flag fails before ownership changes. -/
theorem already_taken :
    (let request := start [.object gate, .reference (.address flag)] (initial true 1)
     let (after, result) := resume (handle actor) {} request
     let pc := Extracted.method0.code.findIdx fun op => op matches .call _ _
     after.attempts == 1 && after.acquired == 0 && after.locks 0 == .free &&
       failedAt result pc (.thrown .argument)) = true := by decide +kernel
#print axioms already_taken

/-- Successful entry grants ownership and makes the Boolean visible to the caller. -/
theorem correctness :
    (let request := start [.object gate, .reference (.address flag)]
     match resume (handle actor) {} request with
     | (after, .done (.ok (memory, []))) =>
       after.acquired == 1 && after.locks 0 == .held actor 0 &&
       match Safety.read memory flag 1 1 with
       | .ok [taken] => taken == 1
       | _ => false
     | _ => false) = true := by decide +kernel
#print axioms correctness

end MonitorExample
