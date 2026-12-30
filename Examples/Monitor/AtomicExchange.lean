/-! The compiled compare-exchange returns the old word on either path. -/

namespace AtomicExample
open CIL CIL.Safety CIL.Safety.Resumable

/-- A compare-exchange of the first receiver's second field. -/
private def exchange (expected : W32) : Execution :=
  start [cell 0, .scalar (.i32 replacement), .scalar (.i32 expected)]

/-- Replace the two argument loads while keeping the direct link at the exchange call. -/
private def refusesLoads (loads : List Instruction) : Bool :=
  let body := Extracted.method0
  let code := body.code.take 2 ++ loads ++ body.code.drop 4
  let links := body.links.map fun (_, link) => (2 + loads.length, link)
  let program := Extracted.program.set 0 { body with code, links }
  let args := [cell 0, .scalar (.i32 replacement), .scalar (.i32 original)]
  match Resumable.invoke program Extracted.imports 32 0 args (initial original) with
  | .done (.error fault) => fault.location == ⟨0, 1, .unsupported "Class field address"⟩
  | _ => false

/-- One missing or extra argument prevents the exchange from claiming the field address. -/
theorem argumentCount :
    (refusesLoads [.ldarg 1] && refusesLoads [.ldarg 1, .ldarg 2, .ldarg 2]) = true := by
  decide +kernel
#print axioms argumentCount

/-- A write to the second receiver changes neither the first receiver nor its neighbour. -/
theorem secondReceiver :
    (let run := start [cell 1, .scalar (.i32 replacement), .scalar (.i32 other)]
     observed other original (resume handle 0 run) replacement) = true := by decide +kernel
#print axioms secondReceiver

/-- A retry compares the retained expected word against the current field on both paths. -/
theorem retry :
    (let retried := fun expected => resume handle 0 (retryAt (initial other) (exchange expected))
     observed other other (retried original) &&
       observed other replacement (retried other)) = true := by decide +kernel
#print axioms retry

/-- Even with write permission the handler cannot exchange an uninitialized word. -/
theorem uninitialized :
    (let fresh := initial original
     let partialWord := { fresh with cells := fun id offset =>
       let byte := fresh.cells id offset
       if id == 0 && offset == objectFieldSlot then { byte with initialized := false } else byte }
     match resume handle 0 (retryAt partialWord (exchange original)) with
     | (0, .done (.error fault)) => (fault.location.fault matches .memory .uninitialized ..)
     | _ => false) = true := by decide +kernel
#print axioms uninitialized

/-- Revoked write permission prevents a blocked request from calling the handler. -/
theorem revoked :
    (let pending := (resume (fun _ _ => ((), none)) () (exchange original)).2
     match resume handle 0 (retryAt (initial original false) pending) with
     | (0, .done (.error fault)) => (fault.location.fault matches .memory .unwritable ..)
     | _ => false) = true := by decide +kernel
#print axioms revoked

/-- The expected value matches only the first call. Both calls return the previous value. -/
theorem correctness :
    (observed original replacement (resume handle 0 (exchange original)) &&
     observed original original (resume handle 0 (exchange other))) = true := by decide +kernel
#print axioms correctness

end AtomicExample
