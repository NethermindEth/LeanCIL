import Extracted
import CIL.Safety.ResumableContracts

/-! Resuming the compiled caller of `100 + limits.Scale(3, 4L)` at its interface slot. -/

namespace InterfaceFixture.Effects
open CIL CIL.Safety CIL.Safety.Resumable

/-- The caller holds a live object of the extracted receiver type at allocation zero. -/
private def initial : Safety.Memory :=
  let owner := Extracted.method0Original.parameters.headD .void
  let allocation : Allocation := { kind := .object ⟨owner, []⟩, layout := ⟨8, 8, []⟩ }
  { Safety.Memory.empty with
    allocations := fun id => if id == 0 then some allocation else none
    nextIdentity := 1 }

/-- The straight-line caller needs one unit of fuel per instruction. -/
private def fuel := Extracted.method0.code.length

/-- The caller's only interface instruction is the site of both null and handler faults. -/
private def callPc := Extracted.method0.code.findIdx fun op => op matches .callvirt _

/-- Invoke the compiled method on the given receiver and import table. -/
private def start (remaining : Nat) (receiver : ManagedReference)
    (slots : List ImportSlot := Extracted.imports) : Execution :=
  Resumable.invoke Extracted.program slots remaining 0 [.object receiver] initial

/-- Block once and then answer only the expected receiver and ordered, typed arguments. -/
private def scale : Handler Nat := fun call attempts =>
  match call.index, call.arguments with
  | 0, [.object (.address ⟨0, 0⟩), .scalar (.i32 3), .scalar (.i64 4)] =>
    if attempts == 0 then (1, none)
    else (attempts + 1, some (.returned call.memory [.scalar (.i32 12)]))
  | _, _ => (attempts, some (.raised call.memory .invalidState))

/-- The pending request still holds the caller's addend and remaining fuel. -/
private def paused := resume scale 0 (start fuel (.address ⟨0, 0⟩))

/-- Only a completed fault at this instruction counts as the expected failure. -/
private def failedAt (result : Execution) (pc : Nat) (expected : ExecutionFault) : Bool :=
  match result with
  | .done (.error fault) => fault.location == ⟨0, pc, expected⟩
  | _ => false

/-- The null check fails before a handler can receive the call. -/
theorem null_receiver :
    failedAt (start fuel .null) callPc (.thrown .nullReference) = true := by decide +kernel
#print axioms null_receiver

/-- Clearing the effect selection leaves an ordinary unresolved interface call. -/
theorem unselected :
    failedAt (start fuel (.address ⟨0, 0⟩)
      (Extracted.imports.map fun slot => { slot with interfaceEffect := false }))
      callPc .invalidState = true := by decide +kernel
#print axioms unselected

/-- The blocked call can instead propagate an exception from its original instruction. -/
theorem raise_at_site :
    (match advance? paused.2
      (fun call => some (.raised call.memory (.thrown .invalidOperation))) with
    | some result => failedAt result callPc (.thrown .invalidOperation)
    | none => false) = true := by decide +kernel
#print axioms raise_at_site

/-- A retry cannot replenish the unit of fuel missing for the final return. -/
theorem retry_fuel :
    (match resumeMany scale 2 0 (start (fuel - 1) (.address ⟨0, 0⟩)) with
    | (2, result) => failedAt result (fuel - 1) .fuelExhausted
    | _ => false) = true := by decide +kernel
#print axioms retry_fuel

/-- Retrying the pending call returns the product to the caller, which adds the saved 100. -/
theorem correctness :
    (match paused with
    | (1, .request call _) =>
      call.caller == 0 && call.pc == callPc &&
      match resume scale paused.1 paused.2 with
      | (2, .done (.ok (_, [.scalar (.i32 112)]))) => true
      | _ => false
    | _ => false) = true := by decide +kernel
#print axioms correctness

end InterfaceFixture.Effects
