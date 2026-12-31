/-! The compiled Volatile.Read selects the second integer on exactly one receiver. -/

namespace AtomicExample
open CIL CIL.Safety CIL.Safety.Resumable

/-- The first receiver's read is suspended at the import. -/
private def pending : Execution :=
  (resume (fun _ _ => ((), none)) () (start [cell 0])).2

/-- A null receiver throws at the address instruction before the read can suspend. -/
theorem nullReceiver :
    (match resume handle 0 (start [.object .null]) with
     | (0, .done (.error fault)) => fault.location == ⟨0, 1, .thrown .nullReference⟩
     | _ => false) = true := by decide +kernel
#print axioms nullReceiver

/-- The field token in the body bytes must still be a FieldDef when the decoded operands agree. -/
theorem physicalToken :
    (let body := Extracted.method0Body
     let check := Extraction.checkedAtomicAddresses Extracted.method0Closed Extracted.method0.code
     -- The table tag is the last byte of the little-endian token following ldflda.
     let tag := body.bytes.idxOf 0x7C + 4
     let memberRef := { body with bytes := body.bytes.set tag 0x0A }
     body.bytes[tag]? == some 0x04 && (check body).any (·.contains 1) &&
       (check memberRef).isNone) = true := by decide +kernel
#print axioms physicalToken

/-- Check the emitted read against a raw field operand at the original address instruction. -/
private def matchesOperand (index : Nat) (isStatic : Bool) : Bool :=
  let raw := Extracted.method0Closed
  let field := Extracted.fieldRef0
  let code := raw.code.map fun instruction =>
    if instruction.opcode == 0x7C then
      { instruction with operand := .field field.owner index field.type field.name isStatic }
    else instruction
  (Extraction.atomicAddresses { raw with code } Extracted.method0.code
    Extracted.method0BodyImports.calls).isSome

/-- The decoded read requires its own instance field even when all call metadata matches. -/
theorem boundOperand :
    (matchesOperand 1 false && !matchesOperand 0 false && !matchesOperand 1 true) = true := by
  decide +kernel
#print axioms boundOperand

/-- A selected slot without a direct link leaves the ordinary address refusal in place. -/
theorem unlinked :
    (let program := Extracted.program.map fun body => { body with links := [] }
     match Resumable.invoke program Extracted.imports 32 0 [cell 0] (initial original) with
     | .done (.error fault) => fault.location.fault == .unsupported "Class field address"
     | _ => false) = true := by decide +kernel
#print axioms unlinked

/-- Keep the selected read linked after inserting instructions that could expose its address. -/
private def refusesEscape (inserted : List Instruction) : Bool :=
  let body := Extracted.method0
  let code := body.code.flatMap fun op =>
    if op matches .ldflda _ then op :: inserted else [op]
  let links := body.links.map fun (pc, link) => (pc + inserted.length, link)
  let program := Extracted.program.set 0 { body with code, links }
  match Resumable.invoke program Extracted.imports 32 0 [cell 0] (initial original) with
  | .done (.error fault) => fault.location.fault == .unsupported "Class field address"
  | _ => false

/-- Return, pointer arithmetic and leave all fail at the ordinary field address check. -/
theorem escapes :
    (refusesEscape [.ret] && refusesEscape [.ldc_i4 1, .add] && refusesEscape [.leave 0]) =
      true := by decide +kernel
#print axioms escapes

/-- Changing the receiver argument cannot redirect the field to another live cell. -/
theorem redirected :
    (match pending with
     | .request call _ =>
       ({ call with arguments := [cell 1] }.readField matches .error .invalidState)
     | _ => false) = true := by decide +kernel
#print axioms redirected

/-- A retry sees the current contents of the retained field, including a concurrent change. -/
theorem retry :
    observed replacement replacement (resume handle 0 (retryAt (initial replacement) pending)) =
      true := by decide +kernel
#print axioms retry

/-- A wrong-width response faults in the retry snapshot even if it supplies stale memory. -/
theorem malformed :
    (let retried := retryAt (initial replacement) pending
     let invalid := Response.returned (initial original) [.scalar (.i64 0)]
     match advance? retried (fun _ => some invalid) with
     | some (.done (.error fault)) =>
       fault.location.fault == .invalidState && wordAt fault.memory 0 1 replacement &&
         wordAt fault.unwoundMemory 0 1 replacement
     | _ => false) = true := by decide +kernel
#print axioms malformed

/-- The neighbouring word and a second receiver grant no read access to this field. -/
theorem unreadable :
    (let fresh := initial original
     let restricted := { fresh with views :=
       [⟨0, 0, objectFieldSlot, true, true⟩, ⟨1, 0, objectFieldOffset 2, true, true⟩] }
     match resume handle 0 (retryAt restricted pending) with
     | (0, .done (.error fault)) => (fault.location.fault matches .memory .unreadable ..)
     | _ => false) = true := by decide +kernel
#print axioms unreadable

/-- An expired receiver fails before the consumer runs. -/
theorem expired :
    (let fresh := initial original
     let expired := { fresh with allocations := fun id =>
       (fresh.allocations id).map fun allocation => { allocation with live := false } }
     match resume handle 0 (retryAt expired pending) with
     | (0, .done (.error fault)) => (fault.location.fault matches .memory .expiredLifetime ..)
     | _ => false) = true := by decide +kernel
#print axioms expired

/-- The first access requires only read permission. The second call selects the other cell. -/
theorem correctness :
    (observed original original (resume handle 0 (start [cell 0] (initial original false))) &&
     observed other original (resume handle 0 (start [cell 1]))) = true := by decide +kernel
#print axioms correctness

end AtomicExample
