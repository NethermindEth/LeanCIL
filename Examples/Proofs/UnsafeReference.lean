import Extracted
import CIL.Safety.SymbolicExecution

/-! Checked reference reinterpretation preserves the address and all caller memory. -/

namespace ExampleProof
open CIL.Safety

/-- Reinterpreting a live reference preserves the complete memory, including
    initialization flags, access views, allocation identities and lifetimes. -/
theorem reinterpret_preserves (body : CIL.Method) (method : CIL.Extraction.MethodRef)
    (pc : Nat) (args : List Value)
    (frame : Frame) (memory : Memory) (reference : Reference) (rest : List Value)
    (unlinked : body.linkAt pc = none)
    (model : CIL.Extraction.runtimeModel body.environment .call method = some (.memory .asRef))
    (formed : form memory reference = .ok reference) :
    step body (.call method {}) pc args frame (.reference (.address reference) :: rest) memory =
      .ok (.next (pc + 1) (.reference (.address reference) :: rest) frame memory) := by
  rw [step_call_model (link := unlinked) (found := model) (direct := rfl)]
  cil_checked_step [formed]

/-- The compiled cast preserves arbitrary caller memory and the precise reference. -/
theorem correctness (memory : Memory) (reference : Reference)
    (formed : form memory reference = .ok reference) :
    invoke Extracted.program 4 0 [.reference (.address reference)] memory =
      .ok (memory.enterActivation, [.reference (.address reference)]) := by
  cil_checked_steps [formed]

#print axioms reinterpret_preserves
#print axioms correctness

end ExampleProof
