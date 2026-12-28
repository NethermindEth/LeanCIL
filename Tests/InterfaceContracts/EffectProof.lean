/-! Normal, null-receiver and resumable executions under explicit interface effects. -/

namespace InterfaceFixture.EffectModel
open CIL.Safety CIL.Safety.External

/-- The unchanged caller returns the interpreted size after both selected getter calls. -/
theorem correctness :
    External.Ensures Extracted.program 0 Nat reads [.object (.address ⟨0, 0⟩)] memory 0
      (fun _ calls values => calls = 2 ∧ values = [.scalar (.i32 17)]) := by
  refine ⟨32, (execute Extracted.program).memory, 2, [.scalar (.i32 17)], ?_, ?_⟩
  · rfl
  · exact ⟨rfl, rfl⟩
#print axioms correctness

/-- A null receiver throws before any consumer interpretation is invoked. -/
theorem null_receiver :
    match External.invoke Extracted.program reads 32 0 [.object .null] memory 0 with
    | .raised calls fault => calls = 0 ∧ fault.location.fault = .thrown .nullReference
    | _ => False := by
  exact ⟨rfl, rfl⟩
#print axioms null_receiver

/-- Blocking retains the original interface call and resumes without changing its source body. -/
theorem pending_resumes :
    match External.invoke Extracted.program waits 32 0 [.object (.address ⟨0, 0⟩)] memory 0 with
    | .blocked pending =>
      pending.call.caller = 0 ∧ pending.call.pc = 1 ∧
        match resume waits pending with
        | .returned _ calls values => calls = 3 ∧ values = [.scalar (.i32 17)]
        | _ => False
    | _ => False := by
  exact ⟨rfl, rfl, rfl, rfl⟩
#print axioms pending_resumes

end InterfaceFixture.EffectModel
