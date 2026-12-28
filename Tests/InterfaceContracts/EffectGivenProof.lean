/-! A selected summary and interpretation share binding identity without conflating claims. -/

namespace InterfaceFixture.EffectModel
open CIL.Safety CIL.Safety.External

/-- A model-relative claim keeps the ordinary import premise when summaries are also selected.
    It does not assert that the interpretation discharges either summary. -/
theorem correctness :
    HoldsGiven Extracted.program Extracted.ImportsHold (fun linked =>
      External.Ensures linked 0 Nat reads [.object (.address ⟨0, 0⟩)] memory 0
        (fun _ calls values => calls = 2 ∧ values = [.scalar (.i32 17)])) := by
  intro linked links _
  obtain ⟨extra, rfl⟩ := links
  refine ⟨32, (execute (Extracted.program ++ extra)).memory, 2, [.scalar (.i32 17)], ?_, ?_⟩
  · rfl
  · exact ⟨rfl, rfl⟩
#print axioms correctness

end InterfaceFixture.EffectModel
