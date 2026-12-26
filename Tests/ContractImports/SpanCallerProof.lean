import ExtractedImports

/-! A caller of an assumed export over byte spans: `CopyEntry` and `CopyGenericEntry` pass both
    their span parameters to the import slot and return, so the copy contract carries through. -/

namespace SpanCallerProof
open CIL.Safety

/-- Each caller copies the source bytes under the assumption on its imported method. -/
theorem correctness : HoldsGiven Extracted.program Extracted.ImportsHold
    (fun linked => SpanImportFixture.copy.Holds linked 0) := by
  rintro linked links imported ⟨source, target, origin, destination, bytes⟩ memory permitted
  have found : linked[0]? = some Extracted.method0 := links.found Extracted.program_method0
  have holds : SpanImportFixture.copy.Holds linked 1 := imported
  have sourceValid : source.validate memory = .ok () := permitted.2.1
  have targetValid : target.validate memory = .ok () := permitted.2.2.2.2.2.2.2.1
  have entered : SpanImportFixture.copy.pre
      (source, target, origin, destination, bytes) memory.enterActivation := by
    refine ⟨memory.enterActivation_setup.wellFormed permitted.1, ?_⟩
    simpa only [SpanView.validate_enterActivation, read_enterActivation, access_enterActivation]
      using permitted.2
  dsimp only [SpanImportFixture.copy, MethodContract.Returns]
  apply WP.enter found
    (by simp [checkedValue_span memory source sourceValid,
      checkedValue_span memory target targetValid] <;> rfl)
    (by rfl)
  apply WP.step found (by rfl) (by cil_checked_step [sourceValid])
  apply WP.step found (by rfl) (by cil_checked_step [targetValid])
  apply WP.call found (by rfl)
    (by cil_checked_step [sourceValid, targetValid, SpanImportFixture.copy])
    (holds (source, target, origin, destination, bytes) memory.enterActivation entered)
  rintro final values ⟨framed, output, rfl, post⟩
  apply WP.returned found (by rfl) (by cil_checked_step []) (by rfl)
  exact ⟨(Confined.enterActivation _ memory).trans framed, (), rfl, post⟩
#print axioms correctness
end SpanCallerProof
