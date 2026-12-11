import ExtractedImports
import CIL.Safety.MethodContract

namespace ExampleProof
open CIL.Safety

theorem correctness : HoldsGiven Extracted.program Extracted.ImportsHold
    (fun linked => ImportFixture.addOne.Holds linked 0) := by
  intro linked links imported input memory formed
  have found : linked[0]? = some Extracted.method0 := links.found Extracted.program_method0
  have holds : ImportFixture.addOne.Holds linked 1 := imported
  dsimp only [ImportFixture.addOne, MethodContract.Returns]
  apply WP.enter found (by rfl) (by rfl)
  apply WP.step found (by rfl) (by cil_checked_step [])
  have entered := memory.enterActivation_setup.wellFormed formed
  apply WP.call found (by rfl) (by cil_checked_step []) (holds input memory.enterActivation entered)
  rintro final values ⟨framed, output, rfl, post⟩
  apply WP.returned found (by rfl) (by cil_checked_step []) (by rfl)
  exact ⟨(Confined.enterActivation _ memory).trans framed, output, rfl, post⟩

#print axioms correctness
end ExampleProof
