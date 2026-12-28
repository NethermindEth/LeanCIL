/-!
# Conditional lock safety of the unchanged rundown CIL

The proof uses the extraction's complete program, including its original Monitor calls and
finally clauses. The supplied Monitor model is an explicit runtime assumption, not a proof
of CoreCLR. This claim is ownership consistency, not rundown data refinement or liveness.
-/

namespace RundownProof
open CIL.Safety CIL.Safety.External

/-- Every finite execution of the selected compiled method preserves consistent lock ownership,
    conditional on the explicit Monitor effects and a consistent initial lock world. -/
theorem correctness (fuel : Nat) (arguments : List Value) (memory : Memory)
    (world : MonitorModel.World) (valid : world.Valid) :
    (External.invoke Extracted.program (MonitorModel.handler MonitorModel.methods)
      fuel 0 arguments memory world).world.Valid :=
  invoke_preserves Extracted.program (MonitorModel.handler MonitorModel.methods)
    MonitorModel.World.Valid (MonitorModel.handler_preserves MonitorModel.methods)
    fuel 0 arguments memory world valid

#print axioms correctness
end RundownProof
