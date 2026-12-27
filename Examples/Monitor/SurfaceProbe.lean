/-!
# External-call marshalling probe

This synthetic consumer records the actual checked arguments and returns fixed primitive
values. It tests the extension boundary, not Monitor ownership, waiting or CLR behavior.
-/

namespace SurfaceProof
open CIL.Safety CIL.Safety.External CIL.Extraction

/-- The probe records one invocation and the checked arguments passed to it. -/
structure World where
  calls : Nat
  arguments : List Value

/-- A live synchronization object and separately writable Boolean argument storage. -/
def memory : Memory :=
  { Memory.empty with
    allocations := fun identity =>
      if identity = 0 then some
        ⟨.object ⟨.object runtimeScope "System.Object", []⟩, ⟨8, 8, []⟩, true, []⟩
      else if identity = 1 then some ⟨.callerStack, ⟨1, 1, []⟩, true, []⟩ else none
    cells := fun _ _ => ⟨0, true⟩
    views := [⟨1, 0, 1, true, true⟩]
    nextIdentity := 2 }

/-- Only primitive Monitor argument shapes are represented by this probe. -/
def argument : TypeExpr → Option Value
  | .object _ _ => some (.object (.address ⟨0, 0⟩))
  | .primitive .int32 => some (.scalar (.i32 17))
  | .primitive .boolean => some (.scalar (.i32 1))
  | .byref (.primitive .boolean) => some (.reference (.address ⟨1, 0⟩))
  | _ => none

/-- A synthetic return for each covered primitive signature; unknown signatures are refused. -/
def results : TypeExpr → Option (List Value)
  | .void => some []
  | .primitive .boolean => some [.scalar (.i32 1)]
  | .primitive .int64 => some [.scalar (.i64 1)]
  | _ => none

/-- Record the arguments without claiming any Monitor implementation semantics. -/
def handler : Handler World := Handler.ofValues fun method arguments memory world =>
  match results method.returnType with
  | some values => .returned memory ⟨world.calls + 1, arguments⟩ values
  | none => .raised memory world (.unsupported "Probe does not cover this return type") none

/-- Execute the actual compiled wrapper only when every parameter has a probe representation. -/
def exercise : Option (Progress World) := do
  let arguments ← Extracted.method0Original.parameters.mapM argument
  pure (run Extracted.program handler 64
    (enter Extracted.program 0 arguments memory ⟨0, []⟩))

/-- Observe only a normal settled return, never an unsupported or unfinished execution. -/
def observation : Option (Progress World) → Option (World × List Value)
  | some (.settled state) =>
    match state.thread with
    | .returned values => some (state.world, values)
    | _ => none
  | _ => none

end SurfaceProof
