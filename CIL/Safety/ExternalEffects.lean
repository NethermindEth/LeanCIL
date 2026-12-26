import CIL.Safety.InstructionMemory

/-!
# Consumer-owned external effects

The contract vocabulary names checked memory, exact method references and an abstract world.
It does not define runtime implementations, scheduling, lock ownership or an execution driver.
-/

namespace CIL.Safety.External
open CIL.Extraction

/-- A consumer effect returns, raises with its fault-state memory, or remains pending. -/
inductive Effect (World : Type) where
  | returned (memory : Memory) (world : World) (values : List Value)
  | raised (memory : Memory) (world : World) (fault : ExecutionFault)
      (object : Option Reference)
  | blocked (memory : Memory) (world : World)

/-- A consumer interpretation of an exact method reference and checked arguments. -/
abbrev Handler (World : Type) :=
  MethodRef → List Value → Memory → World → Effect World

/-- An interpretation preserves a world invariant on normal, exceptional and pending outcomes.
    Pending effects may release a resource or register a wait without completing the call. -/
def Handler.Preserves (handler : Handler World) (invariant : World → Prop) : Prop :=
  ∀ method args memory world, invariant world →
    match handler method args memory world with
    | .returned _ next _ | .raised _ next _ _ | .blocked _ next => invariant next

end CIL.Safety.External
