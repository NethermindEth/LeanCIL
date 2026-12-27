import CIL.Safety.HeapObjects

/-!
# Consumer-owned external effects

The contract vocabulary names checked memory, exact method references and an abstract world.
It does not define runtime implementations, scheduling, lock ownership or an execution driver.
-/

namespace CIL.Safety.External
open CIL.Extraction

/-- An external argument is an ordinary checked value or a symbolic class field reference.
    A field reference exposes no layout offset or address arithmetic. -/
inductive Argument where
  | value (contents : Value)
  | field (receiver : Reference) (field : FieldRef)
  deriving DecidableEq, Repr

/-- Ordinary instructions accept only actual checked values, not symbolic class fields. -/
def Argument.toValue : Argument → ExecutionResult Value
  | .value contents => .ok contents
  | .field .. => .error (.unsupported "Symbolic class field requires an external interpretation")

/-- Wrapping ordinary values preserves their exact order and contents. -/
@[simp] theorem Argument.values_map (values : List Value) :
    (values.map Argument.value).mapM Argument.toValue = .ok values := by
  induction values with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.map_cons, List.mapM_cons, Argument.toValue, ih]
    rfl
#print axioms Argument.values_map

/-- Split the ordinary top-of-stack segment from the first symbolic operand and its tail. -/
def Argument.splitValues : List Argument → List Value × List Argument
  | .value contents :: rest =>
    let (values, tail) := splitValues rest
    (contents :: values, tail)
  | rest => ([], rest)

/-- A stack of ordinary values has no symbolic tail. -/
@[simp] theorem Argument.splitValues_map (values : List Value) :
    Argument.splitValues (values.map Argument.value) = (values, []) := by
  induction values with
  | nil => rfl
  | cons first rest ih => simp [Argument.splitValues, ih]
#print axioms Argument.splitValues_map

/-- A consumer effect returns, raises with its fault-state memory, or remains pending. -/
inductive Effect (World : Type) where
  | returned (memory : Memory) (world : World) (values : List Value)
  | raised (memory : Memory) (world : World) (fault : ExecutionFault)
      (object : Option Reference)
  | blocked (memory : Memory) (world : World)

/-- A consumer interpretation of an exact method reference and checked arguments. -/
abbrev Handler (World : Type) :=
  MethodRef → List Argument → Memory → World → Effect World

/-- Adapt a value-only interpretation without silently accepting symbolic field references. -/
def Handler.ofValues
    (handler : MethodRef → List Value → Memory → World → Effect World) : Handler World :=
  fun method arguments memory world =>
    match arguments.mapM Argument.toValue with
    | .ok values => handler method values memory world
    | .error fault => .raised memory world fault none

/-- An interpretation preserves a world invariant on normal, exceptional and pending outcomes.
    Pending effects may release a resource or register a wait without completing the call. -/
def Handler.Preserves (handler : Handler World) (invariant : World → Prop) : Prop :=
  ∀ method args memory world, invariant world →
    match handler method args memory world with
    | .returned _ next _ | .raised _ next _ _ | .blocked _ next => invariant next

end CIL.Safety.External
