import CIL.Safety.ResumableImports

/-!
# Schedules for resumable imports

A consumer chooses one worker at each suspended import. Workers share the handler's world.
Each worker keeps its own checked execution, including its memory and remaining fuel.
-/

namespace CIL.Safety.Resumable

/-- A pending import is either fresh or already registered with the model. -/
inductive Worker where
  | ready (call : Request) (continueWith : Response → Execution)
  | waiting (call : Request) (continueWith : Response → Execution)
  | finished (result : Except FaultState (Memory × List Value))

/-- An execution stops at a new request or a terminal outcome. -/
def Worker.ofExecution : Execution → Worker
  | .request call continueWith => .ready call continueWith
  | .done result => .finished result

/-- A waiting call can complete when the model offers a response and its resulting world. -/
abbrev Wake (World : Type) := Request → World → Option (World × Response)

/-- A snapshot with fixed worker identities, model rules and a log of successful steps. -/
structure Schedule (World : Type) (count : Nat) where
  world : World
  workers : Vector Worker count
  handle : Fin count → Handler World
  wake? : Fin count → Wake World
  reversedChoices : List (Fin count)

namespace Schedule

variable {World : Type} {count : Nat}

/-- Start at the first pending call or terminal outcome of each worker. -/
def start (world : World) (initial : Fin count → Execution)
    (handle : Fin count → Handler World)
    (wake? : Fin count → Wake World := fun _ _ _ => none) : Schedule World count :=
  ⟨world, Vector.ofFn (fun worker => Worker.ofExecution (initial worker)), handle, wake?, []⟩

/-- Worker identities in the order in which the consumer selected them. -/
def choices (state : Schedule World count) : List (Fin count) :=
  state.reversedChoices.reverse

/-- A snapshot is complete only when every worker returned successfully. -/
inductive Status where
  | runnable
  | blocked
  | completed
  | faulted
  | fuelExhausted
  deriving BEq, Repr

/-- Waiting workers become runnable as soon as the current world allows a response. -/
def statusAt (state : Schedule World count) (worker : Fin count) : Status :=
  match state.workers[worker.val] with
  | .ready .. => .runnable
  | .waiting call _ =>
    if (state.wake? worker call state.world).isSome then .runnable else .blocked
  | .finished (.ok _) => .completed
  | .finished (.error failure) =>
    match failure.location.fault with
    | .fuelExhausted => .fuelExhausted
    | _ => .faulted

/-- All legal next choices, in worker order. -/
def enabled (state : Schedule World count) : List (Fin count) :=
  (List.finRange count).filter fun worker => state.statusAt worker == .runnable

/-- When no worker can run, report exhaustion before other faults or pending waits. -/
def status (state : Schedule World count) : Status :=
  let outcomes := (List.finRange count).map state.statusAt
  if outcomes.contains .runnable then .runnable
  else if outcomes.contains .fuelExhausted then .fuelExhausted
  else if outcomes.contains .faulted then .faulted
  else if outcomes.contains .blocked then .blocked
  else .completed

/-- Register a fresh call once. Only a wake response can resume a registered call. -/
private def transition? (state : Schedule World count) (worker : Fin count) :
    Option (World × Worker) :=
  match state.workers[worker.val] with
  | .finished _ => none
  | .ready call continueWith =>
    match state.handle worker call state.world with
    | (world, none) => some (world, .waiting call continueWith)
    | (world, some answer) => some (world, Worker.ofExecution (continueWith answer))
  | .waiting call continueWith => do
    let (world, answer) ← state.wake? worker call state.world
    return (world, Worker.ofExecution (continueWith answer))

/-- Advance one selected worker to a wait, a new call or an outcome.
    A blocked or finished worker gives no successor. -/
def step? (state : Schedule World count) (worker : Fin count) :
    Option (Schedule World count) :=
  match state.transition? worker with
  | none => none
  | some (world, updated) =>
    some { state with
      world := world
      workers := state.workers.set worker.val updated worker.isLt
      reversedChoices := worker :: state.reversedChoices }

/-- A choice is enabled exactly when it has a successor in the current world. -/
theorem enabled_iff (state : Schedule World count) (worker : Fin count) :
    worker ∈ state.enabled ↔ (state.step? worker).isSome = true := by
  simp only [enabled, List.mem_filter, List.mem_finRange, true_and]
  cases current : state.workers[worker.val] with
  | ready call _ =>
    cases reply : state.handle worker call state.world with
    | mk _ answer =>
      cases answer <;> simp only [step?, transition?, statusAt, current, reply] <;> rfl
  | waiting call _ =>
    cases wake : state.wake? worker call state.world with
    | none => simp only [step?, transition?, statusAt, current, wake] <;> rfl
    | some reply =>
      cases reply
      simp only [step?, transition?, statusAt, current, wake] <;> rfl
  | finished result =>
    cases result with
    | ok _ => simp only [step?, transition?, statusAt, current] <;> rfl
    | error failure =>
      cases reason : failure.location.fault <;>
        simp only [step?, transition?, statusAt, current, reason] <;> rfl
#print axioms enabled_iff

/-- Each step records exactly one choice and preserves every other continuation and result. -/
theorem step_preserves {before after : Schedule World count} {chosen : Fin count}
    (stepped : before.step? chosen = some after) :
    after.choices = before.choices ++ [chosen] ∧
      ∀ other : Fin count, chosen ≠ other →
        after.workers[other.val] = before.workers[other.val] := by
  unfold step? at stepped
  split at stepped
  · cases stepped
  · cases stepped
    constructor
    · exact List.reverse_cons
    · intro other different
      exact Vector.getElem_set_ne chosen.isLt other.isLt (fun eq => different (Fin.ext eq))
#print axioms step_preserves

/-- Follow a finite list of choices, rejecting the whole replay at the first illegal step.
    An empty list returns the current snapshot, even when work remains. -/
def replay? (state : Schedule World count) (history : List (Fin count)) :
    Option (Schedule World count) :=
  match history with
  | [] => some state
  | worker :: rest =>
    match state.step? worker with
    | none => none
    | some next => replay? next rest

/-- Successful replay extends the initial log by exactly the supplied choices. -/
theorem replay_choices {before after : Schedule World count} {history : List (Fin count)}
    (played : before.replay? history = some after) :
    after.choices = before.choices ++ history := by
  induction history generalizing before with
  | nil =>
    rw [replay?] at played
    cases played
    exact (List.append_nil _).symm
  | cons worker rest ih =>
    cases h : before.step? worker with
    | none =>
      rw [replay?, h] at played
      cases played
    | some next =>
      rw [replay?, h] at played
      have more : next.replay? rest = some after := played
      rw [ih (before := next) more, (step_preserves h).1]
      exact List.append_assoc before.choices [worker] rest
#print axioms replay_choices

/-- Starting from an empty log, the recorded choices reproduce the entire final snapshot. -/
theorem replay_recorded {before after : Schedule World count} {history : List (Fin count)}
    (empty : before.choices = []) (played : before.replay? history = some after) :
    before.replay? after.choices = some after := by
  rw [replay_choices played, empty, List.nil_append]
  exact played
#print axioms replay_recorded

end Schedule
end CIL.Safety.Resumable
