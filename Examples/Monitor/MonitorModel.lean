import CIL.Safety.ExternalEffects
import CIL.Safety.CheckedMemoryFacts

/-!
# Assumed reentrant Monitor contract

Ownership and recursive depth are abstract state, not CLR object headers. Acquire contention
is pending. This model assumes no asynchronous interruption and makes no progress guarantee.
-/

namespace MonitorModel
open CIL.Safety CIL.Safety.External

/-- Ownership of one lock. A positive depth has exactly one owner. -/
structure Lock where
  owner : Option Nat := none
  depth : Nat := 0
  deriving DecidableEq, Repr

/-- Thread identity and locks keyed by the original object allocation identity. -/
structure World where
  thread : Nat
  locks : Nat → Lock

/-- Empty ownership and zero recursion depth describe the same unlocked state. -/
def Lock.Valid (lock : Lock) : Prop := lock.owner = none ↔ lock.depth = 0

/-- One acquisition, with contention represented by no enabled transition. -/
def acquire (thread : Nat) (lock : Lock) : Option Lock :=
  match lock.owner with
  | none => some ⟨some thread, 1⟩
  | some owner => if owner = thread then some ⟨some thread, lock.depth + 1⟩ else none

/-- Only the owner may release, and only the final release relinquishes ownership. -/
def release (thread : Nat) (lock : Lock) : Option Lock :=
  if lock.owner = some thread ∧ lock.depth > 0 then
    if lock.depth = 1 then some ⟨none, 0⟩ else some ⟨some thread, lock.depth - 1⟩
  else none

/-- Acquisition returns ownership to the acquiring thread at positive depth. -/
theorem acquire_owns (thread : Nat) (before after : Lock)
    (acquired : acquire thread before = some after) :
    after.owner = some thread ∧ after.depth > 0 ∧ after.Valid := by
  unfold acquire at acquired
  cases owner : before.owner <;> simp only [owner] at acquired
  · cases acquired
    simp [Lock.Valid]
  · split at acquired
    · cases acquired
      simp [Lock.Valid]
    · contradiction

#print axioms acquire_owns

/-- A different owner makes acquisition pending, not successful. -/
theorem contended (owner thread depth : Nat) (different : owner ≠ thread) :
    acquire thread ⟨some owner, depth⟩ = none := by
  simp [acquire, different]

#print axioms contended

/-- A reentrant release retains ownership when another acquired level remains. -/
theorem nested_release (thread depth : Nat) (nested : depth > 1) :
    release thread ⟨some thread, depth⟩ = some ⟨some thread, depth - 1⟩ := by
  simp [release, Nat.ne_of_gt nested, Nat.lt_trans (by decide : 0 < 1) nested]

#print axioms nested_release

/-- A final release removes ownership. -/
theorem final_release (thread : Nat) :
    release thread ⟨some thread, 1⟩ = some ⟨none, 0⟩ := by
  simp [release]

#print axioms final_release

/-- A nonowner release is refused by the contract. It is not a CLR exception theorem. -/
theorem nonowner_release (owner thread depth : Nat) (different : owner ≠ thread) :
    release thread ⟨some owner, depth⟩ = none := by
  simp [release, different]

#print axioms nonowner_release

/-- Release preserves the ownership/depth invariant, including the final release. -/
theorem release_valid (thread : Nat) (before after : Lock)
    (released : release thread before = some after) : after.Valid := by
  unfold release at released
  split at released
  · split at released
    · cases released
      simp [Lock.Valid]
    · rename_i acquired nested
      cases released
      have positive := acquired.2
      simp only [Lock.Valid, reduceCtorEq, false_iff]
      omega
  · contradiction

#print axioms release_valid

/-- All lock identities obey the same ownership/depth invariant. -/
def World.Valid (world : World) : Prop := ∀ identity, (world.locks identity).Valid

/-- Updating one lock changes neither another lock nor the selected thread identity. -/
def update (world : World) (identity : Nat) (lock : Lock) : World :=
  { world with locks := fun other => if other = identity then lock else world.locks other }

/-- Changing one valid lock preserves every other lock's invariant. -/
theorem update_valid (world : World) (identity : Nat) (lock : Lock)
    (valid : world.Valid) (newValid : lock.Valid) : (update world identity lock).Valid := by
  intro other
  unfold update
  dsimp only
  split
  · exact newValid
  · exact valid other

#print axioms update_valid

/-- An exact Monitor entry supplied by the extraction; method matching is explicit. -/
structure Methods where
  enter : CIL.Extraction.MethodRef
  exit : CIL.Extraction.MethodRef

/-- The exact .NET 11 overloads compiled by a C# object lock. -/
def methods : Methods :=
  let owner := CIL.Extraction.TypeExpr.atom
    "System.Threading, Version=11.0.0.0, Culture=neutral, PublicKeyToken=b03f5f7f11d50a3a"
    "System.Threading.Monitor" .classType
  let object := CIL.Extraction.TypeExpr.object CIL.Extraction.runtimeScope "System.Object"
  {
    enter := {
      owner := owner
      name := name!"Enter"
      hasThis := false
      genericArity := 0
      returnType := .void
      parameters := [object, .byref (.primitive .boolean)]
    }
    exit := {
      owner := owner
      name := name!"Exit"
      hasThis := false
      genericArity := 0
      returnType := .void
      parameters := [object]
    }
  }

/-- The original static Enter overload receives one lock object and one flag address. -/
def enterArguments : List Value → Option (Reference × Reference)
  | [.object (.address object), .reference (.address flag)] => some (object, flag)
  | _ => none

/-- The original static Exit overload receives the synchronization object's identity. -/
def exitArguments : List Value → Option Reference
  | [.object (.address object)] => some object
  | _ => none

/-- The Monitor model requires a readable, writable and initially clear caller flag. -/
def clearFlag (memory : Memory) (flag : Reference) : ExecutionResult Unit := do
  if !(access memory flag 1 1 true).isOk then
    .error (.unsupported "Monitor contract requires writable lockTaken") else pure ()
  let [byte] ← checkedAt (.address flag) 1 (read memory flag 1 1) | .error .invalidState
  if byte != 0 then .error (.unsupported "lockTaken is already true") else pure ()

/-- Acquisition returns ownership and writes the caller's flag; contention remains pending. -/
def enterEffect (arguments : List Value) (memory : Memory) (world : World) : Effect World :=
  match enterArguments arguments with
  | none => .raised memory world (.unsupported "Monitor.Enter requires live lock and flag") none
  | some (object, flag) =>
    if object.offset != 0 then .raised memory world (.unsupported "Non-origin lock") none else
    match clearFlag memory flag with
    | .error failure => .raised memory world failure none
    | .ok () =>
      match acquire world.thread (world.locks object.allocation) with
      | none => .blocked memory world
      | some lock =>
        match checkedAt (.address flag) 1 (write memory flag [1] 1) with
        | .error failure => .raised memory world failure none
        | .ok memory => .returned memory (update world object.allocation lock) []

/-- Release changes only ownership, refusing a missing owner or recursive level. -/
def exitEffect (arguments : List Value) (memory : Memory) (world : World) : Effect World :=
  match exitArguments arguments with
  | none => .raised memory world (.unsupported "Monitor.Exit requires a live lock") none
  | some object =>
    if object.offset != 0 then .raised memory world (.unsupported "Non-origin lock") none else
    match release world.thread (world.locks object.allocation) with
    | none => .raised memory world (.unsupported "Monitor.Exit requires ownership") none
    | some lock => .returned memory (update world object.allocation lock) []

/-- Interpret Monitor under the declared valid-call premises. Invalid calls remain unsupported;
    the model does not fabricate exception objects or allow them as proof rejection controls. -/
def handler (methods : Methods) : Handler World :=
  Handler.ofValues fun method arguments memory world =>
    if method = methods.enter then enterEffect arguments memory world
    else if method = methods.exit then exitEffect arguments memory world
    else .raised memory world (.unsupported "Unspecified external effect") none

/-- The acquisition contract preserves every lock's ownership/depth invariant. -/
theorem enter_preserves (arguments : List Value) (memory : Memory) (world : World)
    (valid : world.Valid) :
    match enterEffect arguments memory world with
    | .returned _ next _ | .raised _ next _ _ | .blocked _ next => next.Valid := by
  cases parsed : enterArguments arguments with
  | none => simpa only [enterEffect, parsed] using valid
  | some pair =>
    obtain ⟨object, flag⟩ := pair
    simp only [enterEffect, parsed]
    by_cases origin : object.offset != 0
    · simpa only [origin, ite_true] using valid
    · simp only [origin]
      cases checked : clearFlag memory flag with
      | error failure => exact valid
      | ok ignored =>
        cases ignored
        cases acquired : acquire world.thread (world.locks object.allocation) with
        | none => exact valid
        | some lock =>
          cases written : checkedAt (.address flag) 1 (write memory flag [1] 1) with
          | error failure => exact valid
          | ok after => exact update_valid world _ lock valid (acquire_owns _ _ _ acquired).2.2

#print axioms enter_preserves

/-- The release contract preserves every lock's ownership/depth invariant. -/
theorem exit_preserves (arguments : List Value) (memory : Memory) (world : World)
    (valid : world.Valid) :
    match exitEffect arguments memory world with
    | .returned _ next _ | .raised _ next _ _ | .blocked _ next => next.Valid := by
  cases parsed : exitArguments arguments with
  | none => simpa only [exitEffect, parsed] using valid
  | some object =>
    simp only [exitEffect, parsed]
    by_cases origin : object.offset != 0
    · simpa only [origin, ite_true] using valid
    · simp only [origin]
      cases released : release world.thread (world.locks object.allocation) with
      | none => exact valid
      | some lock => exact update_valid world _ lock valid (release_valid _ _ _ released)

#print axioms exit_preserves

/-- Every admitted Monitor effect preserves consistent ownership and recursion depth. -/
theorem handler_preserves (methods : Methods) : (handler methods).Preserves World.Valid := by
  intro method arguments memory world valid
  unfold handler Handler.ofValues
  cases converted : arguments.mapM Argument.toValue with
  | error failure => exact valid
  | ok values =>
    simp only
    by_cases enters : method = methods.enter
    · simp only [enters, ite_true]
      have preserved := enter_preserves values memory world valid
      cases effect : enterEffect values memory world with
      | returned => simpa only [effect] using preserved
      | raised => simpa only [effect] using preserved
      | blocked => simpa only [effect] using preserved
    · simp only [enters, ite_false]
      by_cases exits : method = methods.exit
      · simp only [exits, ite_true]
        have preserved := exit_preserves values memory world valid
        cases effect : exitEffect values memory world with
        | returned => simpa only [effect] using preserved
        | raised => simpa only [effect] using preserved
        | blocked => simpa only [effect] using preserved
      · simpa only [exits, ite_false] using valid

#print axioms handler_preserves

/-- A lock has at most one owner, regardless of which threads are contending for it. -/
theorem exclusive (world : World) (identity first second : Nat)
    (firstOwns : (world.locks identity).owner = some first)
    (secondOwns : (world.locks identity).owner = some second) : first = second :=
  Option.some.inj (firstOwns.symm.trans secondOwns)

#print axioms exclusive

end MonitorModel
