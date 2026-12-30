import CIL.Safety.ResumableImports

/-!
# Normal returns and world invariants for resumable imports

The consumer chooses the handler and initial world. A proof about this interpretation
leaves the contracts of the imported implementations as separate obligations.
-/

namespace CIL.Safety.Resumable

variable {World : Type}

/-- Run to completion or the first block, retrying the saved request while attempts remain.
    Each retry uses the world left by the previous attempt and the same remaining CIL fuel. -/
def resumeMany (handler : Handler World) : Nat → World → Execution → World × Execution
  | 0, world, execution => (world, execution)
  | _ + 1, world, .done result => (world, .done result)
  | attempts + 1, world, .request call continuation =>
    let stopped := resume handler world (.request call continuation)
    resumeMany handler attempts stopped.1 stopped.2

/-- The postcondition holds on a normal return. Every fault and pending request fails it. -/
def Returns (outcome : World × Execution) (post : Memory → World → List Value → Prop) : Prop :=
  match outcome with
  | (world, .done (.ok (memory, values))) => post memory world values
  | (_, .done (.error _)) | (_, .request _ _) => False

/-- Some finite fuel suffices for this invocation to return normally under the chosen handler.
    By default the first block ends the attempt. Supply a retry bound to allow more attempts. -/
def Ensures (program : Program) (imports : List ImportSlot) (method : Nat)
    (handler : Handler World) (arguments : List Value) (initial : Memory) (world : World)
    (post : Memory → World → List Value → Prop) (retries : Nat := 0) : Prop :=
  ∃ fuel, Returns (resumeMany handler (retries + 1) world
    (invoke program imports fuel method arguments initial)) post

/-- Every request preserves the invariant on the next world, whether the handler returns,
    raises or blocks. Blocking may change the world even though the call remains pending. -/
def Handler.Preserves (handler : Handler World) (invariant : World → Prop) : Prop :=
  ∀ call world, invariant world → invariant (handler call world).1

/-- All requests up to a return, fault or block preserve the world invariant. -/
theorem resume_preserves {handler : Handler World} {invariant : World → Prop}
    (preserved : Handler.Preserves handler invariant) (world : World) (execution : Execution)
    (valid : invariant world) : invariant (resume handler world execution).1 := by
  induction execution generalizing world with
  | done result => exact valid
  | request call continuation ih =>
    have kept := preserved call world valid
    rw [resume]
    cases reply : handler call world with
    | mk next answer =>
      rw [reply] at kept
      cases answer with
      | none => exact kept
      | some response => exact ih response next kept

#print axioms resume_preserves

/-- Invoking a checked method and handling its requests preserves the initial invariant. -/
theorem invoke_preserves {handler : Handler World} {invariant : World → Prop}
    (preserved : Handler.Preserves handler invariant) (program : Program)
    (imports : List ImportSlot) (fuel method : Nat) (arguments : List Value)
    (memory : Memory) (world : World) (valid : invariant world) :
    invariant (resume handler world (invoke program imports fuel method arguments memory)).1 :=
  resume_preserves preserved world _ valid

#print axioms invoke_preserves

/-- Any finite sequence of retries preserves the invariant, even if none makes progress. -/
theorem resumeMany_preserves {handler : Handler World} {invariant : World → Prop}
    (preserved : Handler.Preserves handler invariant) (attempts : Nat) (world : World)
    (execution : Execution) (valid : invariant world) :
    invariant (resumeMany handler attempts world execution).1 := by
  induction attempts generalizing world execution with
  | zero => exact valid
  | succ attempts ih =>
    cases execution with
    | done result => exact valid
    | request call continuation =>
      let pending : Execution := .request call continuation
      let stopped := resume handler world pending
      exact ih stopped.1 stopped.2 (resume_preserves preserved world pending valid)

#print axioms resumeMany_preserves

/-- With no slots the handler receives no requests. Both the initial world and the entire
    ordinary outcome, including fault state at the same fuel, survive any number of retries. -/
theorem resume_invoke_empty (handler : Handler World) (attempts : Nat) (world : World)
    (program : Program) (fuel method : Nat) (arguments : List Value) (memory : Memory) :
    resumeMany handler attempts world (invoke program [] fuel method arguments memory) =
      (world, .done (invokeWithFaultState program fuel method arguments memory)) := by
  rw [invoke_empty]
  cases attempts <;> rfl

#print axioms resume_invoke_empty

end CIL.Safety.Resumable
