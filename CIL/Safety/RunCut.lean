import CIL.Safety.LocalSnapshots
import CIL.Safety.LoopFrames

/-!
# Cuts inside a method

A body whose branches rejoin has a path for every combination of arms, and a proof that walks
each path from entry repeats the code after every join once per path. A `RunCut` states, once,
what running the method from one program counter achieves from every state an invariant admits.
`cil_contract_steps [facts] until cut` stops each path at the cut's program counter and leaves
only that path's invariant to prove, so the code after the join is proved once.

The invariant of a cut over a frame with numeric locals is usually a `LoopFrame` with the
locals' values: `LocalSnapshots.weaken` and `LoopFrame.weaken` forget the locals a path
remembers that the cut does not name, and `cil_confined` proves the caller confinement a walk
reached.
-/

namespace CIL.Safety

/-- From every stack and memory `inv` admits at `pc` of `method`, running with `args` and
    `frame` returns a result satisfying `post`. -/
def RunCut (program : CIL.Program) (method pc : Nat) (args : List Value) (frame : Frame)
    (inv : List Value → Memory → Prop) (post : Memory → List Value → Prop) : Prop :=
  ∀ stack memory, inv stack memory →
    ∃ fuel result returned,
      run program fuel method pc args frame stack memory = .ok (result, returned) ∧
        post result returned

/-- A path that reaches the cut in a state its invariant admits returns as the cut says. -/
theorem RunCut.apply {program : CIL.Program} {method pc : Nat} {args : List Value}
    {frame : Frame} {inv : List Value → Memory → Prop} {post : Memory → List Value → Prop}
    (cut : RunCut program method pc args frame inv post) (stack : List Value) (memory : Memory)
    (holds : inv stack memory) :
    ∃ fuel result returned,
      run program fuel method pc args frame stack memory = .ok (result, returned) ∧
        post result returned :=
  cut stack memory holds

/-- `RunCut.apply` for a goal stated as a weakest precondition. -/
theorem RunCut.wp {program : CIL.Program} {method pc : Nat} {args : List Value}
    {frame : Frame} {inv : List Value → Memory → Prop} {post : Memory → List Value → Prop}
    (cut : RunCut program method pc args frame inv post) (stack : List Value) (memory : Memory)
    (holds : inv stack memory) :
    WP (Execution (fun fuel => run program fuel method pc args frame stack memory))
      (Function.uncurry post) :=
  WP.adequate.mpr (cut stack memory holds)

/-- A cut holds for a stronger invariant and a weaker postcondition. -/
theorem RunCut.consequence {program : CIL.Program} {method pc : Nat} {args : List Value}
    {frame : Frame} {inv stronger : List Value → Memory → Prop}
    {post weaker : Memory → List Value → Prop}
    (cut : RunCut program method pc args frame inv post)
    (admitted : ∀ stack memory, stronger stack memory → inv stack memory)
    (implied : ∀ result returned, post result returned → weaker result returned) :
    RunCut program method pc args frame stronger weaker := by
  intro stack memory holds
  obtain ⟨fuel, result, returned, ran, satisfied⟩ :=
    cut stack memory (admitted stack memory holds)
  exact ⟨fuel, result, returned, ran, implied result returned satisfied⟩

/-- Snapshots keep every local of a smaller remembered map. -/
theorem LocalSnapshots.weaken {memory : Memory} {slots : List LocalSlot}
    {known fewer : Nat → Option CIL.Value} (snapshots : LocalSnapshots memory slots known)
    (kept : ∀ index value, fewer index = some value → known index = some value) :
    LocalSnapshots memory slots fewer :=
  fun index value listed => snapshots index value (kept index value listed)

/-- Frame facts keep every local of a smaller remembered map. -/
theorem LoopFrame.weaken {footprint : List (Reference × Nat)} {caller current : Memory}
    {kinds : List CIL.LocalKind} {slots : List LocalSlot} {known fewer : Nat → Option CIL.Value}
    (frame : LoopFrame footprint caller current kinds slots known)
    (kept : ∀ index value, fewer index = some value → known index = some value) :
    LoopFrame footprint caller current kinds slots fewer :=
  ⟨frame.confined, frame.wellFormed, frame.homes, frame.snapshots.weaken kept⟩

#print axioms RunCut.apply
#print axioms RunCut.wp
#print axioms RunCut.consequence
#print axioms LocalSnapshots.weaken
#print axioms LoopFrame.weaken

open Lean Elab Tactic in
/-- Closes `Confined footprint caller current` from the stores, writes, calls and memory links a
    contract walk left in context, as the walk proves `frameConfined` at a return. Fails when
    those facts do not confine the changes to `footprint`. -/
elab "cil_confined" : tactic => focus do
  let goal ← getMainGoal
  let saved ← saveState
  exposeWalkTailNames 0 none none
  unless ← goal.isAssigned do
    saved.restore
    throwError "cil_confined: the context does not confine the changes to the footprint"
  setGoals []

end CIL.Safety
