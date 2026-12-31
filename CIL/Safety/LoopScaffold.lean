import CIL.Safety.EntryBinding
import CIL.Safety.LoopFrameFields
import CIL.Safety.LoopFrameSteps
import Lean.Elab.Command

/-!
# Checked loop scaffolding

Proof-local generators derive entry frames (`bind_entry`, re-exported from
`CIL.Safety.EntryBinding`) and cutpoints (`bind_cutpoint`) from extracted methods. Generated
equations are checked by the kernel; no frame layout or instruction position is assumed.
Only proofs requesting the scaffold elaborate it, so extraction certificates stay unchanged.
Importing the scaffold brings the rest of a loop proof: the frame lemmas of
`CIL.Safety.LoopFrames` and `CIL.Safety.LoopFrameFields`, `invoke_loop_induction` with the
call rules of `CIL.Safety.LoopContract`, and the tactics of `CIL.Safety.LoopFrameSteps`.
-/

namespace CIL.Safety
open Lean Elab Command

/-- Derive the unique matching cutpoint and a state constructor from the extracted body, over
    binders the frame may mention. Ambiguous or missing matches fail the kernel-checked
    uniqueness obligation. Given as `with frame, stack, memory`, the state fixes all three
    instead of taking the stack and memory as arguments. The state unfolds in the loop tactics in
    this scope, and a docstring before the command documents it. -/
syntax (docComment)? "bind_cutpoint " ident bracketedBinder* " := " term:max " matching " term:max
  " with " term ("," term "," term)? : command

/-- Define the cutpoint state `name` at `pc`: fixed when the stack and memory are given, else a
    function of them; it unfolds in the loop tactics in this scope. -/
def elabCutpointState (name : Ident)
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) (pc : Ident) (frame : Term)
    (stack memory : Option Term) (doc : Option (TSyntax ``Lean.Parser.Command.docComment)) :
    CommandElabM Unit := do
  match stack, memory with
  | some stack, some memory =>
    elabCommand (← `($[$doc]? def $name $binders* : LoopState := ⟨$pc, $frame, $stack, $memory⟩))
  | _, _ =>
    elabCommand (← `($[$doc]? def $name $binders* (stack : List Value) (memory : Memory) :
      LoopState := ⟨$pc, $frame, stack, memory⟩))
  elabCommand (← `(attribute [local cil_loop_unfold] $name))

/-- Select an instruction explicitly, including a structural label in a multi-loop method.
    The requested instruction must exist and satisfy the supplied predicate. Given as
    `with frame, stack, memory`, the generated state fixes all three instead of taking the stack
    and memory as arguments. The generated state unfolds in the loop tactics in this scope. -/
syntax (docComment)? "bind_cutpoint " ident bracketedBinder* " := " term:max " at " term:max
  " matching " term:max " with " term ("," term "," term)? : command

elab_rules : command
  | `($[$doc:docComment]? bind_cutpoint $name $binders* := $body at $location matching
      $predicate with $frame $[, $stack, $memory]?) => do
    liftTermElabM do
      let selected ← Term.elabTermEnsuringType
        (← `(if ($body).code[$location]?.map $predicate = some true then 1 else 0))
        (some (mkConst ``Nat))
      Term.synthesizeSyntheticMVarsNoPostponing
      unless (← (Meta.evalNat (← Meta.reduce (← instantiateMVars selected))).run) == some 1 do
        throwError "Selected cutpoint must exist and match the instruction predicate"
    let pc := mkIdent (name.getId ++ `pc)
    let checked := mkIdent (name.getId ++ `checked)
    elabCommand (← `(@[cil_code] def $pc : Nat := $location))
    elabCommand (← `(theorem $checked :
      ($body).code[$pc]?.map $predicate = some true := by decide +kernel))
    elabCommand (← `(#print axioms $checked))
    elabCutpointState name binders pc frame stack memory doc

elab_rules : command
  | `($[$doc:docComment]? bind_cutpoint $name $binders* := $body matching $predicate
      with $frame $[, $stack, $memory]?) => do
    let pc := mkIdent (name.getId ++ `pc)
    let checked := mkIdent (name.getId ++ `checked)
    let location ← liftTermElabM do
      let count ← Term.elabTermEnsuringType (← `((($body).code.filter $predicate).length))
        (some (mkConst ``Nat))
      Term.synthesizeSyntheticMVarsNoPostponing
      unless (← (Meta.evalNat (← Meta.reduce (← instantiateMVars count))).run) == some 1 do
        throwError "Cutpoint must match exactly one instruction"
      let value ← Term.elabTermEnsuringType (← `(instructionLocation $body $predicate))
        (some (mkConst ``Nat))
      Term.synthesizeSyntheticMVarsNoPostponing
      let some location ← (Meta.evalNat (← Meta.reduce (← instantiateMVars value))).run
        | throwError "Cutpoint must reduce to an instruction index"
      return location
    elabCommand (← `(@[cil_code] def $pc : Nat := $(quote location)))
    elabCommand (← `(theorem $checked :
      ($body).code[$pc]?.map $predicate = some true ∧
        (($body).code.filter $predicate).length = 1 := by decide +kernel))
    elabCommand (← `(#print axioms $checked))
    elabCutpointState name binders pc frame stack memory doc

end CIL.Safety
