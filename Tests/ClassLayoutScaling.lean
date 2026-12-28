import CIL.Extraction.MetadataBinding
import Lean

/-! Kernel cost of indexing a class's layout declarations and finding every struct field. -/

namespace Tests.ClassLayoutScaling

open CIL CIL.Extraction

/-- Distinct two-letter names keep the signature width fixed across all three sizes. -/
private def fieldType (index : Nat) : String :=
  let alphabet := 26
  let first := 'A'.toNat
  String.ofList [Char.ofNat (first + index / alphabet), Char.ofNat (first + index % alphabet)]

/-- Each field has its own declaration. The check includes building the index, selecting
    fields from their resolved signatures and checking every claimed layout index. -/
private def checkFields (count : Nat) : Bool :=
  let indices := List.range count
  let scope := bytesOf "Fixture"
  let rows : List LayoutIdentity := indices.map fun index =>
    let name := fieldType index
    ⟨"Fixture::" ++ name, (ClassName.ofText name).levels, none⟩
  let frame : CIL.Extraction.Frame := {
    corlib := none, anchor := scope, arity := 0, ownerArity := 0
    layoutDeclarations := some rows.toArray }
  let fields : List (Nat × ResolvedType) := indices.map fun index =>
    let name := bytesOf (fieldType index)
    (index, .named { scope, name, parts := [[], name], kind := .valueType, pinned := true })
  let listed : List (Nat × TypeExpr × Nat) := indices.map fun index =>
    (index, .aggregate ("Fixture::" ++ fieldType index) index, 4)
  (frame.classLayouts scope).structFieldsMatch fields listed

set_option maxRecDepth 32768 in
open Lean Elab Command Meta in
run_cmd do
  let maxFourfoldGrowth := 8
  let mut previous := 0
  for count in [16, 64, 256] do
    let (claim, proof) ← liftTermElabM do
      let claim ← mkEq (mkApp (mkConst ``checkFields) (mkNatLit count)) (mkConst ``Bool.true)
      pure (claim, ← mkEqRefl (mkConst ``Bool.true))
    let start ← IO.getNumHeartbeats
    match Kernel.check (← getEnv) {} (Expr.letE `checked claim proof (.bvar 0) false) with
    | .error error => throwKernelException error
    | .ok _ => pure ()
    let cost := (← IO.getNumHeartbeats) - start
    if previous != 0 && cost > previous * maxFourfoldGrowth then
      throwError "Class layout checks grew from {previous} to {cost} for 4× the fields and layouts"
    logInfo m!"Class layouts: {count} fields and layouts, {cost} kernel heartbeats"
    previous := cost

end Tests.ClassLayoutScaling
