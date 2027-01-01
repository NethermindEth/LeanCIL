import Extracted
import CIL.Runtime.ProgramEntry
import CIL.Safety.Imports
import CIL.Safety.StepComposition

/-! One extraction in which two methods construct exceptions through two overloads. `Percent` raises
`ArgumentOutOfRangeException(string, string)` above 100 and otherwise calls `ThrowDestination`,
which raises `ArgumentException(string, string)`. Both run their CoreLib constructor bodies, and
each carries the dependency slices of its own overload. -/

namespace TwoOverloadsProof
open CIL CIL.Extraction CIL.Safety

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

/-- The two methods, by program slot. -/
private def percent := 0
private def helper := 1
/-- The pcs of the `newobj` and the `throw` of each method. -/
private def percentConstructs := 5
private def percentThrows := 6
private def helperConstructs := 2
private def helperThrows := 3
/-- The pc of the load on `Percent`'s path to the helper. -/
private def percentCalls := 7

private def entry? := Extracted.translation_valid.entry .net11WinX64
private def initial := (entry?.bind (·.initialMemory.toOption)).getD .empty
private def args (value : W32) : List Safety.Value := [.scalar (.i32 value)]
private def frame : Safety.Frame := ⟨initial.nextIdentity, [], [], 0, []⟩

/-- Run the fixture's entry from the comparison of its argument with 100 at `pc`. -/
private def resumed (pc : Nat) (value : W32) :=
  run Extracted.program 60 percent pc (args value) frame [] initial.enterActivation

private theorem compared :
    (fun value => invoke Extracted.program 63 percent (args value) initial) =
      fun value => run Extracted.program 61 percent 2 (args value) frame
        [.scalar (.i32 100), .scalar (.i32 value)] initial.enterActivation := by cil_kernel_rfl

private theorem outside :
    resumed 3 = fun _ => .error ⟨percent, percentThrows, .thrown .argumentOutOfRange⟩ := by
  cil_kernel_rfl

private theorem within :
    resumed percentCalls = fun _ => .error ⟨helper, helperThrows, .thrown .argument⟩ := by
  cil_kernel_rfl

/-- Every argument raises the exception of the overload its path constructs, at that method's
`throw`. -/
theorem outcome (value : W32) :
    invoke Extracted.program 63 percent (args value) initial =
      .error (if value ≤ 100 then ⟨helper, helperThrows, .thrown .argument⟩
        else ⟨percent, percentThrows, .thrown .argumentOutOfRange⟩) := by
  have taken : invoke Extracted.program 63 percent (args value) initial =
      resumed (if value ≤ 100 then percentCalls else 3) value := by
    rw [congrFun compared value]
    exact run_next (body := Extracted.method0) (op := .ble_un percentCalls)
      Extracted.program_method0 (by cil_kernel_rfl) rfl
  rw [taken]
  split
  · exact congrFun within value
  · exact congrFun outside value
#print axioms outcome

/-- The program slot of the constructor that `method` links its `newobj` at `pc` to, and the token
of the CoreLib definition in that slot. -/
private def constructor? (method pc : Nat) : Option (Nat × Nat) := do
  let (_, .object slot _ _ _) ← (← Extracted.program[method]?).links.find? (·.1 == pc) | none
  return (slot, (← Extracted.specializedMethods[slot]?).closed.token)

/-- Each construction links to its own overload's constructor among the definitions that follow the
two local methods. -/
theorem linked :
    constructor? percent percentConstructs =
      some (2, Runtime.Net11WinX64.Core.RangeCtor.definition.token) ∧
    constructor? helper helperConstructs =
      some (3, Runtime.Net11WinX64.Core.ArgumentCtor.definition.token) := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms linked

/-- Whether the helper's evidence passes its checks after changes to its body and its links. -/
private def accepts (body : BodyEvidence → BodyEvidence := id) (slot : Nat := 3) : Bool :=
  let relink := fun links : List (Nat × Link) => links.map fun
    | (pc, .object _ bases size fields) => (pc, Link.object slot bases size fields)
    | link => link
  match Extracted.methodEvidence[helper]? with
  | none => false
  | some item => ManagedPackage.rowValid Extracted.environment Extracted.assemblies
      Extracted.platformDefinitions Extracted.callableMethods
      ({ item with body := body item.body, links := relink item.links },
        { Extracted.method1 with links := relink Extracted.method1.links })

/-- Change each slice that the helper carries besides its own. -/
private def changed (change : MetadataSlice → MetadataSlice) (body : BodyEvidence) : BodyEvidence :=
  { body with metadata := { body.metadata with others := body.metadata.others.map change } }

/-- The helper's checks refuse a link to the other overload's constructor, a carried definition link
to another declaring type, and a changed CoreLib row. -/
theorem tampered :
    accepts = true ∧
    accepts (slot := 2) = false ∧
    accepts (changed fun slice => { slice with links := slice.links.map fun link =>
      { link with target := link.target + 1 } }) = false ∧
    accepts (changed fun slice => { slice with rows := slice.rows.map fun (token, bytes) =>
      (token, if token == Runtime.Net11WinX64.Core.ArgumentCtor.definition.token
        then bytes.set 8 2 else bytes) }) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cil_kernel_rfl
#print axioms tampered

/-- Whether the image of `overloads` binds the two methods' constructions. -/
private def binds (overloads : List (ExceptionType × List TypeExpr)) : Option (Bool × Bool) := do
  let image ← Runtime.Net11WinX64.ConstructorImage.of? overloads
  return ((image.bindCaller? 2 Extracted.method0SourceBody Extracted.method0SourceOriginal
      [percentConstructs]).isSome,
    (image.bindCaller? 2 Extracted.method1SourceBody Extracted.method1SourceOriginal
      [helperConstructs]).isSome)

private def rangeOverload : ExceptionType × List TypeExpr :=
  (.argumentOutOfRange, [messageParameter, messageParameter])
private def argumentOverload : ExceptionType × List TypeExpr :=
  (.argument, [messageParameter, messageParameter])

/-- One image binds both methods when it holds both overloads, in either order. Without the range
constructor it binds only the helper. -/
theorem bound :
    binds [rangeOverload, argumentOverload] = some (true, true) ∧
    binds [argumentOverload, rangeOverload] = some (true, true) ∧
    binds [argumentOverload] = some (false, true) := by
  refine ⟨?_, ?_, ?_⟩ <;> cil_kernel_rfl
#print axioms bound

/-- From the loader's memory, every input runs the constructor its path selects, and both
constructions are bound by checks that refuse another constructor, row or link. -/
theorem correctness :
    (entry?.map (·.methods) = some Extracted.program ∧
      entry?.map (·.initialMemory) = some (.ok initial)) ∧
    (∀ value : W32, invoke Extracted.program 63 percent (args value) initial =
      .error (if value ≤ 100 then ⟨helper, helperThrows, .thrown .argument⟩
        else ⟨percent, percentThrows, .thrown .argumentOutOfRange⟩)) ∧
    type_of% linked ∧ type_of% tampered ∧ type_of% bound :=
  ⟨⟨by cil_kernel_rfl, by cil_kernel_rfl⟩, outcome, linked, tampered, bound⟩
#print axioms correctness

end TwoOverloadsProof
