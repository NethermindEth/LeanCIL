import CIL.Extraction.ModelTable
import CIL.Extraction.ObjectConstruction
import CIL.Extraction.WideArithmetic
import CIL.Extraction.WideIntegers
import CIL.Extraction.VectorModels
import CIL.Extraction.HardwareModels
import CIL.Extraction.VectorHelpers
import CIL.Extraction.PlatformModels
import CIL.Extraction.ReferenceContentModels
import CIL.Extraction.GuardModels
import CIL.Extraction.CompareModels
import CIL.Extraction.NullableModels
import CIL.Extraction.MarshalModels
import CIL.Extraction.BinaryModels
import CIL.Extraction.BitModels
import CIL.Extraction.TruncatingConversions
import CIL.Extraction.UnsafeReinterpretations
import CIL.Extraction.UnsafeOffsets
import CIL.Extraction.UnsafeTransferModels
import CIL.Extraction.UnsafeBlocks
import CIL.Extraction.AsSpanModels
import CIL.Extraction.StaticSpanModel
import CIL.Extraction.SpanBulkModels
import CIL.Extraction.SequenceEqualModels
import CIL.Extraction.SpanSearchModels
import CIL.Extraction.SpanReverseModels
import CIL.Extraction.SpanConstructorModels
import CIL.Extraction.MemoryModels
import CIL.Extraction.ValueTupleModels
import CIL.Extraction.RuntimeTypeModels
import CIL.Extraction.ArrayPoolModels
import CIL.Extraction.ListModels
import CIL.Extraction.ArrayResultModels
import CIL.Extraction.StackProbeModel
import CIL.Extraction.StringModels

/-!
# Runtime model resolution

`runtimeModel` resolves calls and constructors by opcode and method. A modelled site keeps
its operand and has no link. The checked interpreter runs the model for that operand.
An unlinked method-token call that no model claims is refused.
-/

namespace CIL.Extraction

/-- The families registered in the runtime model table. -/
def modelFamilies : List (List ModelEntry) := [
  [objectConstructorEntry],
  runtimeTypeEntries,
  arrayPoolEntries,
  listEntries,
  arrayResultEntries,
  vectorEntries,
  vectorHelperEntries,
  hardwareEntries,
  integerMathEntries,
  wideArithmeticEntries,
  wideIntegerEntries,
  binaryEntries,
  bitEntries,
  truncatingEntries,
  unsafeEntries,
  platformEntries,
  referenceContentEntries,
  guardEntries,
  compareEntries,
  nullableEntries,
  marshalEntries,
  unsafeReinterpretEntries,
  unsafeReferenceEntries,
  unsafeOffsetEntries,
  unsafeTransferEntries,
  unsafeBlockEntries,
  spanEntries,
  asSpanEntries,
  [staticSpanEntry],
  spanBulkEntries,
  sequenceEqualEntries,
  spanSearchEntries,
  spanReverseEntries,
  spanConstructorEntries,
  memoryEntries,
  memoryConstructorEntries,
  asMemoryEntries,
  valueTupleEntries,
  [stackProbeEntry],
  [stringFillEntry],
]

/-- The runtime methods with a model. -/
def modelEntries : List ModelEntry :=
  modelFamilies.flatten

/-- The table of `modelEntries`. -/
def runtimeModels : ModelTable := model_table% modelEntries

/-- The runtime model a call under `opcode` to `method` stands for, if any. -/
def runtimeModel (environment : LayoutEnvironment) (opcode : CallOpcode) (method : MethodRef) :
    Option RuntimeModel :=
  runtimeModels.find environment opcode method

/-- Every hardware slot, exact or not, selects its own entry of the runtime table. -/
theorem runtimeModels_hardwareRegistered : HardwareRegistered runtimeModels :=
  .of_lookups (by cil_kernel_rfl)

#print axioms runtimeModels_hardwareRegistered

/-- Every hardware reference, DivRem among them, resolves through the rows of its own slot. -/
theorem runtimeModels_hardware (environment : LayoutEnvironment) (method : MethodRef)
    (member : hardwareCallFamily method = true) :
    runtimeModel environment .call method = hardwareModel environment method :=
  runtimeModels_hardwareRegistered.resolve environment method member

#print axioms runtimeModels_hardware

/-- Every exact hardware reference selects the operation of its own closed signature. -/
theorem runtimeModels_exactHardware (environment : LayoutEnvironment) (method : MethodRef)
    (member : exactCallFamily method = true) :
    runtimeModel environment .call method = exactIntrinsic method :=
  runtimeModels_hardwareRegistered.resolveExact environment method member

#print axioms runtimeModels_exactHardware

/-- The mechanism responsible for a method-token call site. -/
inductive SiteClaim where
  | link
  | model
  | refused
  deriving DecidableEq, Repr

/-- A link claims its pc first, followed by a model family or resolving overload. -/
def siteClaim (environment : LayoutEnvironment) (link : Option Link) (raw : RawInstruction)
    (claims : LayoutEnvironment → CallOpcode → MethodRef → Bool := runtimeModels.claims) :
    SiteClaim :=
  if !methodTokenCall raw.opcode then .refused else
  match raw.operand with
  | .call site =>
    if link.isSome then .link
    else if (callOpcode? raw.opcode).any (fun op => claims environment op site.method) then .model
    else .refused
  | _ => .refused

/-- A modelled opcode and method use the body's runtime environment and require no link. -/
def callModelled (body : Method) (site : CallOpcode × MethodRef) : Bool :=
  (runtimeModel body.environment site.1 site.2).isSome

private theorem rest_subset {entry : ModelEntry} {rest entries : List ModelEntry}
    (among : entry :: rest ⊆ entries) : rest ⊆ entries :=
  fun _ member => among (List.mem_cons_of_mem _ member)

private theorem first_mem {entry : ModelEntry} {rest entries : List ModelEntry}
    (among : entry :: rest ⊆ entries) : entry ∈ entries :=
  among List.mem_cons_self

open Lean Meta Elab Tactic in
/-- Proves that each literal table entry is one of `modelEntries`. The list is evaluated once;
    the memberships share the proofs that its tails are contained in it. -/
private def proveEntryMembership : TacticM Unit := do
  let type := mkConst ``ModelEntry
  let entries := mkConst ``modelEntries
  let cells ← literalCells entries
  let mut tails := #[mkApp (mkConst ``List.nil [0]) type]
  for cell in cells.reverse do
    tails := tails.push (mkApp3 (mkConst ``List.cons [0]) type cell tails.back!)
  let mut members : Std.HashMap Expr Expr := {}
  let mut among := mkApp2 (mkConst ``List.Subset.refl [0]) type entries
  for index in [:cells.size] do
    let cell := cells[index]!
    let rest := tails[cells.size - index - 1]!
    members := members.insert cell.consumeMData
      (mkApp4 (mkConst ``first_mem) cell rest entries among)
    among := mkApp4 (mkConst ``rest_subset) cell rest entries among
  for goal in ← getGoals do
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    unless target.isApp do throwError "expected entry membership: {target}"
    let entry := target.appArg!.consumeMData
    -- `simp` may have decided a condition inside an entry; its slot still names one cell.
    let same (cell : Expr) : MetaM Bool := do
      unless cell.getAppFn == entry.getAppFn do return false
      unsafe evalExpr Bool (mkConst ``Bool) (mkApp2 (mkConst ``ModelEntry.sameSlot) cell entry)
    let found ← match members.get? entry with
      | some member => pure (some member)
      | none => pure <| (← cells.findM? (same ·.consumeMData)).bind (members.get? ·.consumeMData)
    let some member := found | throwError "unregistered model entry: {entry}"
    goal.assign member
  setGoals []

/-- Every entry of the runtime table is one of `modelEntries`. -/
theorem runtimeModels_entries : ∀ group ∈ runtimeModels.toList, ∀ entry ∈ group.2,
    entry ∈ modelEntries := by
  simp (config := { zeta := false, beta := false, iota := false, proj := false }) only
    [runtimeModels, SearchTree.toList, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, true_and]
  repeat' first | (guard_target =ₛ True; exact True.intro) | (change _ ∧ _; constructor)
  run_tac proveEntryMembership

#print axioms runtimeModels_entries

/-- The tuple rows exhaust the aggregate constructors in the registered model families. -/
private theorem aggregateConstructors :
    modelEntries.filter (fun entry =>
      entry.opcode == .newobj && (entry.owner matches .aggregate ..)) = valueTupleEntries := by
  cil_kernel_rfl

#print axioms aggregateConstructors

/-- Every modelled construction of an aggregate uses the size of its indexed layout. -/
theorem runtimeModel_aggregate_size {environment : LayoutEnvironment} {method : MethodRef}
    {identity : String} {index : Nat} {model : RuntimeModel}
    (owner : method.owner = .aggregate identity index)
    (found : runtimeModel environment .newobj method = some model) :
    ∃ layout width arity, environment.layouts[index]? = some layout ∧
      model = .intrinsic (.scalar (.valueTuple width arity layout.layout.size)) arity := by
  obtain ⟨entry, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entries, filed, member⟩ := Option.bind_eq_some_iff.mp selected
  have listed := runtimeModels_entries _ (SearchTree.find?_mem_toList _ _ _ filed)
    entry (List.mem_of_find?_eq_some member)
  have matched := List.find?_some member
  simp only [Bool.and_eq_true, beq_iff_eq, owner, TypeExpr.genericHead] at matched
  have tuple : entry ∈ valueTupleEntries := by
    rw [← aggregateConstructors, List.mem_filter]
    refine ⟨listed, ?_⟩
    have head := matched.2
    rw [matched.1.2]
    repeat' first | (rw [head]; rfl) | split at head
  obtain ⟨element, width, arity, valid, rfl⟩ := valueTupleEntries_resolve tuple resolved
  rw [owner] at valid
  simp only [integerTupleResult, Bool.and_eq_true, Option.any_eq_true, layoutAt?_eq,
    callLayouts_environment, beq_iff_eq] at valid
  obtain ⟨layout, indexed, checked⟩ := valid.2
  exact ⟨layout, width, arity, indexed, by rw [checked.1.1.2]⟩

#print axioms runtimeModel_aggregate_size

/-- A model the runtime table gives has every property the models of each entry of
    `modelEntries` have, so adding an entry adds one case to such a proof. -/
theorem runtimeModel_yields {property : RuntimeModel → Prop}
    (every : ∀ entry ∈ modelEntries, entry.Yields property) {environment : LayoutEnvironment}
    {opcode : CallOpcode} {method : MethodRef} {model : RuntimeModel}
    (found : runtimeModel environment opcode method = some model) : property model :=
  ModelTable.find_yields (fun group listed entry member =>
    every entry (runtimeModels_entries group listed entry member)) found

#print axioms runtimeModel_yields

/-- The catalog used by extracted methods and the checked interpreter. -/
def runtimeCatalog : ModelCatalog := ⟨runtimeModels⟩

end CIL.Extraction
