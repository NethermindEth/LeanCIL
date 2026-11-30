import CIL.Extraction.ModelTable
import CIL.Extraction.SpanCalls

/-!
# Exact ArrayPool runtime signatures

Only Shared, Rent and Return on closed primitive pools have models.
Rent and Return retain their virtual-call opcode and its receiver null check.
-/

namespace CIL.Extraction

/-- The reference-type constructor of the runtime's generic ArrayPool class. -/
def arrayPoolHead : TypeExpr := .objectConstructor runtimeScope "System.Buffers.ArrayPool`1"

/-- The metadata name of an admitted pool operation. -/
def _root_.CIL.ArrayPoolOperation.name : ArrayPoolOperation → MetadataName
  | .shared => name!"get_Shared"
  | .rent => name!"Rent"
  | .release => name!"Return"

/-- The exact declaration or closed signature of the selected operation. -/
def _root_.CIL.ArrayPoolOperation.signature (operation : ArrayPoolOperation) (element : TypeExpr) :
    OpenSignature :=
  match operation with
  | .shared => ⟨0, .apply arrayPoolHead element, []⟩
  | .rent => ⟨0x20, .array element, [.primitive .int32]⟩
  | .release => ⟨0x20, .void, [.array element, .primitive .boolean]⟩

/-- Pool calls bind the complete external operand, including its open owner parameter. -/
private def poolOperand (operation : ArrayPoolOperation) : ModelOperand :=
  let name := match operation with
    | .shared => "get_Shared" | .rent => "Rent" | .release => "Return"
  .external (fun _ => operation.signature (.ownerParameter 0)) name fun method => do
    let .apply _ (.primitive primitive) := method.owner | none
    let (result, parameters) := match operation with
      | .shared => ("System.Buffers.ArrayPool`1<!0>", "")
      | .rent => ("!0[]", "System.Int32")
      | .release => ("System.Void", "!0[],System.Boolean")
    return s!"{runtimeScope}::{result} System.Buffers.ArrayPool`1<{primitive.display}>::" ++
      s!"{name}({parameters})"

/-- The closed owner and complete signature select one supported primitive pool. -/
private def poolOverload (operation : ArrayPoolOperation) : ModelOverload :=
  { operand := poolOperand operation
    accepts := fun method => match method.owner with
      | .apply head element =>
        head == arrayPoolHead && (arrayPoolElement method.owner).isSome &&
          method.genericArity == 0 && method.methodArguments.isEmpty &&
          method.name == operation.name && method.hasThis == (operation != .shared) &&
          method.signature (if method.hasThis then 0x20 else 0) == operation.signature element
      | _ => false
    resolve := fun _ method => RuntimeModel.arrayPool operation <$> arrayPoolElement method.owner }

/-- Three exact pool members; custom pool construction and reference-bearing elements are absent. -/
def arrayPoolEntries : List ModelEntry :=
  [.shared, .rent, .release].map fun operation =>
    { opcode := if operation == .shared then .call else .callvirt
      owner := arrayPoolHead, name := operation.name, ownsName := true
      overloads := [poolOverload operation] }

/-- Every pool entry resolves only its checked operation and closed primitive element. -/
theorem arrayPoolEntries_yields {property : RuntimeModel → Prop}
    (pool : ∀ operation element, property (.arrayPool operation element)) :
    ∀ entry ∈ arrayPoolEntries, entry.Yields property := by
  intro entry member
  obtain ⟨operation, _, rfl⟩ := List.mem_map.mp member
  intro environment method model found
  obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
  have member := ModelEntry.select?_mem selected
  simp only [List.mem_singleton] at member
  subst row
  change (arrayPoolElement method.owner).map (RuntimeModel.arrayPool operation) = some model
    at resolved
  obtain ⟨element, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
  exact pool operation element

#print axioms arrayPoolEntries_yields

end CIL.Extraction
