import CIL.Extraction.ModelTable
import CIL.Extraction.SpanCalls

/-!
# Exact List runtime signatures

Only construction, `Count`, `Add`, the indexer and `Clear` on closed lists of primitive scalars
have models. The constructors keep `newobj`; the other members keep their virtual-call opcode
and its receiver null check. Every other member, and every other element type, is refused.
-/

namespace CIL.Extraction

/-- The reference-type constructor of the runtime's generic List class. -/
def listHead : TypeExpr := .objectConstructor collectionsScope listName

/-- The member name of a list operation, as metadata spells it. -/
def _root_.CIL.ListOperation.text : ListOperation → String
  | .create _ => ".ctor"
  | .count => "get_Count"
  | .add => "Add"
  | .get => "get_Item"
  | .set => "set_Item"
  | .clear => "Clear"

/-- The metadata name of a list operation. -/
def _root_.CIL.ListOperation.name : ListOperation → MetadataName
  | .create _ => name!".ctor"
  | .count => name!"get_Count"
  | .add => name!"Add"
  | .get => name!"get_Item"
  | .set => name!"set_Item"
  | .clear => name!"Clear"

/-- The instance signature of a list operation, with `element` for the list's type argument. -/
def _root_.CIL.ListOperation.signature (operation : ListOperation) (element : TypeExpr) :
    OpenSignature :=
  match operation with
  | .create capacity => ⟨0x20, .void, if capacity then [.primitive .int32] else []⟩
  | .count => ⟨0x20, .primitive .int32, []⟩
  | .add => ⟨0x20, .void, [element]⟩
  | .get => ⟨0x20, element, [.primitive .int32]⟩
  | .set => ⟨0x20, .void, [.primitive .int32, element]⟩
  | .clear => ⟨0x20, .void, []⟩

/-- The result and parameter texts of a list operation's runtime signature. -/
private def listSignatureText : ListOperation → String × String
  | .create capacity => ("System.Void", if capacity then "System.Int32" else "")
  | .count => ("System.Int32", "")
  | .add => ("System.Void", "!0")
  | .get => ("!0", "System.Int32")
  | .set => ("System.Void", "System.Int32,!0")
  | .clear => ("System.Void", "")

/-- List calls bind the complete external operand, including its open owner parameter. -/
private def listOperand (operation : ListOperation) : ModelOperand :=
  .external (fun _ => operation.signature (.ownerParameter 0)) operation.text fun method => do
    let .apply _ (.primitive primitive) := method.owner | none
    let (result, parameters) := listSignatureText operation
    return spelled! "{collectionsScope}::{result} System.Collections.Generic.List`1<\
      {primitive.display}>::{operation.text}({parameters})"

/-- The closed owner and complete signature select one supported primitive list member. -/
private def listOverload (operation : ListOperation) : ModelOverload :=
  { operand := listOperand operation
    accepts := fun method => match method.owner with
      | .apply head element =>
        head == listHead && (listElement method.owner).isSome &&
          method.genericArity == 0 && method.methodArguments.isEmpty &&
          method.name == operation.name && method.hasThis &&
          method.signature 0x20 == operation.signature element
      | _ => false
    resolve := fun _ method =>
      RuntimeModel.list operation method.owner <$> listElement method.owner }

/-- Two constructors and five members; comparer, collection and other members are absent. -/
def listEntries : List ModelEntry :=
  { opcode := .newobj, owner := listHead, name := name!".ctor", ownsName := true
    overloads := [listOverload (.create false), listOverload (.create true)] } ::
  [ListOperation.count, .add, .get, .set, .clear].map fun operation =>
    { opcode := .callvirt, owner := listHead, name := operation.name, ownsName := true
      overloads := [listOverload operation] }

/-- Every list entry resolves only a list operation on its closed owner and primitive element. -/
theorem listEntries_yields {property : RuntimeModel → Prop}
    (list : ∀ operation owner element, property (.list operation owner element)) :
    ∀ entry ∈ listEntries, entry.Yields property := by
  intro entry member environment method model found
  obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
  have rowMember := ModelEntry.select?_mem selected
  have listed : ∃ operation, row = listOverload operation := by
    simp only [listEntries, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at rowMember <;>
      first
        | exact ⟨_, rowMember⟩
        | (rcases rowMember with rfl | rfl <;> exact ⟨_, rfl⟩)
  obtain ⟨operation, rfl⟩ := listed
  change (listElement method.owner).map (RuntimeModel.list operation method.owner) = some model
    at resolved
  obtain ⟨element, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
  exact list operation method.owner element

#print axioms listEntries_yields

end CIL.Extraction
