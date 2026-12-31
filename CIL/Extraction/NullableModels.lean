import CIL.Extraction.ModelTable

/-!
# `Nullable<T>` members

The members of `Nullable<T>` over an integer or Boolean `T`, called on a reference to the struct
as the compiler passes it, and its constructor under `newobj`. Each row binds the exact external
member and resolves to `MemoryOp.nullable` at the element's width and signedness.
-/

namespace CIL.Extraction

/-- The generic definition that declares every modelled member. -/
private def nullableHead : TypeExpr := .constructor runtimeScope "System.Nullable`1"

/-- An element type with modelled members: its metadata name, width in bytes and signedness. -/
private def nullableElement? : TypeExpr → Option (String × Nat × Bool)
  | .primitive .boolean => some ("System.Boolean", 1, false)
  | .primitive .byte => some ("System.Byte", 1, false)
  | .primitive .sbyte => some ("System.SByte", 1, true)
  | .primitive .int16 => some ("System.Int16", 2, true)
  | .primitive .uint16 => some ("System.UInt16", 2, false)
  | .primitive .int32 => some ("System.Int32", 4, true)
  | .primitive .uint32 => some ("System.UInt32", 4, false)
  | .primitive .int64 => some ("System.Int64", 8, true)
  | .primitive .uint64 => some ("System.UInt64", 8, false)
  | _ => none

/-- The metadata name of the member that runs `operation`. -/
private def memberName : CIL.NullableOperation → String
  | .hasValue => "get_HasValue"
  | .value => "get_Value"
  | .valueOrDefault | .valueOr => "GetValueOrDefault"
  | .construct | .create => ".ctor"

/-- The instance declaration over `element`: `.ownerParameter 0` for the open declaration, the
    closed element for the reference. -/
private def memberSignature (operation : CIL.NullableOperation) (element : TypeExpr) :
    OpenSignature :=
  match operation with
  | .hasValue => ⟨0x20, .primitive .boolean, []⟩
  | .value | .valueOrDefault => ⟨0x20, element, []⟩
  | .valueOr => ⟨0x20, element, [element]⟩
  | .construct | .create => ⟨0x20, .void, [element]⟩

/-- The checked operation at the width and signedness of the reference's element. -/
private def memberOperation (operation : CIL.NullableOperation) (method : MethodRef) :
    Option MemoryOp := do
  let .apply _ element := method.owner | none
  let (_, width, signed) ← nullableElement? element
  return .nullable operation width signed

/-- The row binds the member's open declaration and exact external target. -/
private def memberOverload (operation : CIL.NullableOperation) : ModelOverload :=
  { operand := .external (fun _ => memberSignature operation (.ownerParameter 0))
      (memberName operation) fun method => do
        let .apply _ element := method.owner | none
        let (name, _, _) ← nullableElement? element
        let (result, parameters) := match operation with
          | .hasValue => ("System.Boolean", "")
          | .value | .valueOrDefault => ("!0", "")
          | .valueOr => ("!0", "!0")
          | .construct | .create => ("System.Void", "!0")
        return spelled! "{runtimeScope}::{result} System.Nullable`1<{name}>::{memberName operation}\
          ({parameters})"
    accepts := fun method => match method.owner with
      | .apply head element =>
        head == nullableHead && method.hasThis && method.genericArity == 0 &&
          method.methodArguments.isEmpty &&
          method.signature 0x20 == memberSignature operation element
      | _ => false
    resolve := fun _ method => RuntimeModel.memory <$> memberOperation operation method }

/-- `get_HasValue`, `get_Value`, both `GetValueOrDefault` overloads and the constructor, run in
    place under `call` and as a new value under `newobj`. -/
def nullableEntries : List ModelEntry := [
  { opcode := .call, owner := nullableHead, name := name!"get_HasValue", ownsName := true,
    overloads := [memberOverload .hasValue] },
  { opcode := .call, owner := nullableHead, name := name!"get_Value", ownsName := true,
    overloads := [memberOverload .value] },
  { opcode := .call, owner := nullableHead, name := name!"GetValueOrDefault", ownsName := true,
    overloads := [memberOverload .valueOrDefault, memberOverload .valueOr] },
  { opcode := .call, owner := nullableHead, name := name!".ctor", ownsName := true,
    overloads := [memberOverload .construct] },
  { opcode := .newobj, owner := nullableHead, name := name!".ctor", ownsName := true,
    overloads := [memberOverload .create] }]

/-- Each `Nullable<T>` row resolves only to a checked memory operation. -/
theorem nullableEntries_yields {property : RuntimeModel → Prop}
    (memory : ∀ operation, property (.memory operation)) :
    ∀ entry ∈ nullableEntries, entry.Yields property := by
  intro entry member reader method model found
  obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
  have listed := ModelEntry.select?_mem selected
  have overload : ∃ operation, row = memberOverload operation := by
    simp only [nullableEntries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    all_goals first
      | exact ⟨_, listed⟩
      | (rcases listed with listed | listed <;> exact ⟨_, listed⟩)
  obtain ⟨operation, rfl⟩ := overload
  obtain ⟨result, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
  exact memory result

#print axioms nullableEntries_yields

end CIL.Extraction
