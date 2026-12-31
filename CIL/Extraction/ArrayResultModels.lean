import CIL.Extraction.SpanModels

/-!
# Calls that return a fresh array

`Array.Empty<T>()` and `ToArray` on a span resolve for primitive elements with array storage.
Each keeps its call opcode and binds the exact System.Runtime declaration.
-/

namespace CIL.Extraction

/-- `System.Array`, the runtime class that declares the generic `Empty` method. -/
def arrayClass : TypeExpr := .atom runtimeScope "System.Array" .classType

/-- The signature of `Array.Empty<T>()` for an element. -/
private def emptySignature (element : TypeExpr) : OpenSignature := ⟨0x10, .array element, []⟩

/-- The signature of `ToArray` on a span of an element. -/
private def toArraySignature (element : TypeExpr) : OpenSignature := ⟨0x20, .array element, []⟩

/-- The array storage of the primitive element a closed `Array.Empty` call names. -/
private def emptyElement (method : MethodRef) : Option ArrayElement := do
  let [.primitive element] := method.methodArguments | none
  element.arrayElement?

/-- The array storage of the primitive element of the span a closed `ToArray` call copies. -/
private def toArrayElement (reader : CallLayouts) (method : MethodRef) : Option ArrayElement := do
  let .apply _ (.primitive element) := method.owner | none
  let _ ← reader.storage method.owner
  element.arrayElement?

/-- The static generic `Empty` binds its own declaration and one closed element. -/
private def emptyOverload : ModelOverload :=
  { operand := .external (fun _ => emptySignature (.parameter 0)) "Empty" fun _ =>
      some spelled! "{runtimeScope}::!!0[] System.Array::Empty()"
    accepts := fun method => match method.methodArguments with
      | [element] => method.owner == arrayClass && !method.hasThis && method.genericArity == 1 &&
          method.name == name!"Empty" && method.signature 0x10 == emptySignature element
      | _ => false
    resolve := fun _ method => RuntimeModel.emptyArray <$> emptyElement method }

/-- `ToArray` binds the declaration of its span owner and the owner's closed element. -/
private def toArrayOverload (writable : Bool) : ModelOverload :=
  { operand := .external (fun _ => toArraySignature (.ownerParameter 0)) "ToArray" fun method => do
      let .apply head element := method.owner | none
      let owner ← spanOwnerName? head
      let name ← spanElementName element
      return spelled! "{runtimeScope}::!0[] {owner}<{name}>::ToArray()"
    accepts := fun method => match method.owner with
      | .apply head element => head == spanHead writable && method.name == name!"ToArray" &&
          method.hasThis && method.genericArity == 0 && method.methodArguments.isEmpty &&
          method.signature 0x20 == toArraySignature element
      | _ => false
    resolve := fun reader method => RuntimeModel.spanToArray <$> toArrayElement reader method }

/-- `ToArray` on one span owner, whose name no other span member shares. -/
private def toArrayEntry (writable : Bool) : ModelEntry :=
  { opcode := .call, owner := spanHead writable, name := name!"ToArray", ownsName := true,
    overloads := [toArrayOverload writable] }

/-- `Array.Empty` and `ToArray` on both span owners each reserve their own table slot. -/
def arrayResultEntries : List ModelEntry :=
  [{ opcode := .call, owner := arrayClass, name := name!"Empty", ownsName := true,
     overloads := [emptyOverload] },
   toArrayEntry true, toArrayEntry false]

/-- Every resolved array result is an empty array or a span copy of a closed element. -/
theorem arrayResultEntries_yields {property : RuntimeModel → Prop}
    (empty : ∀ element, property (.emptyArray element))
    (copied : ∀ element, property (.spanToArray element)) :
    ∀ entry ∈ arrayResultEntries, entry.Yields property := by
  intro entry member
  simp only [arrayResultEntries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · intro reader method model found
    obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
    have listed := ModelEntry.select?_mem selected
    simp only [List.mem_singleton] at listed
    subst row
    obtain ⟨element, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
    exact empty element
  all_goals
    intro reader method model found
    obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
    have listed := ModelEntry.select?_mem selected
    simp only [toArrayEntry, List.mem_singleton] at listed
    subst row
    obtain ⟨element, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
    exact copied element

#print axioms arrayResultEntries_yields

end CIL.Extraction
