import CIL.Extraction.SpanModels

/-!
# Array overloads of MemoryExtensions.AsSpan and AsMemory

The checked array element and the method's parameter types determine the writable view; a memory
is stored as the same view.
-/

namespace CIL.Extraction

/-- All array overloads belong to the same nongeneric type in System.Memory. -/
private def owner : TypeExpr := .atom spanMemoryScope "System.MemoryExtensions" .classType

/-- An array-overload family of `MemoryExtensions`, such as `AsSpan`: the method name and its
    spelling, the writable view it returns with that view's signature spelling, and the array
    elements it admits. -/
structure ArrayViewFamily where
  name : MetadataName
  spelling : String
  head : TypeExpr
  headSpelling : String
  admits : TypeExpr → Bool

/-- The number of int32 parameters determines which part of the array the call exposes. -/
private def signature (family : ArrayViewFamily) (range : ArraySpanRange) (element : TypeExpr) :
    OpenSignature :=
  let bounds := List.replicate (range.argumentCount - 1) (.primitive .int32)
  ⟨0x10, .apply family.head element, .array element :: bounds⟩

/-- The external identity retains the method type variable from the original MemberRef. -/
private def operand (family : ArrayViewFamily) (range : ArraySpanRange) : ModelOperand :=
  let parameters := ",".intercalate ("!!0[]" :: List.replicate (range.argumentCount - 1)
    "System.Int32")
  let target :=
    spelled!
      "{spanMemoryScope}::{family.headSpelling}<!!0> System.MemoryExtensions::{family.spelling}"
  .external (fun _ => signature family range (.parameter 0)) family.spelling
    (fun _ => spelled! "{target}({parameters})")

/-- Array storage excludes reference-bearing and byref-like elements from the checked view. -/
private def operation (range : ArraySpanRange) (reader : CallLayouts) (method : MethodRef) :
    Option MemoryOp := do
  let [element] := method.methodArguments | none
  let _ ← reader.storage (.array element)
  let width ← (reader.valueShape element).size?
  return .arraySpan (← arrayElementType element width) true range

/-- Only a static generic method with this closed array signature selects the overload. -/
private def overload (family : ArrayViewFamily) (range : ArraySpanRange) : ModelOverload :=
  { operand := operand family range
    accepts := fun method => match method.methodArguments with
      | [element] => !method.hasThis && method.genericArity == 1 && method.owner == owner &&
          family.admits element && method.name == family.name &&
          method.signature 0x10 == signature family range element
      | _ => false
    resolve := fun reader method => RuntimeModel.memory <$> operation range reader method }

/-- The reserved member admits the whole-array, start-index and counted overloads. -/
def arrayViewEntries (family : ArrayViewFamily) : List ModelEntry :=
  [{ opcode := .call, owner, name := family.name, ownsName := true,
     overloads := [.whole, .fromStart, .counted].map (overload family) }]

/-- Each selected array overload executes a checked memory operation. -/
theorem arrayViewEntries_yields (family : ArrayViewFamily) {property : RuntimeModel → Prop}
    (memory : ∀ op, property (.memory op)) :
    ∀ entry ∈ arrayViewEntries family, entry.Yields property := by
  intro entry member reader method model found
  simp only [arrayViewEntries, List.mem_singleton] at member
  subst entry
  obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨range, _, rfl⟩ := List.mem_map.mp (ModelEntry.select?_mem selected)
  change Option.map RuntimeModel.memory (operation range reader method) = some model at resolved
  obtain ⟨op, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
  exact memory op

#print axioms arrayViewEntries_yields

/-- `AsSpan` over any element array storage admits. -/
def asSpanEntries : List ModelEntry :=
  arrayViewEntries
    { name := name!"AsSpan", spelling := "AsSpan", head := spanHead true,
      headSpelling := "System.Span`1", admits := fun _ => true }

/-- Each selected `AsSpan` overload executes a checked memory operation. -/
theorem asSpanEntries_yields {property : RuntimeModel → Prop}
    (memory : ∀ op, property (.memory op)) :
    ∀ entry ∈ asSpanEntries, entry.Yields property :=
  arrayViewEntries_yields _ memory

#print axioms asSpanEntries_yields

end CIL.Extraction
