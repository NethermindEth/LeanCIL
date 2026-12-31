import CIL.Extraction.SpanModels

/-!
# Integer span searches of MemoryExtensions

The single-value `IndexOfAnyExcept` overloads over integer spans run as a checked memory operation.
It reads the whole span.
For an integer element type, `IEquatable<T>.Equals` is bitwise equality.
The search therefore compares the bytes of each element with those of the value.
-/

namespace CIL.Extraction

/-- The span and the excluded value share the method's single type variable. -/
private def signature (writable : Bool) (element : TypeExpr) : OpenSignature :=
  ⟨0x10, .primitive .int32, [.apply (spanHead writable) element, element]⟩

/-- The external identity retains the method type variable from the original MemberRef. -/
private def operand (writable : Bool) : ModelOperand :=
  let span := if writable then "System.Span`1" else "System.ReadOnlySpan`1"
  let target := spelled! "{spanMemoryScope}::System.Int32 System.MemoryExtensions::IndexOfAnyExcept"
  memoryExtensionsOperand "IndexOfAnyExcept" (signature writable)
    spelled! "{target}({span}<!!0>,!!0)"

/-- The search reads `width` bytes per element of the view. -/
private def operation (method : MethodRef) : Option MemoryOp := do
  let [.primitive element] := method.methodArguments | none
  _root_.guard (bitwiseEquatable element)
  return .spanIndexOfAnyExcept (← spanElementWidth (.primitive element))

/-- Only a static generic method with this closed signature selects the overload. -/
private def overload (writable : Bool) : ModelOverload :=
  { operand := operand writable
    accepts := fun method => match method.methodArguments with
      | [element] => method.memoryExtension name!"IndexOfAnyExcept" (signature writable element)
      | _ => false
    resolve := fun _ method => RuntimeModel.memory <$> operation method }

/-- The reserved member admits the readonly and writable span receivers. -/
def spanSearchEntries : List ModelEntry :=
  [{ opcode := .call, owner := memoryExtensions, name := name!"IndexOfAnyExcept", ownsName := true,
     overloads := [false, true].map overload }]

/-- Each selected search overload executes a checked memory operation. -/
theorem spanSearchEntries_yields {property : RuntimeModel → Prop}
    (memory : ∀ op, property (.memory op)) :
    ∀ entry ∈ spanSearchEntries, entry.Yields property := by
  intro entry member reader method model found
  simp only [spanSearchEntries, List.mem_singleton] at member
  subst entry
  obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨writable, _, rfl⟩ := List.mem_map.mp (ModelEntry.select?_mem selected)
  obtain ⟨operation, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
  exact memory operation

#print axioms spanSearchEntries_yields

end CIL.Extraction
