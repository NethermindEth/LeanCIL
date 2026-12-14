import CIL.Extraction.SpanModels

/-!
# MemoryExtensions.SequenceEqual over integer elements

For an integer element type, `IEquatable<T>.Equals` is bitwise equality, so comparing the two
views' bytes decides the call. Floating-point elements are excluded: `NaN` and signed zeros
compare by value, not by bits.
-/

namespace CIL.Extraction

/-- The overload belongs to a nongeneric type in System.Memory. -/
private def owner : TypeExpr := .atom spanMemoryScope "System.MemoryExtensions" .classType

/-- Both operands are read-only spans. C# 14 converts a writable receiver to a read-only span
    before the call, so the writable-receiver overload is not bound. -/
private def signature (element : TypeExpr) : OpenSignature :=
  ⟨0x10, .primitive .boolean, [.apply (spanHead false) element, .apply (spanHead false) element]⟩

/-- The external identity retains the method type variable from the original MemberRef. -/
private def operand : ModelOperand :=
  .external (fun _ => signature (.parameter 0)) "SequenceEqual" fun _ =>
    some s!"{spanMemoryScope}::System.Boolean System.MemoryExtensions::SequenceEqual\
      (System.ReadOnlySpan`1<!!0>,System.ReadOnlySpan`1<!!0>)"

/-- The integer element types whose equality is the equality of their bytes. -/
private def bitwiseEquatable : PrimitiveType → Bool
  | .char | .sbyte | .byte | .int16 | .uint16 | .int32 | .uint32 | .int64 | .uint64 => true
  | _ => false

/-- The comparison reads `width` bytes per element of each view. -/
private def operation (method : MethodRef) : Option MemoryOp := do
  let [.primitive element] := method.methodArguments | none
  _root_.guard (bitwiseEquatable element)
  return .spanEqual (← spanElementWidth (.primitive element))

/-- Only a static generic method with this closed signature selects the overload. -/
private def overload : ModelOverload :=
  { operand
    accepts := fun method => match method.methodArguments with
      | [element] => !method.hasThis && method.genericArity == 1 && method.owner == owner &&
          method.name == name!"SequenceEqual" && method.signature 0x10 == signature element
      | _ => false
    resolve := fun _ method => RuntimeModel.memory <$> operation method }

/-- The reserved member admits the overload over two read-only spans. -/
def sequenceEqualEntries : List ModelEntry :=
  [{ opcode := .call, owner, name := name!"SequenceEqual", ownsName := true,
     overloads := [overload] }]

/-- Each selected overload executes a checked memory operation. -/
theorem sequenceEqualEntries_yields {property : RuntimeModel → Prop}
    (memory : ∀ op, property (.memory op)) :
    ∀ entry ∈ sequenceEqualEntries, entry.Yields property := by
  intro entry member reader method model found
  simp only [sequenceEqualEntries, List.mem_singleton] at member
  subst entry
  obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
  obtain rfl := List.mem_singleton.mp (ModelEntry.select?_mem selected)
  obtain ⟨op, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
  exact memory op

#print axioms sequenceEqualEntries_yields

end CIL.Extraction
