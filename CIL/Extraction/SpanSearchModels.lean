import CIL.Extraction.SpanModels

/-!
# Byte span searches of MemoryExtensions

The single-value `IndexOfAnyExcept` overloads over byte spans run as a checked memory operation
that reads the whole span.
-/

namespace CIL.Extraction

/-- Both receiver overloads belong to the same nongeneric type in System.Memory. -/
private def owner : TypeExpr := .atom spanMemoryScope "System.MemoryExtensions" .classType

/-- The span and the excluded value share the method's single type variable. -/
private def signature (writable : Bool) (element : TypeExpr) : OpenSignature :=
  ⟨0x10, .primitive .int32, [.apply (spanHead writable) element, element]⟩

/-- The external identity retains the method type variable from the original MemberRef. -/
private def operand (writable : Bool) : ModelOperand :=
  let span := if writable then "System.Span`1" else "System.ReadOnlySpan`1"
  let target := s!"{spanMemoryScope}::System.Int32 System.MemoryExtensions::IndexOfAnyExcept"
  .external (fun _ => signature writable (.parameter 0)) "IndexOfAnyExcept"
    (fun _ => s!"{target}({span}<!!0>,!!0)")

/-- Only a static generic method closed over `byte` with this signature selects the overload. -/
private def overload (writable : Bool) : ModelOverload :=
  let byte := TypeExpr.primitive .byte
  { operand := operand writable
    accepts := fun method => method.methodArguments == [byte] && !method.hasThis &&
      method.genericArity == 1 && method.owner == owner &&
      method.name == name!"IndexOfAnyExcept" && method.signature 0x10 == signature writable byte
    resolve := fun _ _ => some (.memory .spanIndexOfAnyExcept) }

/-- The reserved member admits the readonly and writable byte span receivers. -/
def spanSearchEntries : List ModelEntry :=
  [{ opcode := .call, owner, name := name!"IndexOfAnyExcept", ownsName := true,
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
  cases resolved
  exact memory _

#print axioms spanSearchEntries_yields

end CIL.Extraction
