import CIL.Extraction.SpanModels

/-!
# In-place reversal of byte spans

`MemoryExtensions.Reverse` over a byte span runs as a checked memory operation.
It reads the whole span and writes its bytes back in reverse order.
-/

namespace CIL.Extraction

/-- The writable span is the only parameter, over the method's single type variable. -/
private def signature (element : TypeExpr) : OpenSignature :=
  ⟨0x10, .void, [.apply (spanHead true) element]⟩

/-- The external identity retains the method type variable from the original MemberRef. -/
private def operand : ModelOperand :=
  memoryExtensionsOperand "Reverse" signature
    spelled! "{spanMemoryScope}::System.Void System.MemoryExtensions::Reverse(System.Span`1<!!0>)"

/-- Only a static generic method closed over `byte` with this signature selects the overload. -/
private def overload : ModelOverload :=
  let byte := TypeExpr.primitive .byte
  { operand
    accepts := fun method => method.methodArguments == [byte] &&
      method.memoryExtension name!"Reverse" (signature byte)
    resolve := fun _ _ => some (.memory .spanReverse) }

/-- The reserved member admits the writable byte span receiver. -/
def spanReverseEntries : List ModelEntry :=
  [{ opcode := .call, owner := memoryExtensions, name := name!"Reverse", ownsName := true,
     overloads := [overload] }]

/-- The selected overload executes a checked memory operation. -/
theorem spanReverseEntries_yields {property : RuntimeModel → Prop}
    (memory : ∀ op, property (.memory op)) :
    ∀ entry ∈ spanReverseEntries, entry.Yields property := by
  intro entry member reader method model found
  simp only [spanReverseEntries, List.mem_singleton] at member
  subst entry
  obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
  obtain rfl := List.mem_singleton.mp (ModelEntry.select?_mem selected)
  cases resolved
  exact memory _

#print axioms spanReverseEntries_yields

end CIL.Extraction
