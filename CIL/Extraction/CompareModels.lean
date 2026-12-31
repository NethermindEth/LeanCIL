import CIL.Extraction.ModelTable

/-! `CompareTo(T)` on a primitive integer `T`, called on a reference to the receiver. -/

namespace CIL.Extraction

/-- The primitive integers with a modelled `CompareTo`: metadata name, width in bits and
    signedness. Native integers and `Char` are not modelled. -/
private def compareIntegers : List (PrimitiveType × String × Nat × Bool) := [
  (.sbyte, "System.SByte", 8, true), (.byte, "System.Byte", 8, false),
  (.int16, "System.Int16", 16, true), (.uint16, "System.UInt16", 16, false),
  (.int32, "System.Int32", 32, true), (.uint32, "System.UInt32", 32, false),
  (.int64, "System.Int64", 64, true), (.uint64, "System.UInt64", 64, false)]

/-- The instance declaration taking one value of the receiver's type and returning `int`. -/
private def compareSignature (type : PrimitiveType) : OpenSignature :=
  ⟨0x20, .primitive .int32, [.primitive type]⟩

/-- The row binds the exact `CompareTo(T)` member of the primitive; `CompareTo(object)` is not
    modelled. -/
private def compareEntry (type : PrimitiveType) (spelling : String) (width : Nat)
    (signed : Bool) : ModelEntry :=
  let target := spelled! "{runtimeScope}::System.Int32 {spelling}::CompareTo({spelling})"
  let row : ModelOverload :=
    { operand := .external (fun _ => compareSignature type) "CompareTo" (fun _ => some target)
      accepts := fun method => method.hasThis && method.genericArity == 0 &&
        method.methodArguments.isEmpty && method.signature 0x20 == compareSignature type
      resolve := fun _ _ => some (.memory (.primitiveCompare width signed)) }
  { opcode := .call, owner := .primitive type, name := name!"CompareTo", overloads := [row] }

/-- `CompareTo(T)` on each modelled primitive integer. -/
def compareEntries : List ModelEntry :=
  compareIntegers.map fun (type, spelling, width, signed) =>
    compareEntry type spelling width signed

/-- A comparison row resolves only to a checked memory operation. -/
private theorem compareEntry_yields {type spelling width signed}
    {property : RuntimeModel → Prop} (memory : ∀ operation, property (.memory operation)) :
    (compareEntry type spelling width signed).Yields property := by
  intro reader method model found
  simp only [ModelEntry.resolve, compareEntry, ModelEntry.select?, ModelEntry.select?.select]
    at found
  split at found
  all_goals simp_all
  all_goals subst found; exact memory _

#print axioms compareEntry_yields

/-- Each comparison transports and executes as its checked memory operation. -/
theorem compareEntries_yields {property : RuntimeModel → Prop}
    (memory : ∀ operation, property (.memory operation)) :
    ∀ entry ∈ compareEntries, entry.Yields property := by
  intro entry listed
  obtain ⟨⟨type, spelling, width, signed⟩, _, rfl⟩ := List.mem_map.mp listed
  exact compareEntry_yields memory

#print axioms compareEntries_yields

end CIL.Extraction
