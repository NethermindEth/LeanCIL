import Extracted
import LayoutImage
import StrictBinding.ImportedLayouts
import Tests.StrictBinding.Mutation

/-! Bind the unobserved fields after Packed.Count to their exact physical definitions. -/

namespace AggregateLayoutCases
open StrictBinding CIL.Extraction

/-- The implementation that declares Packed and both same-sized fields. -/
private def images : List PinnedImage := [⟨Extracted.assembly0Scope, LayoutImage.image⟩]

/-- An import selects its own ordering of the two nested structs followed by their owner. -/
private def slot (layouts : List RawLayout) : CIL.ImportSlot :=
  { identity := "Gates.Reader::ReadPacked(Gates.Packed&)", closureDigest := "",
    parameterCount := 1, hasThis := false, returnsValue := true,
    layouts := { published := layouts, actual := layouts } }

/-- The extracted fields include a pair of distinct struct indices and the enum's UInt16. -/
theorem extracted :
    Extracted.rawLayout2.fields.map (·.type) =
      [.signed16, .unsigned32, .aggregate 0, .aggregate 1, .unsigned16] ∧
    LayoutContentChecked images Extracted.rawLayouts [] true ∧
    ImportedLayoutsChecked images [slot Extracted.rawLayouts] true := by
  decide +kernel
#print axioms extracted

/-- Change only fields that the reader never loads, leaving Count at the same offset. -/
private def changeFields (change : List RawField → List RawField) : List RawLayout :=
  Extracted.rawLayouts.modify 2 fun layout => { layout with fields := change layout.fields }

/-- The owner must be identified, including when a child declaration is missing or ambiguous. -/
private def rejected (layouts : List RawLayout) : Bool :=
  Tests.StrictBinding.failsWith (checkLayoutContent images layouts [])
    (.layoutMismatch Extracted.rawLayout2.identity)

/-- Omission, reordering and a wrong enum storage type all contradict the physical field list. -/
theorem changedFields :
    rejected (changeFields (·.take 4)) ∧
    rejected (changeFields fun fields => fields.take 2 ++ (fields.drop 2).reverse) ∧
    rejected (changeFields fun fields => fields.modify 4 fun field =>
      { field with type := .signed16 }) := by
  decide +kernel
#print axioms changedFields

/-- Swapping same-sized children passes layout computation. The physical field list still
    distinguishes them, even when the indices are local to an import slot. -/
theorem childIndex :
    let left := Extracted.rawLayout0
    let right := Extracted.rawLayout1
    let owner := Extracted.rawLayout2
    let swapped := [right, left, owner]
    let corrected := { owner with fields := owner.fields.map fun field =>
      match field.type with
      | .aggregate index => { field with type := .aggregate (1 - index) }
      | _ => field }
    LayoutsValid swapped Extracted.computedLayouts .scalar ∧
    rejected [left, owner] ∧
    rejected [left, left, right, owner] ∧
    rejected swapped ∧
    Tests.StrictBinding.failsWith (checkImportedLayouts images [slot swapped])
      (.importedLayoutMismatch (slot swapped).identity owner.identity) ∧
    ImportedLayoutsChecked images [slot [right, left, corrected]] true := by
  decide +kernel
#print axioms childIndex

end AggregateLayoutCases
