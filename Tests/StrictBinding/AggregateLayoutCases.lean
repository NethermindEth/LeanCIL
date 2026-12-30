import Extracted
import LayoutImage
import StrictBinding.ImportedLayouts
import Tests.StrictBinding.Mutation

/-! Bind readonly and ordinary structs, including the unobserved fields after Packed.Count. -/

namespace AggregateLayoutCases
open StrictBinding CIL.Extraction

/-- The implementation that declares Packed and both same-sized fields. -/
private def pinned : PinnedImage := ⟨Extracted.assembly0Scope, LayoutImage.image⟩

/-- Both direct and imported layouts use the same physical assembly. -/
private def images : List PinnedImage := [pinned]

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

/-- Find a struct's CustomAttribute row by its declaration, including its enclosing type. -/
private def attributeToken (image : PreparedImage) (layout : RawLayout) : Option Nat := do
  let columns ← layout.declaration.mapM fun level => do
    pure [← level.typeNamespace.bytes?, ← level.name.bytes?]
  let some owner ← (enumDefinition? image 0 columns.flatten).toOption | none
  let table := 0x0c
  for index in [:image.layout.rowCount table] do
    let token := StrictBinding.tokenOf table (index + 1)
    if (← (image.layout.cell image.view token 0).toOption) == owner * 32 + 3 then return token
  none

/-- Left and Packed carry the marker. The equally sized Right has no type attribute. -/
private def markers : Option Bool := do
  let image ← (prepareOne pinned).toOption
  let left ← attributeToken image Extracted.rawLayout0
  let packed ← attributeToken image Extracted.rawLayout2
  let member ← (image.layout.cell image.view left 1).toOption
  return member == (← (image.layout.cell image.view packed 1).toOption) &&
    (attributeToken image Extracted.rawLayout1).isNone

/-- The ordinary layout is covered independently of the two readonly declarations. -/
theorem ordinaryLayout :
    markers = some true ∧ LayoutContentChecked images [Extracted.rawLayout1] [] true := by
  decide +kernel
#print axioms ordinaryLayout

/-- The physical checker must reject a bad marker on Left before comparing any other row. -/
private def markerRejected (bytes : ImageBytes) : Bool :=
  let left := Extracted.rawLayout0
  Tests.StrictBinding.failsWith (checkLayoutContent [{ pinned with image := bytes }] [left] [])
    (.layoutMismatch left.identity)

/-- Change the runtime version or remove HASTHIS from the marker's constructor signature. -/
private def lookalikes : Option Bool := do
  let image ← (prepareOne pinned).toOption
  let token ← attributeToken image Extracted.rawLayout0
  let coded ← (image.layout.cell image.view token 1).toOption
  let member := image.layout.cellOfRow image.view Table.memberRef (coded / 8)
  let parent ← (member 0).toOption
  let scope ← (image.layout.cellOfRow image.view Table.typeRef (parent / 8) 0).toOption
  let reference := StrictBinding.tokenOf Table.assemblyRef (scope / 4)
  let (version, _) ← (image.layout.cellAt reference 0).toOption
  let key ← (member 2).toOption
  let start := image.layout.pe.blobs.start + key
  let (prefixSize, _) ← (blobPrefix image.view start).toOption
  let foreign := { pinned with image := Tests.StrictBinding.flipByte pinned.image version 1 }
  let coverage := (checkLayoutContent [foreign] [Extracted.rawLayout0] []).toOption
  let control := (checkLayoutContent [foreign] [Extracted.rawLayout1] []).toOption
  return control == some true && coverage == some false &&
    markerRejected (Tests.StrictBinding.flipByte pinned.image (start + prefixSize) 0x20)

/-- A matching name alone cannot establish the marker's identity. -/
theorem exactConstructor : lookalikes = some true := by decide +kernel
#print axioms exactConstructor

/-- Give Packed's marker the same physical parent as Left's marker. -/
private def duplicateMarker : Option Bool := do
  let image ← (prepareOne pinned).toOption
  let left ← attributeToken image Extracted.rawLayout0
  let packed ← attributeToken image Extracted.rawLayout2
  let parent ← (image.layout.cell image.view left 0).toOption
  let (offset, width) ← (image.layout.cellAt packed 0).toOption
  return markerRejected (Tests.StrictBinding.writeImageBytes pinned.image offset
    (littleBytes width parent))

/-- Two identical markers on one declaration are invalid. -/
theorem duplicateRejected : duplicateMarker = some true := by decide +kernel
#print axioms duplicateRejected

/-- Replace the entire custom attribute blob while keeping its constructor reference. -/
private def replaceBlob (blob : List Nat) : Option Bool := do
  let image ← (prepareOne pinned).toOption
  let token ← attributeToken image Extracted.rawLayout0
  let key ← (image.layout.cell image.view token 2).toOption
  let start := image.layout.pe.blobs.start + key
  return markerRejected (Tests.StrictBinding.writeImageBytes pinned.image start
    (blob.length :: blob))

/-- Reject a wrong prolog, truncated payload or nonzero count of named arguments. -/
theorem malformedRejected :
    replaceBlob [0, 0, 0, 0] = some true ∧
    replaceBlob [1, 0, 0] = some true ∧
    replaceBlob [1, 0, 1, 0] = some true := by decide +kernel
#print axioms malformedRejected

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
