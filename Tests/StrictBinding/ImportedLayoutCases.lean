import Extracted
import LayoutImage
import StrictBinding.ImportedLayouts
import Tests.StrictBinding.Mutation

/-! Physical and imported layout checks of scalar structs in the compiled DeepCli.Layouts. -/

namespace ImportedLayoutCases
open StrictBinding CIL.Extraction

/-- The compiled assembly under the identity the extraction records for it. -/
private def images : List PinnedImage := [⟨Extracted.assembly0Scope, LayoutImage.image⟩]

/-- The import identity that names the slot in a refusal. -/
private def slotIdentity := "Gates.Reader::Read(Gates.Overlay&)"

/-- A slot that selected `layouts` from the compiled implementation. -/
private def slot (layouts : List RawLayout) : CIL.ImportSlot :=
  { identity := slotIdentity, closureDigest := "", parameterCount := 1, hasThis := false,
    returnsValue := true, layouts := { published := layouts, actual := layouts } }

/-- Check one slot whose every selected row is the extracted row after `forge`. -/
private def check (forge : RawLayout → RawLayout) :=
  checkImportedLayouts images [slot (Extracted.rawLayouts.map forge)]

/-- Whether the check refused a selected row of the slot as different from the image. -/
private def refused (result : Except AuditError Bool) : Bool :=
  match result with
  | .error (.importedLayoutMismatch slot _) => slot == slotIdentity
  | _ => false

/-- The rows the extractor read from the image are the image's. -/
theorem extracted : ImportedLayoutsChecked images [slot Extracted.rawLayouts] true := by
  decide +kernel
#print axioms extracted

/-- The unused Stamp field and the layout flags must match the same physical rows as Value. -/
theorem rawOverlay :
    let row := Extracted.rawLayout0
    let rejects := fun layout => Tests.StrictBinding.failsWith
      (checkLayoutContent images [layout] []) (.layoutMismatch row.identity)
    LayoutContentChecked images [row] [] true ∧
    rejects { row with fields := row.fields.take 2 } ∧
    rejects { row with fields := row.fields.reverse } ∧
    rejects { row with fields := row.fields.modify 2 fun field =>
      { field with offset := some 12 } } ∧
    rejects { row with packing := 8 } ∧
    rejects { row with declaredSize := 32 } ∧
    rejects { row with explicit := false } := by
  decide +kernel
#print axioms rawOverlay

/-- A forged offset, size, packing or layout kind is refused for its slot; a row of an unpinned
    scope or a slot without rows leaves coverage partial. -/
theorem forged :
    refused (check fun layout => { layout with
      fields := layout.fields.map fun field => { field with offset := field.offset.map (· + 4) } }) ∧
    refused (check fun layout => { layout with declaredSize := layout.declaredSize + 8 }) ∧
    refused (check fun layout => { layout with packing := 8 }) ∧
    refused (check fun layout => { layout with explicit := !layout.explicit }) ∧
    (check fun layout => { layout with identity := "Other, Version=1.0.0.0::Missing" }).toOption =
      some false ∧
    (checkImportedLayouts images [slot []]).toOption = some false := by decide +kernel
#print axioms forged

/-- Tagged implements IMarker. Its published row contains only the physical layout. -/
private def tagged : RawLayout := {
  identity := Extracted.assembly0Scope ++ "::Gates.Tagged"
  declaration := [⟨name!"Gates", name!"Tagged"⟩]
  explicit := false, packing := -1, declaredSize := -1, fields := [⟨.signed32, none⟩] }

/-- The imported row omits the interface. A direct row still requires interface evidence. -/
theorem publishedFields :
    let stated := { tagged with interfaces := [Extracted.assembly0Scope ++ "::Gates.IMarker"] }
    LayoutContentChecked images [tagged] [] false ∧
    LayoutContentChecked images [stated] [] false ∧
    ImportedLayoutsChecked images [slot [tagged]] true ∧
    refused (checkImportedLayouts images [slot [stated]]) ∧
    refused (checkImportedLayouts images [slot [{ tagged with fields := [] }]]) := by
  decide +kernel
#print axioms publishedFields

/-- A field selects Tagged by its slot-local index. An unsupported attribute on a struct
    with interfaces still leaves coverage partial. -/
theorem publishedNested :
    let outer := { tagged with
      identity := Extracted.assembly0Scope ++ "::Gates.Envelope"
      declaration := [⟨name!"Gates", name!"Envelope"⟩]
      fields := [⟨.aggregate 0, none⟩] }
    let legacy := { tagged with
      identity := Extracted.assembly0Scope ++ "::Gates.Legacy"
      declaration := [⟨name!"Gates", name!"Legacy"⟩] }
    let claimed := { legacy with interfaces := [Extracted.assembly0Scope ++ "::Gates.IMarker"] }
    ImportedLayoutsChecked images [slot [tagged, outer]] true ∧
    refused (checkImportedLayouts images [slot [tagged, { outer with
      fields := [⟨.aggregate 1, none⟩] }]]) ∧
    ImportedLayoutsChecked images [slot [legacy]] false ∧
    refused (checkImportedLayouts images [slot [claimed]]) := by
  decide +kernel
#print axioms publishedNested

/-- The fixture has a multi-byte repeat count and one signed 32-bit field. -/
private def buffer : RawLayout := {
  identity := Extracted.assembly0Scope ++ "::Gates.Buffer"
  declaration := [⟨name!"Gates", name!"Buffer"⟩]
  explicit := false, packing := -1, declaredSize := -1
  inlineLength := some 513, fields := [⟨.signed32, none⟩] }

/-- The pinned assembly containing Buffer, Pair and Other. -/
private def pinned : PinnedImage := ⟨Extracted.assembly0Scope, LayoutImage.image⟩

/-- Buffer's repeat count is covered both directly and through import slots. -/
theorem inlineCoverage :
    LayoutContentChecked images [buffer] [] true ∧
    ImportedLayoutsChecked images [slot [buffer]] true ∧
    LayoutContentChecked images [{ buffer with
      identity := Extracted.assembly0Scope ++ "::Gates.Other"
      declaration := [⟨name!"Gates", name!"Other"⟩], inlineLength := none }] [] false := by
  decide +kernel
#print axioms inlineCoverage

/-- A forged count, a missing count and a different element type all contradict the image. -/
theorem inlineClaims :
    let rejects := fun layout => Tests.StrictBinding.failsWith
      (checkLayoutContent images [layout] []) (.layoutMismatch buffer.identity)
    rejects { buffer with inlineLength := some 1 } ∧
    rejects { buffer with inlineLength := none } ∧
    rejects { buffer with fields := [⟨.signed16, none⟩] } := by decide +kernel
#print axioms inlineClaims

/-- Find the CustomAttribute token for a named struct without relying on compiler row order. -/
private def attributeToken (image : PreparedImage) (name : String) : Option Nat := do
  let some owner ← (enumDefinition? image 0 [bytesOf "Gates", bytesOf name]).toOption | none
  let table := 0x0c
  for index in [:image.layout.rowCount table] do
    let token := StrictBinding.tokenOf table (index + 1)
    if (← (image.layout.cell image.view token 0).toOption) == owner * 32 + 3 then return token
  none

/-- Keep the attribute name but change its constructor parameter or AssemblyRef version. -/
private def lookalikes : Option Bool := do
  let image ← (prepareOne pinned).toOption
  let token ← attributeToken image "Buffer"
  let coded ← (image.layout.cell image.view token 1).toOption
  let member := image.layout.cellOfRow image.view Table.memberRef (coded / 8)
  let key ← (member 2).toOption
  let start := image.layout.pe.blobs.start + key
  let (prefixSize, length) ← (blobPrefix image.view start).toOption
  let parent ← (member 0).toOption
  let scope ← (image.layout.cellOfRow image.view Table.typeRef (parent / 8) 0).toOption
  let reference := StrictBinding.tokenOf Table.assemblyRef (scope / 4)
  let (version, _) ← (image.layout.cellAt reference 0).toOption
  let uncovered := fun offset =>
    let changed := Tests.StrictBinding.flipByte pinned.image offset 1
    (checkLayoutContent [{ pinned with image := changed }] [buffer] []).toOption == some false
  return uncovered (start + prefixSize + length - 1) && uncovered version

/-- A UInt32 parameter or a different runtime version leaves the layout uncovered. -/
theorem exactConstructor : lookalikes = some true := by decide +kernel
#print axioms exactConstructor

/-- Reject malformed attributes before comparing the physical count with any emitted claim. -/
private def mismatch (bytes : ImageBytes) : Option Bool := do
  let image ← (prepareOne { pinned with image := bytes }).toOption
  return Tests.StrictBinding.failsWith
    (physicalLayout [image] [buffer] buffer.identity buffer.declaration)
    (.layoutMismatch buffer.identity)

/-- Move another type's attribute onto Buffer, keeping its constructor and payload. -/
private def moveAttribute (owner : String) : Option ImageBytes := do
  let image ← (prepareOne pinned).toOption
  let first ← attributeToken image "Buffer"
  let second ← attributeToken image owner
  let parent ← (image.layout.cell image.view first 0).toOption
  let (offset, width) ← (image.layout.cellAt second 0).toOption
  return Tests.StrictBinding.writeImageBytes pinned.image offset (littleBytes width parent)

/-- Two candidate lengths for one TypeDef cannot give complete coverage. -/
theorem duplicateRejected : (moveAttribute "Pair").bind mismatch = some true := by
  decide +kernel
#print axioms duplicateRejected

/-- Replace the complete argument blob, retaining the assembly identity and attribute row. -/
private def withBlob (bytes : ImageBytes) (blob : List Nat) : Option ImageBytes := do
  let image ← (prepareOne { pinned with image := bytes }).toOption
  let token ← attributeToken image "Buffer"
  let key ← (image.layout.cell image.view token 2).toOption
  let start := image.layout.pe.blobs.start + key
  return Tests.StrictBinding.writeImageBytes bytes start (blob.length :: blob)

/-- Whether the changed argument blob causes a physical layout mismatch. -/
private def replaceBlob (blob : List Nat) : Option Bool :=
  (withBlob pinned.image blob).bind mismatch

/-- An unrelated attribute leaves a valid layout uncovered but cannot hide an invalid count. -/
private def mixedAttributes : Option Bool := do
  let valid ← moveAttribute "Other"
  let invalid ← withBlob valid [1, 0, 0, 0, 0, 0, 0, 0]
  let direct := fun bytes => checkLayoutContent [{ pinned with image := bytes }] [buffer] []
  let imported := fun bytes =>
    checkImportedLayouts [{ pinned with image := bytes }] [slot [buffer]]
  let rejects := fun (result : Except AuditError Bool) =>
    Tests.StrictBinding.failsWith result (.layoutMismatch buffer.identity)
  return (direct valid).toOption == some false && (imported valid).toOption == some false &&
    rejects (direct invalid) && rejects (imported invalid)

/-- Direct and imported rows both reject a malformed InlineArray beside Obsolete. -/
theorem mixedAttributesChecked : mixedAttributes = some true := by decide +kernel
#print axioms mixedAttributesChecked

/-- Neither zero nor a negative signed count can be used as a repeat count. -/
theorem nonpositiveRejected :
    replaceBlob [1, 0, 0, 0, 0, 0, 0, 0] = some true ∧
    replaceBlob [1, 0, 1, 2, 0, 128, 0, 0] = some true := by decide +kernel
#print axioms nonpositiveRejected

/-- A wrong prolog, a missing byte or a nonzero named-argument count invalidates the blob. -/
theorem malformedRejected :
    replaceBlob [0, 0, 1, 2, 0, 0, 0, 0] = some true ∧
    replaceBlob [1, 0, 1, 2, 0, 0, 0] = some true ∧
    replaceBlob [1, 0, 1, 2, 0, 0, 1, 0] = some true := by decide +kernel
#print axioms malformedRejected

end ImportedLayoutCases
