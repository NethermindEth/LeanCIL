import StrictBinding.PlatformType
import CIL.Extraction.Translation

/-!
# Instance fields of System.Object

Read the full identity of each platform scope from the certified method evidence. In each
corresponding image, find the root class by name and check the flags of every field it owns.
-/

namespace StrictBinding

open CIL.Extraction

/-- System.Object has no base type, and all its physically declared fields are static. -/
private def objectFields (image : PreparedImage) (row : Nat) : Except AuditError Unit := do
  let base ← image.layout.cellOfRow image.view Table.typeDef row typeDefExtendsColumn
  if base != 0 then throw (.invalidObjectDefinition image.identity)
  let (first, finish) ← platformFieldRange image row
  for field in [first:finish] do
    let flags ← image.layout.cellOfRow image.view Table.field field 0
    if flags &&& 0x10 == 0 then throw (.objectInstanceField image.identity field)

/-- The exact identities of the core scopes retained in one slice, including its primitive
    type scope. The identity includes version, culture and publisher. -/
private def objectScopes (slice : MetadataSlice) (ownCore : Bool) :
    Except MetadataError (List CIL.AssemblyName) := do
  let index ← slice.index
  let identity ← match ← index.corlibIdentity with
    | some name => pure name
    | none => if ownCore then slice.assembly.name
              else throw (.unsupportedAssemblyRef 0)
  let mut scopes := [identity]
  for (token, _) in slice.rows do
    if CIL.Extraction.metadataTableOf token == Table.assemblyRef then
      if ← index.coreAssemblyRef token then
        let scope ← index.referenceName token
        unless scopes.contains scope do scopes := scope :: scopes
  return scopes

/-- Every core scope used in every method's metadata has a pinned defining image.
    A slice without a core-library reference is its own core scope and must be a platform assembly.
    Only its image says so, and a slice whose image is not supplied leaves coverage incomplete. -/
def checkObjectFields (images : List PinnedImage) (evidence : List MethodEvidence) :
    Except AuditError Bool := do
  let prepared ← prepare images
  let mut scopes : Std.TreeSet CIL.AssemblyName := {}
  let mut complete := true
  for item in evidence do
    for slice in item.body.metadata.slices do
      let ownCore ←
        if slice.corlib != 0 then pure (some false)
        else (← suppliedBlock? prepared slice.assembly).mapM platformAssembly
      match ownCore with
      | none => complete := false
      | some ownCore =>
        let .ok names := objectScopes slice ownCore
          | throw (.invalidObjectScope (blockDisplay slice.assembly))
        for name in names do scopes := scopes.insert name
  if scopes.isEmpty && complete then throw (.invalidObjectScope "")
  for identity in scopes do
    let covered ← resolvePlatformType prepared "Object" .invalidObjectDefinition objectFields
      identity (prepared.length + 1)
    complete := complete && covered
  return complete

/-- Every supplied image agrees with the extraction about System.Object.
    `complete` records whether the images resolve every root class the certified methods select. -/
def ObjectFieldsChecked (images : List PinnedImage) (evidence : List MethodEvidence)
    (complete : Bool) : Prop :=
  (checkObjectFields images evidence).toOption = some complete

instance (images : List PinnedImage) (evidence : List MethodEvidence) (complete : Bool) :
    Decidable (ObjectFieldsChecked images evidence complete) := inferInstanceAs (Decidable (_ = _))

end StrictBinding
