import StrictBinding.Bind
import CIL.Safety.Execution
import CIL.Extraction.Translation

/-! Compare the publisher tokens in the certified metadata with the keys of the referenced images. -/

namespace StrictBinding

open CIL.Extraction

/-- The Assembly row supplies either a full publisher key or the empty unsigned identity. -/
def definitionKeyToken (image : PreparedImage) : Except AuditError (Option Nat) := do
  let cell := image.layout.cell image.view (tokenOf 0x20 1)
  pure (publisherToken (← image.layout.blobAt image.view (← cell 6)))

/-- A publisher token for an Assembly definition comes from hashing its full key blob. -/
theorem definitionKeyToken_signed {image : PreparedImage} {token : Nat}
    (verified : definitionKeyToken image = .ok (some token)) :
    ∃ offset key, image.layout.cell image.view (tokenOf 0x20 1) 6 = .ok offset ∧
      image.layout.blobAt image.view offset = .ok key ∧ key.isEmpty = false ∧
      token = CIL.Crypto.Sha1.keyToken key := by
  unfold definitionKeyToken at verified
  obtain ⟨offset, offsetRead, rest⟩ := CIL.Safety.except_bind_ok verified
  obtain ⟨key, keyRead, rest⟩ := CIL.Safety.except_bind_ok rest
  refine ⟨offset, key, offsetRead, keyRead, ?_⟩
  simp only [pure, Except.pure, Except.ok.injEq, publisherToken] at rest
  split at rest <;> simp_all

#print axioms definitionKeyToken_signed

/-- The key or eight-byte token stored in this image's AssemblyRef row. -/
private def referenceKeyToken (image : PreparedImage) (token : Nat) :
    Except AuditError (Option Nat) := do
  let cell := image.layout.cell image.view token
  let flags ← cell 4
  let key ← image.layout.blobAt image.view (← cell 5)
  assemblyKeyToken flags key

/-- Every carried AssemblyRef retains the physical row's key or token under its heap numbering.
    A carried row the image lacks is a mismatch at that image. -/
private def checkCarriedKeys (source : PreparedImage) (slice : MetadataSlice) :
    Except AuditError Unit := do
  let .ok index := slice.index | throw (.referenceKeyMismatch source.identity 0)
  for (token, _) in slice.rows do
    unless CIL.Extraction.metadataTableOf token == Table.assemblyRef do continue
    let .ok row := index.assemblyRef token | throw (.referenceKeyMismatch source.identity token)
    let .ok key := index.blob row.publicKeyOrToken
      | throw (.referenceKeyMismatch source.identity token)
    let .ok physical := referenceKeyToken source token
      | throw (.referenceKeyMismatch source.identity token)
    unless (← assemblyKeyToken row.flags key) == physical do
      throw (.referenceKeyMismatch source.identity token)

/-- Compare every carried AssemblyRef with the physical row in the image of its slice's assembly.
    That assembly need not be a pin, since a bound constructor carries its facade unpinned.
    Compare every AssemblyRef in each extraction pin with the definition in the supplied images.
    A missing image leaves coverage incomplete. A present image must agree even then. -/
def checkPublicKeys (images : List PinnedImage) (pins : List AssemblyPin)
    (evidence : List MethodEvidence) : Except AuditError Bool := do
  let prepared ← prepare images
  let mut complete := true
  for item in evidence do
    for slice in item.body.metadata.slices do
      let .ok identity := slice.assembly.name | throw .unnamedAssembly
      match prepared.find? (·.assembly == identity) with
      | none => complete := false
      | some source => checkCarriedKeys source slice
  let mut seen := false
  for pin in pins do
    match prepared.find? (·.assembly == pin.identity) with
    | none => complete := false
    | some source =>
      for i in [:source.layout.rowCount Table.assemblyRef] do
        seen := true
        let token ← checkedTokenOf Table.assemblyRef (i + 1) .rowOverflow
        let (reference, _) ← namedAssemblyAt source.view source.layout token 0
        -- An image that displays alike but names another assembly is refused, not skipped.
        match prepared.find? (·.assembly.spellsAlike reference) with
        | none => complete := false
        | some actual =>
          unless actual.assembly == reference do
            throw (.referenceScopeMismatch source.identity token)
  return seen && complete

/-- Every supplied image agrees with the publisher tokens the evidence carries and the pins name.
    Coverage requires a pin reference and images for all carried assemblies, pins and pin targets.
    A complete check reproduces each pin's reference tokens from the target definitions.
    A reference in an unpinned slice is checked only against its source row. -/
def PublicKeysChecked (images : List PinnedImage) (pins : List AssemblyPin)
    (evidence : List MethodEvidence) (complete : Bool) : Prop :=
  (checkPublicKeys images pins evidence).toOption = some complete

instance (images : List PinnedImage) (pins : List AssemblyPin) (evidence : List MethodEvidence)
    (complete : Bool) : Decidable (PublicKeysChecked images pins evidence complete) :=
  inferInstanceAs (Decidable (_ = _))

end StrictBinding
