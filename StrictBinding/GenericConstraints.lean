import StrictBinding.PlatformKinds
import StrictBinding.Sorted
import CIL.Extraction.Translation

/-! Check generic parameter declarations and the direct interfaces used to satisfy them
against the GenericParam, GenericParamConstraint and InterfaceImpl tables in pinned images. -/

namespace StrictBinding

open CIL.Extraction

/-- CLI InterfaceImpl table number. -/
private def interfaceImplTable := 0x09
/-- CLI GenericParamConstraint table number. -/
private def constraintTable := 0x2C

/-- Resolve the TypeDefOrRef coded index used in a constraint or InterfaceImpl row. -/
private def constraintTarget (image : PreparedImage) (coded : Nat) : Except AuditError Nat := do
  let some table := typeDefOrRefTags[coded % 4]? | throw (.constraintMismatch coded)
  let token ← checkedTokenOf table (coded / 4) .rowOverflow
  let _ ← image.layout.rowAt token
  return token

/-- Full assembly identity recorded in the physical AssemblyRef. -/
def referenceIdentity (image : PreparedImage) (token : Nat) :
    Except AuditError String := do
  let text ← assemblyIdentityAt image.view image.layout token 0
  return String.ofList (text.map Char.ofNat)

/-- The defining core library or the unique trusted core AssemblyRef used by implicit
    signature primitives. A module can have primitive signatures without a System.Object TypeRef. -/
def primitiveScope (image : PreparedImage) : Except AuditError String := do
  let count := image.layout.rowCount Table.assemblyRef
  if count == 0 && (← platformAssembly image) then return image.identity
  let mut found := none
  for index in [:count] do
    let token ← checkedTokenOf Table.assemblyRef (index + 1) .rowOverflow
    let cell := image.layout.cell image.view token
    let bytes ← image.layout.stringAt image.view (← cell 6)
    let some name := CIL.MetadataName.ofBytes? bytes | throw .uncoveredConstraint
    unless (coreLibraryKey? name).isSome do continue
    unless ← coreAssemblyAt image token 0 do throw .uncoveredConstraint
    let identity ← referenceIdentity image token
    if found.any (· != identity) then throw .uncoveredConstraint
    found := some identity
  let some core := found | throw .uncoveredConstraint
  return core

/-- The extracted type of a non-void primitive in a physical signature. In the supported
    System.Runtime reference scope, a value primitive is `.primitive`, STRING is a managed string
    and OBJECT is a scoped atom. -/
def primitiveElement (scope : String) (code : Nat) : Except AuditError TypeExpr := do
  let some name := (primitiveName code).bind spelled? | throw .uncoveredConstraint
  if code == 1 then throw .uncoveredConstraint
  if code == 0x0E then
    unless scope == runtimeScope do throw .uncoveredConstraint
    return .object scope name
  if code == 0x1C && scope == coreLibraryScope then throw .uncoveredConstraint
  if scope == runtimeScope then
    if let some type := CIL.PrimitiveType.ofElementType? code then return .primitive type
  return .atom scope name (primitiveHead code)

/-- A top-level simple name cannot include a namespace separator or a constructed type suffix. -/
def ordinaryTypeName (space name : String) : Bool :=
  let component := fun (c : Char) => c.isAlphanum || c == '_' || c == '`'
  !name.isEmpty && (metadataChars name).all component &&
    (metadataChars space).all (fun c => component c || c == '.')

/-- A top-level TypeDef or AssemblyRef-scoped TypeRef with its physical assembly identity. -/
private def constraintTypeParts (images : List PreparedImage) (image : PreparedImage) (token : Nat) :
    Except AuditError (CIL.AssemblyName × ClassName) := do
  let cell := image.layout.cell image.view token
  let space ← image.layout.stringAt image.view (← cell typeNamespaceColumn)
  let name ← image.layout.stringAt image.view (← cell typeNameColumn)
  let some namespaceText := spelled? space | throw (.constraintMismatch token)
  let some nameText := spelled? name | throw (.constraintMismatch token)
  unless ordinaryTypeName namespaceText nameText do throw .uncoveredConstraint
  let scope ← match tableOf token with
    | 2 => do
      if visibilityOf (← cell typeDefFlagsColumn) ≥ nestedVisibility then
        throw .uncoveredConstraint
      unless (← enumDefinition? image 0 [space, name]) == some (token % 2^24) do
        throw (.constraintMismatch token)
      pure image.assembly
    | 1 => do
      let coded ← cell 0
      unless coded % 4 == 2 do throw .uncoveredConstraint
      checkedReferenceScope images image
        (← checkedTokenOf Table.assemblyRef (coded / 4) .rowOverflow)
    | _ => throw .uncoveredConstraint
  let some declaration := ClassName.ofParts? [space, name] | throw (.constraintMismatch token)
  return (scope, declaration)

/-- The scoped identity of a closed constraint type. -/
private def constraintTypeName (images : List PreparedImage) (image : PreparedImage) (token : Nat) :
    Except AuditError String := do
  let (assembly, name) ← constraintTypeParts images image token
  let some scope := spelled? assembly.spelling | throw (.tables .invalidUtf8)
  let some text := name.signatureName? | throw (.constraintMismatch token)
  return scope ++ "::" ++ text

/-- A reference-type constructor in a constraint, named by the scope its reference spells.
    The outer application requires an interface.
    Each nested application checks its own defining TypeDef, including any forwarders. -/
private def constraintHead (images : List PreparedImage) (image : PreparedImage)
    (head arity : Nat) (requireInterface : Bool) : Except AuditError (String × ClassName) := do
  unless tableOf head == Table.typeDef || tableOf head == Table.typeRef do throw .uncoveredConstraint
  let (scope, name) ← constraintTypeParts images image head
  let (defining, row) ← if tableOf head == Table.typeDef then pure (image, head % 2^24)
    else do
      let cell := image.layout.cell image.view head
      let space ← image.layout.stringAt image.view (← cell typeNamespaceColumn)
      let simple ← image.layout.stringAt image.view (← cell typeNameColumn)
      let some found ← findPinnedDefinition images [space, simple] scope
        (images.length + 1) | throw .uncoveredConstraint
      pure found
  let (kind, count) ← physicalTypeShape defining row
  unless arity > 0 && count == arity &&
      (kind == .interface || (!requireInterface && kind == .classType)) do
    throw .uncoveredConstraint
  let some reference := spelled? scope.spelling | throw (.tables .invalidUtf8)
  return (reference, name)

/-- Method parameters anywhere in a reference-type application make the constraint open.
    Its blob length bounds the depth of the decoded signature. -/
private def hasMethodParameter : Nat → SigType → Bool
  | _, .mvar _ => true
  | fuel + 1, .genericInst _ _ args => args.toList.any (hasMethodParameter fuel)
  | _, _ => false

/-- Read applications from the physical signature, using the same scope, kind, arity and argument
    order checks for open declarations and for the closed identities of concrete witnesses. -/
private def readApplication (images : List PreparedImage) (image : PreparedImage)
    (leaf : SigType → Except AuditError α) (apply : String → ClassName → List α → Except AuditError α) :
    Nat → SigType → Bool → Except AuditError α
  | fuel + 1, .genericInst false head args, outer => do
    let arguments := args.toList
    let (scope, name) ← constraintHead images image head arguments.length outer
    let values ← arguments.mapM fun arg => readApplication images image leaf apply fuel arg false
    apply scope name values
  | _, type, false => leaf type
  | _, _, true => throw .uncoveredConstraint

/-- Physical constraint identity. A VAR in an implemented interface refers to the corresponding
    closed argument of its declaring type. The outer local interface uses scoped argument names. -/
private def constraintIdentity (images : List PreparedImage) (image : PreparedImage) (token : Nat)
    (arguments : Option (List String) := none) : Except AuditError String := do
  if tableOf token != Table.typeSpec then return ← constraintTypeName images image token
  let blob ← image.layout.blobAt image.view (← image.layout.cell image.view token 0)
  let .ok spec := decodeTypeSpec blob | throw .uncoveredConstraint
  match spec with
  | .genericInst false head _ =>
    unless tableOf head == Table.typeDef do throw .uncoveredConstraint
    let leaf : SigType → Except AuditError String := fun
      | .primitive code => do
        let some name := (primitiveName code).bind spelled? | throw .uncoveredConstraint
        if code == 1 then throw .uncoveredConstraint
        return (← primitiveScope image) ++ "::" ++ name
      | .var index => do
        let some closed := arguments | throw .uncoveredConstraint
        let some name := closed[index]? | throw (.constraintMismatch token)
        return name
      | _ => throw .uncoveredConstraint
    readApplication images image leaf
      (fun scope name args => do
        let some text := name.signatureName? | throw (.constraintMismatch token)
        return scope ++ "::" ++ text ++ "<" ++ String.intercalate "," args ++ ">")
      blob.length spec true
  | .modified true modifier (.named false base) =>
    let name := (← constraintTypeName images image modifier) ++ "!" ++
      (← constraintTypeName images image base)
    unless name == unmanagedTypeConstraint do throw .uncoveredConstraint
    return name
  | _ => throw .uncoveredConstraint

/-- An open method constraint binds every nested reference application to its own declaration. -/
private def openMethodConstraint? (images : List PreparedImage) (image : PreparedImage)
    (owner arity token : Nat) : Except AuditError (Option TypeExpr) := do
  if tableOf token != Table.typeSpec then return none
  let blob ← image.layout.blobAt image.view (← image.layout.cell image.view token 0)
  let .ok spec := decodeTypeSpec blob | return none
  unless spec matches .genericInst false .. do return none
  unless hasMethodParameter blob.length spec do return none
  unless tableOf owner == Table.methodDef do throw (.constraintMismatch owner)
  let leaf : SigType → Except AuditError TypeExpr := fun
    | .mvar index => do
      unless index < arity do throw (.constraintMismatch owner)
      return .parameter index
    | .primitive code => do primitiveElement (← primitiveScope image) code
    | _ => throw .uncoveredConstraint
  return some (← readApplication images image leaf
    (fun scope name args => pure (args.foldl TypeExpr.apply (.objectConstructor scope name)))
    blob.length spec true)

/-- Flags and every constraint of one physical GenericParam, in metadata order within each
    of the closed and open lists carried by the extraction. -/
private def parameterConstraint (image : PreparedImage) (owner arity row : Nat)
    (expectedFlags : Option Nat := none) (images : List PreparedImage := []) :
    Except AuditError GenericConstraint := do
  let flags ← image.layout.cellOfRow image.view Table.genericParam row 1
  if expectedFlags.any (· != flags) then throw (.constraintMismatch owner)
  let cell := image.layout.cellOfRow image.view constraintTable
  let mut types := #[]
  let mut interfaces := #[]
  for index in [:image.layout.rowCount constraintTable] do
    let constraint := index + 1
    if (← cell constraint 0) != row then continue
    let target ← constraintTarget image (← cell constraint 1)
    if let some applied ← openMethodConstraint? images image owner arity target then
      interfaces := interfaces.push applied
    else
      types := types.push (← constraintIdentity images image target)
  return { flags, types := types.toList, interfaces := interfaces.toList }

/-- Physical GenericParam rows of one owner, in ordinal order and at its declared arity. -/
private def parameterRows (image : PreparedImage) (owner arity : Nat) :
    Except AuditError (List Nat) := do
  let tag := if tableOf owner == Table.methodDef then 1 else 0
  let ownerKey := 2 * (owner % 2^24) + tag
  let owners ← image.layout.columnValues image.view Table.genericParam 2
  let rows := matchingRows ownerKey owners 1
  for row in rows, ordinal in [:rows.length] do
    unless (← image.layout.cellOfRow image.view Table.genericParam row 0) == ordinal do
      throw (.constraintMismatch owner)
  unless rows.length == arity do throw (.constraintMismatch owner)
  return rows

/-- All flags and constraints declared on the type or method, in parameter order. -/
def readParameterDeclarations (image : PreparedImage) (owner arity : Nat)
    (images : List PreparedImage := []) : Except AuditError (List GenericConstraint) := do
  let rows ← parameterRows image owner arity
  rows.mapM fun row => parameterConstraint image owner arity row (images := images)

/-- Compare the complete parameter list for a physical TypeOrMethodDef owner. -/
def parameterDeclarations (image : PreparedImage) (owner : Nat)
    (expected : List GenericConstraint) (images : List PreparedImage := []) : Except AuditError Unit := do
  let rows ← parameterRows image owner expected.length
  for (row, claim) in rows.zip expected do
    let actual ← parameterConstraint image owner expected.length row (some claim.flags) images
    unless actual == claim do throw (.constraintMismatch owner)

/-- All MethodList starts are sorted and cover the MethodDef table beginning at row one. -/
private def checkedStarts (limit : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | first :: rest, previous =>
    Nat.ble previous first && Nat.ble first limit && checkedStarts limit rest first

/-- The number of TypeDef ranges beginning at or before the target MethodDef. -/
private def methodOwner (target : Nat) : List Nat → Nat → Nat
  | [], row => row
  | first :: rest, row =>
    if Nat.ble first target then methodOwner target rest (row + 1) else row

/-- Locate the physical TypeDef whose MethodList range contains this MethodDef. -/
def methodDeclaringType (image : PreparedImage) (method : Nat) : Except AuditError Nat := do
  unless tableOf method == Table.methodDef do throw (.notMethodDef method)
  let _ ← image.layout.rowAt method
  if image.layout.rowCount 0x05 != 0 then throw .uncoveredConstraint
  let target := method % 2^24
  let limit := image.layout.rowCount Table.methodDef + 1
  let starts ← image.layout.columnValues image.view Table.typeDef 5
  unless starts.head? == some 1 && checkedStarts limit starts 1 do
    throw (.constraintMismatch method)
  return StrictBinding.tokenOf Table.typeDef (methodOwner target starts 0)

/-- The value type selected by the physical declaration columns, with its generic arity. -/
def valueLayoutOwner (image : PreparedImage) (name : ClassName) :
    Except AuditError (Nat × Nat) := do
  if name.levels.isEmpty then throw .uncoveredConstraint
  let some columns := name.levels.mapM fun level => do
    pure [← level.typeNamespace.bytes?, ← level.name.bytes?]
    | throw .uncoveredConstraint
  let some row ← enumDefinition? image 0 columns.flatten | throw .uncoveredConstraint
  let (kind, arity) ← physicalTypeShape image row
  unless kind == .valueType do throw .uncoveredConstraint
  return (row, arity)

/-- A closed value type's argument order and parameter declarations are those of its TypeDef.
    Only primitive arguments with the physical core scope can close an interface VAR here. -/
private def layoutTypeArguments (image : PreparedImage) (token : Nat) (layout : RawLayout) :
    Except AuditError (Option (List String)) := do
  let some generic := layout.generic | return none
  unless generic.declares layout.declaration do throw (.constraintMismatch token)
  unless genericOwnerIdentity generic.owner generic.arguments == some layout.identity &&
      generic.arity > 0 && generic.arguments.length == generic.arity do
    throw (.constraintMismatch token)
  parameterDeclarations image token (generic.constraints.map fun (flags, types) => { flags, types })
  let core ← primitiveScope image
  let names ← generic.arguments.mapM fun argument => do
    match argument with
    | .primitive type =>
      unless core == runtimeScope do throw .uncoveredConstraint
      let some name := (primitiveName type.elementType).bind spelled? | throw .uncoveredConstraint
      return core ++ "::" ++ name
    | .atom scope name kind =>
      unless scope == core && primitiveCodes.any (fun code =>
          code != 0x01 && kind == primitiveHead code &&
            (primitiveName code).bind spelled? == some name) do
        throw .uncoveredConstraint
      return scope ++ "::" ++ name
    | _ => throw .uncoveredConstraint
  return some names

/-- Direct interfaces of a concrete argument are the InterfaceImpl rows the physical type owns. -/
def layoutInterfaces (images : List PreparedImage) (layout : RawLayout) :
    Except AuditError Unit := do
  let ownerType := (layout.generic.map (·.owner)).getD (.aggregate layout.identity 0)
  let some scope := ownerType.headScope | throw .uncoveredConstraint
  let some image := images.find? (·.identity == scope) | throw .uncoveredConstraint
  let name : ClassName := ⟨layout.declaration⟩
  if layout.generic.isNone then
    if layout.genericArguments.isSome then throw .uncoveredConstraint
    let some spelling := name.signatureName? | throw .uncoveredConstraint
    unless scope ++ "::" ++ spelling == layout.identity do throw (.layoutMismatch layout.identity)
  let (owner, arity) ← valueLayoutOwner image name
  let token := StrictBinding.tokenOf Table.typeDef owner
  unless arity == (layout.generic.map (·.arity)).getD 0 do throw (.constraintMismatch token)
  let arguments ← layoutTypeArguments image token layout
  let cell := image.layout.cellOfRow image.view interfaceImplTable
  let mut interfaces := #[]
  for index in [:image.layout.rowCount interfaceImplTable] do
    let row := index + 1
    if (← cell row 0) == owner then
      let target ← constraintTarget image (← cell row 1)
      let identity ← constraintIdentity images image target arguments
      if interfaces.contains identity then
        throw (.constraintMismatch (StrictBinding.tokenOf Table.typeDef owner))
      interfaces := interfaces.push identity
  unless interfaces.toList == layout.interfaces do
    throw (.constraintMismatch (StrictBinding.tokenOf Table.typeDef owner))

/-- An unhandled signature or unavailable scope leaves its claim uncovered. -/
private def constraintCovered (check : Except AuditError Unit) : Except AuditError Bool :=
  match check with
  | .ok () => .ok true
  | .error .uncoveredConstraint => .ok false
  | .error err => .error err

/-- Compare the method and owner declarations against the MethodDef and its owning TypeDef.
    A method of an assembly with no supplied image leaves its claim uncovered. -/
private def checkMethodConstraints (images : List PreparedImage) (item : MethodEvidence) :
    Except AuditError Bool := do
  let some image := images.find? (·.assembly == item.assembly.identity) | return false
  let token := item.original.token
  let method ← constraintCovered (parameterDeclarations image token item.original.genericParameters images)
  let owner ← constraintCovered (do
    let declaring ← methodDeclaringType image token
    parameterDeclarations image declaring item.original.ownerParameters images)
  return method && owner

/-- Check the declarations and direct interfaces of selected generic arguments. -/
private def selectedConstraints (prepared : List PreparedImage) (methods : List MethodEvidence)
    (layouts : List RawLayout) (imports : List CIL.ImportSlot) : Except AuditError Bool := do
  let selected := methods.any fun method =>
    !method.original.genericParameters.isEmpty || !method.original.ownerParameters.isEmpty
  unless selected || layouts.any (·.generic.isSome) do return false
  let declarations ← methods.mapM (checkMethodConstraints prepared)
  let interfaces ← layouts.mapM (fun layout => constraintCovered (layoutInterfaces prepared layout))
  return imports.isEmpty && declarations.all id && interfaces.all id

/-- Column two holds the coded TypeOrMethodDef owner of each GenericParam row. -/
def genericOwnerKey : List Nat := [2]

/-- Check every pinned owner table, even when no carried row shows a generic selection.
    Imports, unsupported layout arguments and unhandled signatures leave coverage partial. -/
def checkGenericConstraints (images : List PinnedImage) (methods : List MethodEvidence)
    (layouts : List RawLayout) (imports : List CIL.ImportSlot) : Except AuditError Bool := do
  let prepared ← prepare images
  let _ ← prepared.mapM fun image => sortedBound image Table.genericParam genericOwnerKey
  selectedConstraints prepared methods layouts imports

/-- The completeness argument is computed from the same image and extraction as the proof. -/
def GenericConstraintsChecked (images : List PinnedImage) (methods : List MethodEvidence)
    (layouts : List RawLayout) (imports : List CIL.ImportSlot) (complete : Bool) : Prop :=
  (checkGenericConstraints images methods layouts imports).toOption = some complete

instance (images : List PinnedImage) (methods : List MethodEvidence) (layouts : List RawLayout)
    (imports : List CIL.ImportSlot) (complete : Bool) :
    Decidable (GenericConstraintsChecked images methods layouts imports complete) :=
  inferInstanceAs (Decidable (_ = _))

private theorem constraintCovered_ok {check : Except AuditError Unit}
    (complete : constraintCovered check = .ok true) : check = .ok () := by
  cases check with
  | ok value => rfl
  | error err => cases err <;> simp [constraintCovered] at complete
#print axioms constraintCovered_ok

/-- Even partial coverage requires the owner order independently of the selected declarations. -/
private theorem GenericConstraintsChecked.read {images : List PinnedImage}
    {methods : List MethodEvidence} {complete : Bool}
    {layouts : List RawLayout} {imports : List CIL.ImportSlot}
    (checked : GenericConstraintsChecked images methods layouts imports complete) :
    ∃ prepared, prepare images = .ok prepared ∧
      (∀ image ∈ prepared, KeysSorted image Table.genericParam genericOwnerKey) ∧
      selectedConstraints prepared methods layouts imports = .ok complete := by
  have done : checkGenericConstraints images methods layouts imports = .ok complete := by
    cases result : checkGenericConstraints images methods layouts imports with
    | error err => simp [GenericConstraintsChecked, result, Except.toOption] at checked
    | ok value =>
      have yes : value = complete := by
        simpa [GenericConstraintsChecked, result, Except.toOption] using checked
      rw [yes]
  unfold checkGenericConstraints at done
  obtain ⟨prepared, built, done⟩ := CIL.Safety.except_bind_ok done
  obtain ⟨_, sorted, selected⟩ := CIL.Safety.except_bind_ok done
  refine ⟨prepared, built, ?_, selected⟩
  intro image member
  obtain ⟨⟨⟩, _, read⟩ := read_member member sorted
  exact keysSorted_of_sortedBound read
#print axioms GenericConstraintsChecked.read

/-- Every pinned GenericParam table is sorted by its coded owner, even for a method
    with no selected generic parameters. -/
theorem GenericConstraintsChecked.ownerOrder {images : List PinnedImage}
    {methods : List MethodEvidence} {complete : Bool}
    {layouts : List RawLayout} {imports : List CIL.ImportSlot}
    (checked : GenericConstraintsChecked images methods layouts imports complete) :
    ∃ prepared, prepare images = .ok prepared ∧
      ∀ image ∈ prepared, KeysSorted image Table.genericParam genericOwnerKey := by
  obtain ⟨prepared, built, sorted, _⟩ := checked.read
  exact ⟨prepared, built, sorted⟩
#print axioms GenericConstraintsChecked.ownerOrder

/-- Full coverage identifies the pinned image and physical owner for every selected method
    and binds each concrete layout's interfaces in the same set of images. -/
theorem GenericConstraintsChecked.physical {images : List PinnedImage}
    {methods : List MethodEvidence}
    {layouts : List RawLayout} {imports : List CIL.ImportSlot}
    (checked : GenericConstraintsChecked images methods layouts imports true) :
    ∃ prepared, prepare images = .ok prepared ∧
      (∀ item ∈ methods, ∃ image declaring,
        located prepared item.assembly.identity = .ok image ∧
        methodDeclaringType image item.original.token = .ok declaring ∧
        parameterDeclarations image item.original.token item.original.genericParameters prepared = .ok () ∧
        parameterDeclarations image declaring item.original.ownerParameters prepared = .ok ()) ∧
      (∀ layout ∈ layouts, layoutInterfaces prepared layout = .ok ()) := by
  obtain ⟨prepared, built, _, done⟩ := checked.read
  unfold selectedConstraints at done
  dsimp only at done
  split at done
  · obtain ⟨declarations, declarationsRead, done⟩ := CIL.Safety.except_bind_ok done
    obtain ⟨interfaces, interfacesRead, done⟩ := CIL.Safety.except_bind_ok done
    have complete := Except.ok.inj done
    simp only [Bool.and_eq_true] at complete
    refine ⟨prepared, built, ?_, ?_⟩
    · intro item member
      obtain ⟨value, found, read⟩ := read_member member declarationsRead
      have yes : value = true := List.all_eq_true.mp complete.1.2 value found
      unfold checkMethodConstraints at read
      cases selected : prepared.find? (·.assembly == item.assembly.identity) with
      | none =>
        simp only [selected] at read
        cases (Except.ok.inj read).trans yes
      | some image =>
        simp only [selected] at read
        have locatedImage : located prepared item.assembly.identity = .ok image := by
          simp only [located, selected]
          rfl
        obtain ⟨method, methodRead, read⟩ := CIL.Safety.except_bind_ok read
        obtain ⟨owner, ownerRead, joined⟩ := CIL.Safety.except_bind_ok read
        have both := Bool.and_eq_true_iff.mp ((Except.ok.inj joined).trans yes)
        have ownerOK := constraintCovered_ok (both.2 ▸ ownerRead)
        obtain ⟨declaring, declared, parameters⟩ := CIL.Safety.except_bind_ok ownerOK
        exact ⟨image, declaring, locatedImage, declared,
          constraintCovered_ok (both.1 ▸ methodRead), parameters⟩
    · intro layout member
      obtain ⟨value, found, read⟩ := read_member member interfacesRead
      have yes : value = true := List.all_eq_true.mp complete.2 value found
      exact constraintCovered_ok (yes ▸ read)
  · cases done
#print axioms GenericConstraintsChecked.physical

end StrictBinding
