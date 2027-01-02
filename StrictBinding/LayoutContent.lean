import StrictBinding.DispatchCatalogs
import StrictBinding.StaticData

/-! Reconstruct explicit and sequential value layouts from the pinned PE metadata. -/

namespace StrictBinding

open CIL.Extraction
open scoped CIL.Extraction.KernelDecisions

/-- ECMA-335 FieldLayout stores the offset and the owning Field. -/
private def fieldLayoutTable := 0x10

/-- CustomAttribute rows name the parent, constructor and serialized argument blob. -/
private def customAttributeTable := 0x0c

/-- Which layout claims the physical reader can reconfirm. -/
inductive LayoutView where
  /-- An artifact with interfaces needs independent evidence of their identities. -/
  | artifact
  /-- Published contracts carry only the layout and an empty interface list. -/
  | published

/-- A struct with interfaces needs a separate audit of their identities in the artifact. -/
private def hasInterfaces (image : PreparedImage) (owner : Nat) : Except AuditError Bool := do
  let interfaceTable := 0x09
  for index in [:image.layout.rowCount interfaceTable] do
    if (← image.layout.cellOfRow image.view interfaceTable (index + 1) 0) == owner then return true
  return false

/-- The two compiler attributes supported on a physical value layout. -/
private inductive LayoutAttribute where
  | inlineArray
  | readOnly

/-- The attribute must call the declared instance constructor on the exact runtime type. -/
private def layoutAttribute? (images : List PreparedImage) (image : PreparedImage)
    (identity : String) (coded : Nat) : Except AuditError (Option LayoutAttribute) := do
  -- CustomAttributeType tag 3 is MemberRef. MemberRefParent tag 1 is TypeRef.
  unless coded % 8 == 3 do return none
  let member := image.layout.cellOfRow image.view Table.memberRef (coded / 8)
  let parent ← member 0
  unless parent % 8 == 1 do return none
  let owner := image.layout.cellOfRow image.view Table.typeRef (parent / 8)
  let stringAt := image.layout.stringAt image.view
  unless (← stringAt (← owner typeNamespaceColumn)) ==
      bytesOf "System.Runtime.CompilerServices" do return none
  let name ← stringAt (← owner typeNameColumn)
  let readOnly := name == bytesOf "IsReadOnlyAttribute"
  unless readOnly || name == bytesOf "InlineArrayAttribute" do return none
  let scope ← owner 0
  unless scope % 4 == 2 do return none
  let reference ← checkedTokenOf Table.assemblyRef (scope / 4) .rowOverflow
  unless (← checkedReferenceScope images image reference) == runtimeAssembly do return none
  let constructor := (← stringAt (← member 1)) == bytesOf ".ctor"
  let signature ← image.layout.blobAt image.view (← member 2)
  -- Both constructors are HASTHIS and VOID. Only InlineArray takes an Int32 argument.
  if readOnly then
    unless constructor && signature == [0x20, 0, 1] do throw (.layoutMismatch identity)
    return some .readOnly
  unless constructor && signature == [0x20, 1, 1, 8] do return none
  return some .inlineArray

/-- The entire blob is the prolog, one positive signed Int32 and a zero named-argument count. -/
def decodeInlineLength (blob : List Nat) : Option Nat := do
  let 1 :: 0 :: payload := blob | none
  let (length, [0, 0]) ← readLittle 4 payload | none
  guard (0 < length && length < 2^31)
  return length

/-- The integer storage of a primitive or an enum's physical value__ field. -/
private def integerStorage (code : Nat) : Option FieldType :=
  ((primitiveName code).bind spelled?).bind primitiveField

/-- A value field's physical definition selects one row by scope and enclosing declarations.
    Its index is local to this extraction or import slot. -/
private def fieldStorage (images : List PreparedImage) (image : PreparedImage)
    (layouts : List RawLayout) (owner : String) (signature : SigType) :
    Except AuditError (Option FieldType) := do
  if let .primitive code := signature then return integerStorage code
  let .named true token := signature | return none
  let some (target, row) ← (ClassDispatch.testDefinition images image token).run | return none
  let (kind, arity) ← physicalTypeShape target row
  unless arity == 0 do return none
  if kind == .enum then return integerStorage (← physicalEnumCode target row)
  unless kind == .valueType do throw (.layoutMismatch owner)
  let some levels ← (ClassDispatch.declarationLevels target false row row).run | return none
  let some name := ClassName.signatureName? ⟨levels⟩ | return none
  let identity := target.identity ++ "::" ++ name
  let candidates := layouts.zipIdx.filter fun (layout, _) =>
    layout.declaration == levels && layout.identity == identity &&
      layout.generic.isNone && layout.genericArguments.isNone
  let [(_, index)] := candidates | throw (.layoutMismatch owner)
  return some (.aggregate index)

/-- A nongeneric value layout with optional readonly marker and validated inline array blob.
    Generics, unknown attributes and unsupported fields leave coverage partial. Interfaces
    also leave the artifact view partial. The published view omits them. -/
def layoutSource (images : List PreparedImage) (layouts : List RawLayout)
    (identity : String) (levels : List CIL.TypeLevel) (view : LayoutView := .artifact) :
    Except AuditError (Option (RawLayout × Option (List Nat))) := do
  let some (scope, name) := namedType (.aggregate identity 0) | return none
  let some image := images.find? (·.identity == String.ofList scope) | return none
  if levels.isEmpty then return none
  let some columns := levels.mapM fun level => do
    pure [← level.typeNamespace.bytes?, ← level.name.bytes?]
    | throw (.layoutMismatch identity)
  let some owner ← enumDefinition? image 0 columns.flatten | throw (.layoutMismatch identity)
  let (kind, arity) ← physicalTypeShape image owner
  unless kind == .valueType && arity == 0 do return none
  unless ClassName.signatureName? ⟨levels⟩ == some (String.ofList name) do
    throw (.layoutMismatch identity)
  let flags ← image.layout.cellOfRow image.view Table.typeDef owner typeDefFlagsColumn
  let layoutKind := flags &&& 0x18
  let explicit := layoutKind == 0x10
  unless explicit || layoutKind == 0x08 do return none
  if let .artifact := view then
    if ← hasInterfaces image owner then return none
  let parent := owner * 32 + 3  -- HasCustomAttribute tag 3 is TypeDef.
  let mut inlineBlob : Option (List Nat) := none
  let mut readOnly := false
  let mut unsupported := false
  for index in [:image.layout.rowCount customAttributeTable] do
    let cell := image.layout.cellOfRow image.view customAttributeTable (index + 1)
    if (← cell 0) != parent then continue
    match ← layoutAttribute? images image identity (← cell 1) with
    | none => unsupported := true
    | some .inlineArray =>
      if inlineBlob.isSome then throw (.layoutMismatch identity)
      let blob ← image.layout.blobAt image.view (← cell 2)
      if (decodeInlineLength blob).isNone then throw (.layoutMismatch identity)
      inlineBlob := some blob
    | some .readOnly =>
      -- The parameterless marker contains just the prolog and a zero named-argument count.
      let blob ← image.layout.blobAt image.view (← cell 2)
      if readOnly || blob != [1, 0, 0, 0] then throw (.layoutMismatch identity)
      readOnly := true
  -- An unrelated attribute leaves coverage partial without hiding a later invalid marker.
  if unsupported then return none
  let classes ← dataTableIndex image classLayoutTable 2 Table.typeDef
  let (packing, declaredSize) ← match classes[StrictBinding.tokenOf Table.typeDef owner]? with
    | none => pure ((-1 : Int), (-1 : Int))
    | some row => do
      let cell := image.layout.cellOfRow image.view classLayoutTable row
      pure (Int.ofNat (← cell 0), Int.ofNat (← cell 1))
  let offsets ← dataTableIndex image fieldLayoutTable 1 Table.field
  let (first, finish) ← platformFieldRange image owner
  let mut fields := #[]
  for field in [first:finish] do
    let cell := image.layout.cellOfRow image.view Table.field field
    let fieldFlags ← cell 0
    if fieldFlags &&& 0x10 != 0 then continue
    if fieldFlags &&& 0x1000 != 0 then return none
    let signature ← image.layout.blobAt image.view (← cell 2)
    let .ok decoded := decodeFieldSig signature | return none
    let some storage ← fieldStorage images image layouts identity decoded | return none
    let row := offsets[StrictBinding.tokenOf Table.field field]?
    let offset ← row.mapM fun index => image.layout.cellOfRow image.view fieldLayoutTable index 0
    unless offset.isSome == explicit do throw (.layoutMismatch identity)
    fields := fields.push { type := storage, offset }
  if inlineBlob.isSome && (explicit || declaredSize > 0 || fields.size != 1) then
    throw (.layoutMismatch identity)
  return some ({ identity, declaration := levels, explicit, packing, declaredSize,
                 fields := fields.toList, interfaces := [] }, inlineBlob)

/-- The physical layout includes the repeat count read from its defining TypeDef's attribute. -/
def physicalLayout (images : List PreparedImage) (layouts : List RawLayout)
    (identity : String) (levels : List CIL.TypeLevel) (view : LayoutView := .artifact) :
    Except AuditError (Option RawLayout) := do
  let some (raw, blob) ← layoutSource images layouts identity levels view | return none
  let some bytes := blob | return some { raw with inlineLength := none }
  let some length := decodeInlineLength bytes | throw (.layoutMismatch identity)
  return some { raw with inlineLength := some length }

/-- A supported physical layout must agree in every field, including its flags and interfaces. -/
private def checkOneLayout (images : List PreparedImage) (layouts : List RawLayout)
    (layout : RawLayout) :
    Except AuditError Bool := do
  let some actual ← physicalLayout images layouts layout.identity layout.declaration | return false
  if actual = layout then return true
  throw (.layoutMismatch layout.identity)

/-- Check every raw layout, even when a different layout or an import leaves coverage partial. -/
def checkLayoutContent (images : List PinnedImage) (layouts : List RawLayout)
    (imports : List CIL.ImportSlot) : Except AuditError Bool := do
  if layouts.isEmpty then return false
  let prepared ← prepare images
  let coverage ← layouts.mapM (checkOneLayout prepared layouts)
  return imports.isEmpty && coverage.all id

/-- The consumer's coverage bit is the result of checking the entire extraction's layout list. -/
def LayoutContentChecked (images : List PinnedImage) (layouts : List RawLayout)
    (imports : List CIL.ImportSlot) (complete : Bool) : Prop :=
  (checkLayoutContent images layouts imports).toOption = some complete

instance (images : List PinnedImage) (layouts : List RawLayout) (imports : List CIL.ImportSlot)
    (complete : Bool) : Decidable (LayoutContentChecked images layouts imports complete) :=
  inferInstanceAs (Decidable (_ = _))

/-- Each raw input to the certified size and offset computation comes from its physical image. -/
theorem LayoutContentChecked.physical {images : List PinnedImage} {layouts : List RawLayout}
    {imports : List CIL.ImportSlot} (checked : LayoutContentChecked images layouts imports true) :
    ∃ prepared, prepare images = .ok prepared ∧
      ∀ layout ∈ layouts,
        physicalLayout prepared layouts layout.identity layout.declaration = .ok (some layout) := by
  have done : checkLayoutContent images layouts imports = .ok true := by
    cases result : checkLayoutContent images layouts imports with
    | error err => simp [LayoutContentChecked, result, Except.toOption] at checked
    | ok value => simpa [LayoutContentChecked, result, Except.toOption] using checked
  unfold checkLayoutContent at done
  split at done
  · cases done
  · obtain ⟨prepared, built, done⟩ := CIL.Safety.except_bind_ok done
    obtain ⟨coverage, read, done⟩ := CIL.Safety.except_bind_ok done
    refine ⟨prepared, built, ?_⟩
    intro layout member
    obtain ⟨value, found, result⟩ := read_member member read
    have yes : value = true :=
      List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Except.ok.inj done)).2 value found
    subst value
    unfold checkOneLayout at result
    obtain ⟨actual, physical, compared⟩ := CIL.Safety.except_bind_ok result
    cases actual with
    | none => cases compared
    | some actual =>
      by_cases same : actual = layout
      · exact same ▸ physical
      · simp [same, throw] at compared
#print axioms LayoutContentChecked.physical

/-- Each covered inline count is the positive Int32 decoded from that struct's physical blob. -/
theorem LayoutContentChecked.inlineLength {images : List PinnedImage} {layouts : List RawLayout}
    {imports : List CIL.ImportSlot} (checked : LayoutContentChecked images layouts imports true)
    {layout : RawLayout} (member : layout ∈ layouts) {length : Nat}
    (count : layout.inlineLength = some length) :
    ∃ prepared raw bytes, prepare images = .ok prepared ∧
      layoutSource prepared layouts layout.identity layout.declaration =
        .ok (some (raw, some bytes)) ∧
      decodeInlineLength bytes = some length := by
  obtain ⟨prepared, built, read⟩ := checked.physical
  have result := read layout member
  unfold physicalLayout at result
  obtain ⟨source, found, result⟩ := CIL.Safety.except_bind_ok result
  rcases source with _ | ⟨⟨raw, _ | bytes⟩⟩
  · cases result
  · have empty : none = layout.inlineLength :=
      congrArg RawLayout.inlineLength (Option.some.inj (Except.ok.inj result))
    cases empty.trans count
  · refine ⟨prepared, raw, bytes, built, found, ?_⟩
    cases decoded : decodeInlineLength bytes with
    | none => simp [decoded, throw] at result
    | some value =>
      simp only [decoded] at result
      have equal : some value = layout.inlineLength :=
        congrArg RawLayout.inlineLength (Option.some.inj (Except.ok.inj result))
      exact equal.trans count
#print axioms LayoutContentChecked.inlineLength

end StrictBinding
