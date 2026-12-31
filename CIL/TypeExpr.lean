import Std.Data.TreeMap.Lemmas
import CIL.Identity
import CIL.ArrayTypes
import CIL.Extraction.KernelEquation

/-!
# Metadata type expressions

A scope-qualified form of ECMA-335 signature types, used by extraction and by typed import
slots to compare signatures as values. Open member declarations preserve custom modifiers.
See `docs/SOUNDNESS-SPEC.md` for the admitted placements.
Ordered type keys and candidate buckets let dispatch and layout tables find entries by type.
-/

namespace CIL.Extraction

open scoped KernelDecisions

/-- The assembly scope of the .NET 11 reference assembly that defines the primitive types. -/
def runtimeScope : String :=
  { toByteArray := ⟨#[
      83, 121, 115, 116, 101, 109, 46, 82, 117, 110, 116, 105, 109, 101, 44, 32,
      86, 101, 114, 115, 105, 111, 110, 61, 49, 49, 46, 48, 46, 48, 46, 48,
      44, 32, 67, 117, 108, 116, 117, 114, 101, 61, 110, 101, 117, 116, 114, 97,
      108, 44, 32, 80, 117, 98, 108, 105, 99, 75, 101, 121, 84, 111, 107, 101,
      110, 61, 98, 48, 51, 102, 53, 102, 55, 102, 49, 49, 100, 53, 48, 97,
      51, 97]⟩,
    isValidUTF8 :=
      ("System.Runtime, Version=11.0.0.0, Culture=neutral, PublicKeyToken=b03f5f7f11d50a3a"
      ).isValidUTF8 }

/-- The defining assembly of the .NET 11 CoreLib implementation. -/
def coreLibraryScope : String :=
  "System.Private.CoreLib, Version=11.0.0.0, Culture=neutral, PublicKeyToken=7cec85d7bea7798e"

/-- The byte-backed scope retains the exact original assembly identity. -/
theorem runtimeScope_eq :
    runtimeScope =
      "System.Runtime, Version=11.0.0.0, Culture=neutral, PublicKeyToken=b03f5f7f11d50a3a" := by
  rfl
#print axioms runtimeScope_eq

/-- The .NET 11 reference assembly that holds the `TypeDef` rows of the primitive types and of the
    modelled exceptions; `runtimeScope` is its display name. -/
def runtimeAssembly : AssemblyName :=
  { name := name!"System.Runtime", version := ⟨11, 0, 0, 0⟩, culture := name!"",
    publicKeyToken := some 0xb03f5f7f11d50a3a }

/-- The .NET 11 CoreLib implementation assembly; `coreLibraryScope` is its display name. -/
def coreLibraryAssembly : AssemblyName :=
  { name := name!"System.Private.CoreLib", version := ⟨11, 0, 0, 0⟩, culture := name!"",
    publicKeyToken := some 0x7cec85d7bea7798e }

/-- The physical namespace and simple name of each declaring type, outermost first. -/
structure ClassName where
  levels : List TypeLevel
  deriving DecidableEq, Repr

/-- Decode the namespace and name columns from the outermost type row to the class. -/
def ClassName.ofParts? (parts : List (List Nat)) : Option ClassName :=
  (fun levels => ⟨levels⟩) <$> readLevels parts
where
  readLevels : List (List Nat) → Option (List TypeLevel)
    | [] => some []
    | space :: name :: rest => do
      return ⟨← MetadataName.ofBytes? space, ← MetadataName.ofBytes? name⟩ :: (← readLevels rest)
    | [_] => none

/-- Conventional class names split at the last namespace dot and at each nesting slash. -/
def ClassName.ofText (text : String) : ClassName :=
  ⟨read [] text.toByteArray.data.toList⟩
where
  column (bytes : List UInt8) : MetadataName :=
    ⟨bytes.foldl (fun code byte => code * 256 + byte.toNat) 1⟩
  level (reversed : List UInt8) : TypeLevel :=
    let (simple, space) := reversed.span (fun byte => byte.toNat != '.'.toNat)
    ⟨column (space.drop 1).reverse, column simple.reverse⟩
  read (reversed : List UInt8) : List UInt8 → List TypeLevel
    | [] => [level reversed]
    | byte :: rest => if byte.toNat == '/'.toNat then level reversed :: read [] rest
      else read (byte :: reversed) rest

/-- info: 'CIL.Extraction.ClassName.ofText' does not depend on any axioms -/
#guard_msgs in
#print axioms ClassName.ofText

instance : Coe String ClassName := ⟨ClassName.ofText⟩

/-- Decode a metadata name for checked Cecil signature spelling. -/
private def columnText? (column : MetadataName) : Option String := do
  let bytes ← radixDigits? byteBase (column.code.log2 / 8 + 1) column.code []
  spelled? bytes

/-- The signature spelling used by the metadata checker, which omits nested namespaces. -/
def ClassName.signatureName? (name : ClassName) : Option String := do
  let first :: nested := name.levels | none
  let space ← columnText? first.typeNamespace
  let simple ← columnText? first.name
  let suffix ← nested.mapM fun level => columnText? level.name
  return "/".intercalate ((if space.isEmpty then simple else space ++ "." ++ simple) :: suffix)

/-- Linked UTF-8 bytes avoid indexed string decoding while comparing type keys. -/
def keyBytes (text : String) : List UInt8 := text.toByteArray.data.toList

/-- Cecil assembly scope reconstructed from the typed Assembly row for signature consumers. -/
def assemblyScope? (assembly : AssemblyName) : Option String := do
  let name ← columnText? assembly.name
  let culture ← columnText? assembly.culture
  -- Elaborator reduction does not unfold the well-founded `Array.any`; a stuck enum scope
  -- leaves its span bulk call without a runtime-model fact.
  let hasComma := fun (s : String) => (keyBytes s).any (fun byte => byte.toNat == 44)
  guard (!name.isEmpty && !hasComma name && !hasComma culture && culture != "neutral")
  let text := if culture.isEmpty then "neutral" else culture
  return name ++ ", Version=" ++ assembly.version.display ++ ", Culture=" ++ text ++
    ", PublicKeyToken=" ++ publicKeyTokenText assembly.publicKeyToken

/-- The name part of a typed enum identity as spelled by a method signature. -/
def enumSignatureName? (identity : TypeIdentity) : Option String :=
  ClassName.signatureName? ⟨identity.levels⟩

/-- Whether a named type's instances are values, class references or interface references, as its
    declaring TypeDef or its platform definition states. -/
inductive HeadKind where
  | valueType
  | classType
  | interfaceType
  deriving DecidableEq, Repr

/-- Scoped metadata types shared by extraction and typed import slots. -/
inductive TypeExpr where
  | void
  /-- A primitive of `runtimeAssembly`, the only form of one; resolution refuses the atom of a
      primitive's name in `runtimeScope`. -/
  | primitive (type : PrimitiveType)
  /-- A type by its assembly scope, full name and head kind. -/
  | atom (scope name : String) (kind : HeadKind)
  /-- A custom-modified type of a call site's signature as Cecil spells it in the scope of the
      calling assembly, such as `!0& modreq(...)`; it names no type definition. -/
  | spelledModified (scope spelling : String)
  | aggregate (identity : String) (index : Nat)
  /-- An enum by its typed identity and integer storage; an enum over an enum or over a
      non-integer type cannot be written. -/
  | enum (identity : TypeIdentity) (storage : EnumStorage)
  | parameter (index : Nat)
  | byref (element : TypeExpr)
  | pointer (element : TypeExpr)
  /-- A zero-based, single-dimensional CLI array signature. -/
  | array (element : TypeExpr)
  /-- A function pointer retains its exact calling convention and receiver flags. -/
  | functionPointer (result parameters : TypeExpr) (convention : Nat)
      (hasThis explicitThis : Bool)
  /-- One parameter in a function-pointer signature; the parameter chain ends in `.void`. -/
  | signatureParameter (head tail : TypeExpr)
  /-- The generic definition of a value type, by its exact scope and name; an `apply` chain over
      it is a value type instance. -/
  | constructor (scope : String) (name : ClassName)
  /-- The generic definition of a class, interface or delegate, by its exact scope and name; an
      `apply` chain over it is a reference type instance. -/
  | objectConstructor (scope : String) (name : ClassName)
  | apply (constructor argument : TypeExpr)
  /-- A class on the checked heap, by its exact scope and name: a class of a pinned assembly or
      `System.String`, or, as the type a class instance field holds, any class or interface,
      whose references the field never reads through. -/
  | object (scope : String) (name : ClassName)
  /-- A custom modifier of an open member type, with the modifier's assembly and full name. -/
  | modified (required : Bool) (scope name : String) (element : TypeExpr)
  /-- An owner variable (!n) in an open declaration. A method variable (!!n) uses `parameter`. -/
  | ownerParameter (index : Nat)
  deriving DecidableEq, Repr

/-- The exact runtime value-type constructor of a mutable or read-only span. -/
def TypeExpr.isSpanHead : TypeExpr → Bool
  | .constructor scope name =>
    scope == runtimeScope && (name == "System.Span`1" || name == "System.ReadOnlySpan`1")
  | _ => false

/-- The exact runtime value-type constructor of `Memory<T>` or `ReadOnlyMemory<T>`. -/
def TypeExpr.isMemoryHead : TypeExpr → Bool
  | .constructor scope name =>
    scope == runtimeScope && (name == "System.Memory`1" || name == "System.ReadOnlyMemory`1")
  | _ => false

/-- Write access of a runtime byte memory. Other memory element types have no storage model. -/
def TypeExpr.byteMemoryAccess? : TypeExpr → Option Bool
  | .apply head@(.constructor _ name) (.primitive .byte) =>
    if head.isMemoryHead then some (name == "System.Memory`1") else none
  | _ => none

/-- The element of a runtime span application and whether the span is the mutable
    `System.Span`1`. -/
def TypeExpr.spanApplication? : TypeExpr → Option (TypeExpr × Bool)
  | .apply head@(.constructor _ name) element =>
    if head.isSpanHead then some (element, name == "System.Span`1") else none
  | _ => none

/-- A runtime span application retains its type when the element is specialized. -/
def TypeExpr.isRuntimeSpan : TypeExpr → Bool
  | .apply owner _ => owner.isSpanHead
  | _ => false

/-- Structural substitution includes nested type constructors, not just signature strings. -/
def substituteType (arguments : List TypeExpr) : TypeExpr → Option TypeExpr
  | .parameter index => arguments[index]?
  | .ownerParameter _ => none
  | .byref element => TypeExpr.byref <$> substituteType arguments element
  | .pointer element => TypeExpr.pointer <$> substituteType arguments element
  | .array element => TypeExpr.array <$> substituteType arguments element
  | .functionPointer result parameters convention hasThis explicitThis => do
    return .functionPointer (← substituteType arguments result)
      (← substituteType arguments parameters) convention hasThis explicitThis
  | .signatureParameter head tail => do
    return .signatureParameter (← substituteType arguments head) (← substituteType arguments tail)
  | .modified required scope name element =>
    .modified required scope name <$> substituteType arguments element
  | .apply constructor argument => do
    return .apply (← substituteType arguments constructor) (← substituteType arguments argument)
  | type => some type

/-- Whether the type is an `apply` chain over the generic definition of a class, interface or
    delegate, so that a value of it is an object reference. -/
def TypeExpr.objectApplication : TypeExpr → Bool
  | .apply (.objectConstructor _ _) _ => true
  | .apply head _ => head.objectApplication
  | _ => false

/-- The scope and name of the class, interface or delegate definition an `apply` chain
    instantiates, or of that definition itself. -/
def TypeExpr.objectHead? : TypeExpr → Option (String × ClassName)
  | .objectConstructor scope name => some (scope, name)
  | .apply head _ => head.objectHead?
  | _ => none

/-- The receiver of an instance member of a generic class, as its definition states it: the
    class applied to its own parameters, numbered after the member's `methodArity` method
    parameters. -/
def openClassReceiver (scope : String) (name : ClassName) (methodArity ownerArity : Nat) :
    TypeExpr :=
  (List.range ownerArity).foldl (fun head index => .apply head (.parameter (methodArity + index)))
    (.objectConstructor scope name)

/-- Ordered candidate buckets retain every matching metadata entry. -/
def groupIndex {α κ : Type} [Ord κ] (key : α → κ) :
    List α → Std.TreeMap κ (List α)
  | [] => ∅
  | value :: rest =>
    let index := groupIndex key rest
    index.insert (key value) (value :: index.getD (key value) [])

/-- Each bucket is exactly the corresponding ordered filter of the input. -/
theorem groupIndex_get {α κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ]
    [BEq κ] [LawfulBEq κ] (key : α → κ) (values : List α) (query : κ) :
    (groupIndex key values).getD query [] = values.filter (fun value => key value == query) := by
  induction values with
  | nil => simp [groupIndex]
  | cons value rest ih =>
    simp only [groupIndex, Std.TreeMap.getD_insert, Std.compare_eq_iff_eq]
    by_cases same : key value = query
    · simp [same, ih]
    · simp [same, ih]

#print axioms groupIndex_get

/-- `runtimeScope` is the display name of `runtimeAssembly`, compared in bytes because display
    text does not reduce in the kernel; a version or token changed in only one of them fails it. -/
theorem runtimeScope_spells_runtimeAssembly :
    runtimeAssembly.culture = name!"" ∧
      (runtimeAssembly.name.bytes?.getD []).map Nat.toUInt8 ++
          keyBytes (", Version=" ++ runtimeAssembly.version.display ++
            ", Culture=neutral, PublicKeyToken=" ++
            publicKeyTokenText runtimeAssembly.publicKeyToken) =
        keyBytes runtimeScope := by
  decide +kernel

#print axioms runtimeScope_spells_runtimeAssembly

/-- A metadata column's bytes as a bucket key; every malformed code shares the empty key. -/
private def columnKey (column : MetadataName) : List UInt8 :=
  (column.bytes?.getD []).map Nat.toUInt8

/-- The namespace and simple name of every declaration level contribute to its type key. -/
private def ClassName.keyInto (name : ClassName) (rest : List (List UInt8)) : List (List UInt8) :=
  name.levels.foldr (fun level tail =>
    columnKey level.typeNamespace :: columnKey level.name :: tail) rest

/-- Constructor-delimited type buckets retain scopes and aggregate positions. Lookups through
    these keys still compare full identities, in case two encodings were to share a bucket. -/
def typeKeyInto : TypeExpr → List (List UInt8) → List (List UInt8)
  | .modified required scope name element, rest =>
    keyBytes (if required then "modreq" else "modopt") :: keyBytes scope :: keyBytes name ::
      typeKeyInto element rest
  | .void, rest => keyBytes "void" :: rest
  | .primitive type, rest => keyBytes "primitive" :: keyBytes (toString type.elementType) :: rest
  | .atom scope name _, rest => keyBytes "atom" :: keyBytes scope :: keyBytes name :: rest
  | .spelledModified scope spelling, rest =>
    keyBytes "spelledModified" :: keyBytes scope :: keyBytes spelling :: rest
  | .aggregate identity index, rest =>
    keyBytes "aggregate" :: keyBytes identity :: keyBytes (toString index) :: rest
  | .enum identity storage, rest =>
    keyBytes "enum" :: columnKey identity.assembly.name :: ClassName.keyInto ⟨identity.levels⟩
      (keyBytes "primitive" :: keyBytes (toString storage.primitive.elementType) :: rest)
  | .parameter index, rest => keyBytes "parameter" :: keyBytes (toString index) :: rest
  | .ownerParameter index, rest => keyBytes "ownerParameter" :: keyBytes (toString index) :: rest
  | .byref element, rest => keyBytes "byref" :: typeKeyInto element rest
  | .pointer element, rest => keyBytes "pointer" :: typeKeyInto element rest
  | .array element, rest => keyBytes "array" :: typeKeyInto element rest
  | .functionPointer result parameters convention hasThis explicitThis, rest =>
    keyBytes "functionPointer" :: keyBytes (toString convention) ::
      keyBytes (toString hasThis) :: keyBytes (toString explicitThis) ::
      typeKeyInto result (typeKeyInto parameters rest)
  | .signatureParameter head tail, rest =>
    keyBytes "signatureParameter" :: typeKeyInto head (typeKeyInto tail rest)
  | .constructor scope name, rest =>
    keyBytes "constructor" :: keyBytes scope :: name.keyInto rest
  | .objectConstructor scope name, rest =>
    keyBytes "objectConstructor" :: keyBytes scope :: name.keyInto rest
  | .apply constructor argument, rest =>
    keyBytes "apply" :: typeKeyInto constructor (typeKeyInto argument rest)
  | .object scope name, rest =>
    keyBytes "object" :: keyBytes scope :: name.keyInto rest

end CIL.Extraction
