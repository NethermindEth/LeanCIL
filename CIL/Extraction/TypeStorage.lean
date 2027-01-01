import CIL.Extraction.Parameters
import CIL.Extraction.MetadataText

/-!
# Storage from metadata types

Storage and callable representations of resolved metadata types used by extraction and execution.
-/

namespace CIL.Extraction

open scoped KernelDecisions
attribute [local instance high] conditionDecidable

/-- The exact `System.Runtime.Intrinsics` assembly identity; `runtimeScope` is in `TypeExpr`. -/
def intrinsicsScope : String :=
  metadata_text%
    "System.Runtime.Intrinsics, Version=11.0.0.0, Culture=neutral, PublicKeyToken=cc7b13ffcd2ddd51"

/-- Byte width of an admitted integer vector, bound to both exact runtime type identities. -/
def integerVectorWidth : TypeExpr → Option Nat
  | .apply (.constructor scope name) (.primitive element) =>
    if scope != intrinsicsScope || element ∉ [.byte, .int32, .uint32, .int64, .uint64] then none
    else if name == "System.Runtime.Intrinsics.Vector128`1" then some 16
    else if name == "System.Runtime.Intrinsics.Vector256`1" then some 32
    else if name == "System.Runtime.Intrinsics.Vector512`1" then some 64
    else none
  | _ => none

/-- The metadata name of the runtime's generic ArrayPool class. -/
def arrayPoolName : String :=
  metadata_text% "System.Buffers.ArrayPool`1"

/-- The exact runtime ArrayPool class instantiated with primitive integer storage. -/
def arrayPoolElement : TypeExpr → Option ArrayElement
  | .apply (.objectConstructor scope name) (.primitive element) =>
    if name == arrayPoolName && scope == runtimeScope then
      match element with
      | .sbyte => some .signed8 | .byte => some .unsigned8
      | .int16 => some .signed16 | .uint16 => some .unsigned16
      | .int32 => some .signed32 | .uint32 => some .unsigned32
      | .int64 => some .signed64 | .uint64 => some .unsigned64
      | .intPtr => some .nativeInt | .uintPtr => some .nativeUInt
      | .boolean => some .boolean | .char => some .character
      | _ => none
    else none
  | _ => none

/-- The exact `System.Collections` identity, the reference assembly defining `List<T>`. -/
def collectionsScope : String :=
  metadata_text%
    "System.Collections, Version=11.0.0.0, Culture=neutral, PublicKeyToken=b03f5f7f11d50a3a"

/-- The metadata name of the runtime's generic List class. -/
def listName : String :=
  metadata_text% "System.Collections.Generic.List`1"

/-- The element of the exact runtime List class instantiated with a primitive scalar. -/
def listElement : TypeExpr → Option ArrayElement
  | .apply (.objectConstructor scope name) (.primitive element) =>
    if name == listName && scope == collectionsScope then
      match element with
      | .sbyte => some .signed8 | .byte => some .unsigned8
      | .int16 => some .signed16 | .uint16 => some .unsigned16
      | .int32 => some .signed32 | .uint32 => some .unsigned32
      | .int64 => some .signed64 | .uint64 => some .unsigned64
      | .intPtr => some .nativeInt | .uintPtr => some .nativeUInt
      | .boolean => some .boolean | .char => some .character
      | _ => none
    else none
  | _ => none

/-- Closed spans, byte memories, integer vectors, primitive pools and primitive lists retain
    their applications. Other admitted generic structs use their layout index. -/
def objectApplicationAdmitted : TypeExpr → Bool
  | type@(.apply ..) => type.isRuntimeSpan || type.byteMemoryAccess?.isSome ||
      (integerVectorWidth type).isSome || (arrayPoolElement type).isSome || (listElement type).isSome
  | _ => true

/-- The storage of an enum over the primitive; `none` where `typeStorage` admits no enum. -/
def _root_.CIL.PrimitiveType.enumStorage : PrimitiveType → Option EnumStorage
  | .sbyte => some .signed8 | .byte => some .unsigned8
  | .int16 => some .signed16 | .uint16 => some .unsigned16
  | .int32 => some .signed32 | .uint32 => some .unsigned32
  | .int64 => some .signed64 | .uint64 => some .unsigned64
  | .boolean | .char | .single | .double | .intPtr | .uintPtr => none

/-- Whether a pointer to the primitive has reference storage: the integers and `Char`, not
    `Boolean` or the floating types. -/
def _root_.CIL.PrimitiveType.pointerStorage : PrimitiveType → Bool
  | .sbyte | .byte | .int16 | .uint16 | .char | .int32 | .uint32 | .int64 | .uint64 | .intPtr
  | .uintPtr => true
  | .boolean | .single | .double => false

/-- Primitive array element identity is derived from the typed runtime primitive. -/
def arrayElementType (type : TypeExpr) (aggregateWidth : Nat := 0) : Option ArrayElement :=
  match type with
  | .aggregate identity _ => some (.aggregate identity aggregateWidth)
  | type@(.apply (.constructor _ name) (.primitive element)) => do
    let width ← integerVectorWidth type
    return .vector ((← name.signatureName?) ++ "<" ++ element.display ++ ">") width
  | .enum identity storage => some (.enumeration identity storage)
  | .primitive type => type.arrayElement?
  | _ => none
/-- Primitive/vector widths are intrinsic; aggregate widths come from checked layout uses. -/
def spanElementWidth (type : TypeExpr) (aggregateWidth : Nat := 0) : Option Nat :=
  if let .aggregate .. := type then some aggregateWidth else
  ((arrayElementType type).map ArrayElement.width).orElse (fun _ => integerVectorWidth type)

/-- Exact span metadata, including element width and write capability. A memory is admitted
    only over bytes, and is stored as the byte view its `Span` gives. -/
def spanStorage (type : TypeExpr) (aggregateWidth : Nat := 0) : Option StorageType :=
  match type.spanApplication? with
  | some (elementType, writable) => do
    return .span (← spanElementWidth elementType aggregateWidth) writable
  | none => type.byteMemoryAccess?.map fun writable => .span 1 writable

/-- A span of a primitive element has the same element width and writability as a span field of
    a generic owner and as span storage, so the generic layout check and local storage agree. -/
theorem genericSpanField_spanStorage {type : TypeExpr} {element : PrimitiveType} {writable : Bool}
    (application : type.spanApplication? = some (.primitive element, writable)) :
    genericSpanField type = element.arrayElement?.map (fun array => .span array.width writable) ∧
    spanStorage type = element.arrayElement?.map (fun array => .span array.width writable) := by
  simp only [genericSpanField, spanStorage, application, spanElementWidth, arrayElementType,
    integerVectorWidth, true_and]
  cases element <;> rfl
#print axioms genericSpanField_spanStorage

/-- Whether a local has a supported span metadata shape; layouts are validated separately. -/
def spanLocal (type : TypeExpr) : Bool := (spanStorage type).isSome

/-- Callable identities retain scoped aggregate names, independent of layout-table ordering.
    Argument storage still validates the original index against the checked layout metadata. -/
def callableType : TypeExpr → TypeExpr
  | .aggregate identity _ => .aggregate identity 0
  | .byref element => .byref (callableType element)
  | .apply constructor argument => .apply (callableType constructor) (callableType argument)
  | .functionPointer result parameters convention hasThis explicitThis =>
    .functionPointer (callableType result) (callableType parameters) convention hasThis
      explicitThis
  | .signatureParameter head tail => .signatureParameter (callableType head) (callableType tail)
  | type => type

/-- Function pointers admit checked aggregates, integer vectors and integer/reference types. -/
def managedParameter : TypeExpr → Bool
  | .primitive type => type.fieldType?.isSome
  | .enum .. => true
  | .byref element => match element with
      | .primitive _ | .enum .. | .aggregate .. | .apply .. => managedParameter element
      | _ => false
  | .aggregate .. => true
  | type => (integerVectorWidth type).isSome

/-- Decode the ordered parameter chain without accepting another metadata constructor. -/
def managedParameters : TypeExpr → Option (List TypeExpr)
  | .void => some []
  | .signatureParameter head tail => do
    if !managedParameter head then none else pure ()
    return callableType head :: (← managedParameters tail)
  | _ => none

/-- Only the exact static managed convention gives callable provenance. -/
def managedSignature : TypeExpr → Option ManagedSignature
  | .functionPointer result parameters 0 false false => do
    if result != .void && !managedParameter result then none else pure ()
    return ⟨callableType result, ← managedParameters parameters⟩
  | _ => none

/-- Raw callable types must bind every aggregate index before their identity is canonicalized. -/
def callableLayoutsAt (layoutAt : Nat → Option RawLayout) : TypeExpr → Bool
  | .aggregate identity index => (layoutAt index).any (·.identity == identity)
  | .byref element => callableLayoutsAt layoutAt element
  | .functionPointer result parameters _ _ _ =>
    callableLayoutsAt layoutAt result && callableLayoutsAt layoutAt parameters
  | .signatureParameter head tail =>
    callableLayoutsAt layoutAt head && callableLayoutsAt layoutAt tail
  | _ => true

/-- Callable metadata binds every aggregate index in the declared layout list. -/
def callableLayoutsValid (layouts : List RawLayout) : TypeExpr → Bool :=
  callableLayoutsAt (layouts[·]?)

/-- Four-byte groups bound the nesting of equality decisions on long metadata identities. -/
private def equalBytes : List UInt8 → List UInt8 → Bool
  | a :: b :: c :: d :: left, w :: x :: y :: z :: right =>
    bif decide (a = w) && decide (b = x) && decide (c = y) && decide (d = z)
    then equalBytes left right else false
  | left, right => @decide (left = right) (@List.hasDecEq UInt8 UInt8.decEq left right)

/-- The grouped comparison accepts exactly equal byte sequences. -/
private theorem equalBytes_iff (left right : List UInt8) :
    equalBytes left right = true ↔ left = right := by
  fun_induction equalBytes <;> simp_all [List.cons.injEq, and_assoc]

#print axioms equalBytes_iff

/-- Two metadata identities are equal exactly when their UTF-8 bytes agree. -/
private def identityEq (left right : String) : Decidable (left = right) :=
  decidable_of_iff (equalBytes left.toByteArray.data.toList right.toByteArray.data.toList = true)
    (by rw [equalBytes_iff, Array.toList_inj, ← ByteArray.ext_iff, String.toByteArray_inj])

/-- Compiled storage checks use the native string comparison. -/
@[csimp] private theorem identityEq_eq : identityEq = String.decEq := by
  funext left right
  apply Subsingleton.elim

#print axioms identityEq_eq

/-- `System.Int128`, which the runtime models hold as the `v128` of its two's-complement bits. -/
def int128Type : TypeExpr := .atom runtimeScope "System.Int128" .valueType

/-- Whether `type` is `int128Type`. The name is compared before the whole type: it differs early
    for every other atom, while a runtime-scope atom shares the long scope string. -/
def isInt128 (type : TypeExpr) : Bool :=
  match type with
  | .atom _ name _ => name == "System.Int128" && type == int128Type
  | _ => false

/-- Decode storage independently from the exact metadata type identity. -/
def typeStorageAt (layoutAt : Nat → Option RawLayout) : TypeExpr → Option StorageType
  | type@(.apply (.objectConstructor ..) _) =>
    if (arrayPoolElement type).isSome || (listElement type).isSome then some .object else none
  | .primitive type => .field <$> type.fieldType?
  -- CoreLib defines its own primitives. Of the runtime-scope atoms only `Int128` has storage:
  -- its 16 little-endian bytes, as a 128-bit vector holds them.
  | type@(.atom scope name _) =>
    if scope = coreLibraryScope then .field <$> primitiveField name
    else if isInt128 type then some .vector128
    else none
  | .object _ _ => some .object
  | .aggregate identity index => do
    let metadata ← layoutAt index
    letI := identityEq metadata.identity identity
    if metadata.identity = identity then return .field (.aggregate index) else none
  | .enum _ storage => some (.field storage.fieldType)
  | .byref _ => some .reference
  -- An array of class references is itself an object on the heap.
  | .array (.object _ _) => some .object
  | .array (.aggregate identity index) => do
    let metadata ← layoutAt index
    if metadata.identity == identity && !metadata.byRefLike then
      some (.aggregateArray identity index) else none
  | .array element => match managedSignature element with
    | some signature => if callableLayoutsAt layoutAt element then some (.methodTable signature)
      else none
    | none => StorageType.array <$> arrayElementType element
  | type@(.functionPointer ..) => if callableLayoutsAt layoutAt type then
      StorageType.methodPointer <$> managedSignature type else none
  | .pointer (.primitive type) => if type.pointerStorage then some .reference else none
  | .pointer (.atom scope name .valueType) =>
    if scope == coreLibraryScope &&
        name ∈ ["System.SByte", "System.Byte", "System.Int16",
        "System.UInt16", "System.Char", "System.Int32", "System.UInt32", "System.Int64",
        "System.UInt64", "System.IntPtr", "System.UIntPtr"] then some .reference else none
  | .pointer (.enum ..) => some .reference
  | .pointer (.aggregate identity index) => do
    let metadata ← layoutAt index
    if metadata.identity == identity then some .reference else none
  | .pointer type => if (integerVectorWidth type).isSome then some .reference else none
  | type@(.apply (.constructor scope name) elementType) => do
    if let some storage := spanStorage type then
      if let .aggregate identity index := elementType then
        let metadata ← layoutAt index
        if metadata.identity != identity || metadata.byRefLike then none else
          return .aggregateSpan index (name == "System.Span`1")
      else return storage
    let .primitive element := elementType | none
    if scope != intrinsicsScope ||
        element ∉ [.uint64, .int64, .uint32, .int32, .byte, .double, .single] then none
    else if name = "System.Runtime.Intrinsics.Vector128`1" then some .vector128
    else if name = "System.Runtime.Intrinsics.Vector256`1" then some .vector256
    else if name = "System.Runtime.Intrinsics.Vector512`1" then some .vector512 else none
  | _ => none

/-- No primitive name selects a struct field kind. -/
theorem primitiveField_ne_aggregate (name : String) (index : Nat) :
    primitiveField name ≠ some (.aggregate index) := by
  intro found
  simp only [primitiveField, Option.map_eq_some_iff] at found
  obtain ⟨entry, found, aggregate⟩ := found
  have listed := (List.of_mem_zip (List.mem_of_find?_eq_some found)).2
  rw [aggregate] at listed
  repeat' (rcases listed with _ | ⟨_, listed⟩)

#print axioms primitiveField_ne_aggregate

/-- Only a struct type resolves to the field storage of a struct, and of its own index. -/
theorem typeStorageAt_field_aggregate {layoutAt : Nat → Option RawLayout} {type : TypeExpr}
    {index : Nat} (resolved : typeStorageAt layoutAt type = some (.field (.aggregate index))) :
    ∃ identity, type = .aggregate identity index := by
  have notSpan (type : TypeExpr) : spanStorage type ≠ some (.field (.aggregate index)) := by
    unfold spanStorage
    split <;> simp [bind, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  unfold typeStorageAt at resolved
  split at resolved <;> (repeat' split at resolved) <;>
    simp_all [Functor.map, Option.map_eq_some_iff, Option.bind_eq_some_iff,
      PrimitiveType.fieldType?_eq_primitiveField, primitiveField_ne_aggregate]
  · obtain ⟨_, _, _, same⟩ := resolved
    exact same
  · cases ‹EnumStorage› <;> cases resolved

#print axioms typeStorageAt_field_aggregate

/-- Storage of a type under the supplied raw metadata. -/
def typeStorage (layouts : List RawLayout) : TypeExpr → Option StorageType :=
  typeStorageAt (layouts[·]?)

/-- The struct field tag a field holding `type` is declared with: a primitive's kind, an enum's
    underlying kind, a checked struct's index, an integer vector's width and element lane, or a
    span's element width and access. -/
def fieldKind? (layouts : List RawLayout) (type : TypeExpr) : Option FieldType :=
  match typeStorage layouts type, type with
  | some (.field kind), _ => some kind
  | some (.span width writable), .apply head _ =>
    if head.isSpanHead then some (.span width writable) else none
  -- `typeStorage` has decided the vector's scope; the element primitive decides the lane.
  | some .vector128, .apply _ (.primitive element) =>
    FieldType.vector128 <$> element.fieldType?.bind VectorLane.ofField?
  | some .vector256, .apply _ (.primitive element) =>
    FieldType.vector256 <$> element.fieldType?.bind VectorLane.ofField?
  | _, _ => none

/-- The metadata name of the interpolated string handler. -/
private def interpolationHandlerName : String :=
  "System.Runtime.CompilerServices.DefaultInterpolatedStringHandler"

/-- The runtime handler type permitted as a local only in a folded interpolation. -/
def interpolationHandler : TypeExpr := .atom runtimeScope interpolationHandlerName .valueType

/-- The same handler in a caller that carries its CoreLib definition and the System.Runtime
    forwarder to it. -/
def coreInterpolationHandler : TypeExpr :=
  .atom coreLibraryScope interpolationHandlerName .valueType

/-- Whether a type is the interpolated string handler by its reference or its carried
    definition. -/
def isInterpolationHandler (type : TypeExpr) : Bool :=
  type == interpolationHandler || type == coreInterpolationHandler

/-- Storage accepted by Unsafe reference casts and element offsets. -/
def StorageType.isFieldOrVector : StorageType → Bool
  | .field _ | .vector128 | .vector256 | .vector512 => true
  | _ => false

end CIL.Extraction
