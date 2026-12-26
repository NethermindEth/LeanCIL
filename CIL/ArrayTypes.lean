import CIL.Identity

/-! # Reference-free array element types shared by extraction and checked storage -/

namespace CIL

/-- The eight CLI integer encodings permitted as enum backing storage. -/
inductive EnumStorage where
  | signed8 | unsigned8 | signed16 | unsigned16 | signed32 | unsigned32
  | signed64 | unsigned64
  deriving DecidableEq, Repr

/-- Every enum has one of the four supported nonzero integer storage widths. -/
def EnumStorage.width : EnumStorage → Nat
  | .signed8 | .unsigned8 => 1
  | .signed16 | .unsigned16 => 2
  | .signed32 | .unsigned32 => 4
  | .signed64 | .unsigned64 => 8

/-- The integer primitive an enum with this storage is encoded as. -/
def EnumStorage.primitive : EnumStorage → PrimitiveType
  | .signed8 => .sbyte | .unsigned8 => .byte | .signed16 => .int16 | .unsigned16 => .uint16
  | .signed32 => .int32 | .unsigned32 => .uint32 | .signed64 => .int64 | .unsigned64 => .uint64

/-- Only narrow signed enum loads need sign extension to the evaluation-stack width. -/
def EnumStorage.signed : EnumStorage → Bool
  | .signed8 | .signed16 => true
  | _ => false

/-- Exact reference-free array element identity and physical storage shape. -/
inductive ArrayElement where
  | signed8 | unsigned8 | signed16 | unsigned16 | signed32 | unsigned32
  | signed64 | unsigned64 | nativeInt | nativeUInt | boolean | character
  | enumeration (identity : TypeIdentity) (storage : EnumStorage)
  | aggregate (identity : String) (size : Nat)
  | vector (identity : String) (size : Nat)
  deriving DecidableEq, Repr

/-- Storage width on the admitted 64-bit runtime profiles. -/
def ArrayElement.width : ArrayElement → Nat
  | .signed8 | .unsigned8 | .boolean => 1
  | .signed16 | .unsigned16 | .character => 2
  | .signed32 | .unsigned32 => 4
  | .signed64 | .unsigned64 | .nativeInt | .nativeUInt => 8
  | .enumeration _ storage => storage.width
  | .aggregate _ size | .vector _ size => size

/-- Array payload alignment guaranteed by the admitted 64-bit CoreCLR deployment. -/
def ArrayElement.allocationAlignment (element : ArrayElement) : Nat :=
  match element with
  | .aggregate .. | .vector .. => 8
  | _ => element.width

/-- CoreCLR array component sizes occupy a nonzero 16-bit field. -/
def ArrayElement.allocationSupported (element : ArrayElement) : Bool :=
  0 < element.width && element.width < 2^16

/-- Narrow loads sign-extend signed integer and enum storage. -/
def ArrayElement.signed : ArrayElement → Bool
  | .signed8 | .signed16 => true
  | .enumeration _ storage => storage.signed
  | .unsigned8 | .unsigned16 | .signed32 | .unsigned32 | .signed64 | .unsigned64 | .nativeInt
  | .nativeUInt | .boolean | .character | .aggregate .. | .vector .. => false

/-- Struct and vector elements, which typed element accesses move as checked snapshots rather
    than as one numeric word. -/
def ArrayElement.composite : ArrayElement → Bool
  | .aggregate .. | .vector .. => true
  | .signed8 | .unsigned8 | .signed16 | .unsigned16 | .signed32 | .unsigned32 | .signed64
  | .unsigned64 | .nativeInt | .nativeUInt | .boolean | .character | .enumeration .. => false

/-- Native elements keep their stack kind distinct from fixed-width int64 elements. -/
def ArrayElement.native : ArrayElement → Bool
  | .nativeInt | .nativeUInt => true
  | _ => false

/-- Aggregate widths come from layout evidence, separately from exact metadata identity. -/
def ArrayElement.metadata : ArrayElement → ArrayElement
  | .aggregate identity _ => .aggregate identity 0
  | element => element

/-- The array element storage of a primitive; `none` for `Single` and `Double`. -/
def PrimitiveType.arrayElement? : PrimitiveType → Option ArrayElement
  | .sbyte => some .signed8 | .byte => some .unsigned8
  | .int16 => some .signed16 | .uint16 => some .unsigned16
  | .int32 => some .signed32 | .uint32 => some .unsigned32
  | .int64 => some .signed64 | .uint64 => some .unsigned64
  | .intPtr => some .nativeInt | .uintPtr => some .nativeUInt
  | .boolean => some .boolean | .char => some .character
  | .single | .double => none

end CIL
