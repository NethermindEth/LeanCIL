import CIL.Extraction.ModelTable
import CIL.Extraction.TransferKinds

/-! Runtime models for portable vector construction, lane counts, equality and typed transfers.
`Vector64` transfers are admitted at `ulong` only, where the vector is one 64-bit word. -/

namespace CIL.Extraction

/-- One vector declaration and the operation its admitted instantiations execute. -/
private inductive VectorMember where
  | create (width bits count : Nat)
  | combine
  | halves
  | span (width : Nat)
  | equal (width : Nat)
  | laneCount (width : Nat)
  | transfer (width : UnsafeVectorWidth) (store offset : Bool)

/-- The helper class or vector constructor, and its unscoped metadata spelling. -/
private def vectorOwnerName (width : Nat) := s!"System.Runtime.Intrinsics.Vector{width}"

/-- A signature component and the text the external member reference spells for it. -/
private abbrev VectorOperand := TypeExpr × String

/-- The runtime primitive and its full name. -/
private def primitiveOperand (type : PrimitiveType) : VectorOperand :=
  (.primitive type, type.display)

/-- The vector constructor applied to an open parameter or concrete element. -/
private def vectorOperand (width : Nat) (element : VectorOperand) : VectorOperand :=
  let head := vectorOwnerName width ++ "`1"
  (.apply (.constructor intrinsicsScope head) element.1, spelled! "{head}<{element.2}>")

/-- The single-word broadcast used by the AVX2 execution lemmas. -/
def broadcast256Method : MethodRef :=
  let word := TypeExpr.primitive .uint64
  { owner := .atom intrinsicsScope "System.Runtime.Intrinsics.Vector256" .classType,
    name := name!"Create", hasThis := false, genericArity := 0,
    returnType := .apply (.constructor intrinsicsScope "System.Runtime.Intrinsics.Vector256`1") word,
    parameters := [word] }

/-- The result and parameters of a declaration at the supplied type argument. -/
private def VectorMember.signature (member : VectorMember) (element : VectorOperand) :
    VectorOperand × List VectorOperand :=
  match member with
  | .create width bits count =>
    let word := primitiveOperand (if bits == 32 then .uint32 else .uint64)
    (vectorOperand width word, List.replicate count word)
  | .combine =>
    let word := primitiveOperand .uint64
    (vectorOperand 512 word, List.replicate 2 (vectorOperand 256 word))
  | .halves =>
    let word := primitiveOperand .uint64
    (vectorOperand 128 word, List.replicate 2 (vectorOperand 64 word))
  | .span width =>
    (vectorOperand width element, [(.apply (.constructor runtimeScope "System.ReadOnlySpan`1")
      element.1, spelled! "System.ReadOnlySpan`1<{element.2}>")])
  | .equal width =>
    (primitiveOperand .boolean, List.replicate 2 (vectorOperand width element))
  | .laneCount _ => (primitiveOperand .int32, [])
  | .transfer width store offset =>
    let vector := vectorOperand (width.bytes * 8) element
    let address := (TypeExpr.byref element.1, element.2 ++ "&")
    let tail := if offset then [primitiveOperand .uintPtr] else []
    (if store then (.void, "System.Void") else vector,
      (if store then [vector, address] else [address]) ++ tail)

/-- The byte extent of an admitted integer vector element. -/
private def vectorElementSize : PrimitiveType → Option Nat
  | .byte => some 1
  | .int32 | .uint32 => some 4
  | .int64 | .uint64 => some 8
  | _ => none

/-- The lane count of an admitted integer element in a fixed-width vector. -/
private def vectorCount (width : Nat) (owner : TypeExpr) : Option W32 := do
  let .apply _ (.primitive element) := owner | none
  let bytes ← vectorElementSize element
  return BitVec.ofNat 32 (width / (8 * bytes))

/-- The element stride of a closed unsafe vector helper. -/
private def transferElementSize (method : MethodRef) : Option Nat := do
  let [.primitive element] := method.methodArguments | none
  vectorElementSize element

/-- The checked operation or fixed lane count for this overload. -/
private def VectorMember.model (reader : CallLayouts) (method : MethodRef) :
    VectorMember → Option RuntimeModel
  | .create width bits count =>
    some (.intrinsic (.vector (if bits == 32 then .create32 width else .create64 width)) count)
  | .combine => some (.intrinsic (.vector .combine256) 2)
  -- A `Vector64<ulong>` is one `i64`, so joining two is creation from two lanes.
  | .halves => some (.intrinsic (.vector (.create64 128)) 2)
  | .span _ => (transferKind? reader method.returnType).map fun kind =>
      .memory (.marshalRead kind false)
  | .equal width => some (.intrinsic (.vector (.equalsAll width)) 2)
  | .laneCount width => (vectorCount width method.owner).map .constant
  | .transfer width store offset => (transferElementSize method).map fun size =>
      .memory (.vectorUnsafe width size store offset)

/-- The admitted element of a closed vector member, or byte for span construction. -/
private def VectorMember.element (member : VectorMember) (method : MethodRef) :
    Option VectorOperand :=
  match member with
  | .equal _ | .laneCount _ => do
    guard (integerVectorWidth method.owner).isSome
    let .apply _ (.primitive element) := method.owner | none
    return primitiveOperand element
  | .transfer width .. => do
    let [.primitive element] := method.methodArguments | none
    guard (vectorElementSize element).isSome
    guard (width != .vector64 || element == .uint64)
    return primitiveOperand element
  | _ => some (primitiveOperand .byte)

/-- The open operand and disjoint closed signature for one declaration in a reserved slot. -/
private def VectorMember.row (member : VectorMember) (width : Nat) (key : MetadataName)
    (name : String) : ModelOverload :=
  let generic := member matches .span _ | .transfer ..
  let genericOwner := member matches .equal _ | .laneCount _
  let argument : VectorOperand :=
    if genericOwner then (.ownerParameter 0, "!0") else (.parameter 0, "!!0")
  let (result, parameters) := member.signature argument
  let decl : OpenSignature :=
    { convention := if generic then 16 else 0, returnType := result.1,
      parameters := parameters.map Prod.fst }
  let owner := vectorOwnerName width
  let target (method : MethodRef) := do
    let element ← member.element method
    let declaring := if genericOwner then (vectorOperand width element).2 else owner
    let names := ",".intercalate (parameters.map Prod.snd)
    return spelled! "{intrinsicsScope}::{result.2} {declaring}::{name}({names})"
  let accepts (method : MethodRef) := (member.element method).any fun element =>
    let (closedResult, closedParams) := member.signature element
    let declaring :=
      if genericOwner then (vectorOperand width element).1
      else .atom intrinsicsScope owner .classType
    method.owner == declaring && method.name == key && !method.hasThis &&
      method.genericArity == (if generic then 1 else 0) &&
      method.methodArguments == (if generic then [element.1] else []) &&
      method.returnType == closedResult.1 && method.parameters == closedParams.map Prod.fst
  { operand := .external (fun _ => decl) name target, accepts,
    resolve := fun reader method => member.model reader method }

/-- A vector name owns all its overloads at the given owner head. -/
private def vectorSlot (width : Nat) (key : MetadataName) (name : String)
    (members : List VectorMember) (genericOwner := false) : ModelEntry :=
  let owner := vectorOwnerName width
  { opcode := .call, name := key, ownsName := true,
    owner := if genericOwner then .constructor intrinsicsScope (owner ++ "`1")
      else .atom intrinsicsScope owner .classType,
    overloads := members.map (fun member => member.row width key name) }

/-- The four scalar and span constructions of a 128- or 256-bit vector, and for 128 bits the
    join of two `Vector64<ulong>` halves. -/
private def createSlot (width : Nat) : ModelEntry :=
  vectorSlot width name!"Create" "Create"
    ([.create width 64 1, .create width 64 (width / 64), .create width 32 (width / 32),
      .span width] ++ if width == 128 then [.halves] else [])

/-- The declarations for portable construction, lane counts, equality and typed transfers. -/
def vectorHelperEntries : List ModelEntry :=
  [createSlot 128, createSlot 256, vectorSlot 512 name!"Create" "Create" [.combine],
   vectorSlot 128 name!"get_Count" "get_Count" [.laneCount 128] true,
   vectorSlot 256 name!"get_Count" "get_Count" [.laneCount 256] true,
   vectorSlot 128 name!"LoadUnsafe" "LoadUnsafe"
     [.transfer .vector128 false false, .transfer .vector128 false true],
   vectorSlot 128 name!"StoreUnsafe" "StoreUnsafe"
     [.transfer .vector128 true false, .transfer .vector128 true true],
   vectorSlot 256 name!"LoadUnsafe" "LoadUnsafe"
     [.transfer .vector256 false false, .transfer .vector256 false true],
   vectorSlot 256 name!"StoreUnsafe" "StoreUnsafe"
     [.transfer .vector256 true false, .transfer .vector256 true true],
   vectorSlot 64 name!"LoadUnsafe" "LoadUnsafe"
     [.transfer .vector64 false false, .transfer .vector64 false true],
   vectorSlot 64 name!"StoreUnsafe" "StoreUnsafe"
     [.transfer .vector64 true false, .transfer .vector64 true true]] ++
  [128, 256, 512].map (fun width =>
    vectorSlot width name!"op_Equality" "op_Equality" [.equal width] true)

/-- Every vector overload runs its declared intrinsic, constant or checked transfer. -/
theorem vectorHelperEntries_yields {property : RuntimeModel → Prop}
    (intrinsic : ∀ operation count, property (.intrinsic operation count))
    (constant : ∀ value, property (.constant value))
    (memory : ∀ operation, property (.memory operation)) :
    ∀ entry ∈ vectorHelperEntries, entry.Yields property := by
  have slot (width key name members genericOwner) :
      (vectorSlot width key name members genericOwner).Yields property := by
    intro reader method model found
    obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨member, _, rfl⟩ := List.mem_map.mp (ModelEntry.select?_mem selected)
    change member.model reader method = some model at resolved
    cases member <;> simp only [VectorMember.model, Option.map_eq_some_iff, Option.some.injEq]
      at resolved
    all_goals first
      | subst model; apply intrinsic
      | subst model; apply memory
      | obtain ⟨_, _, rfl⟩ := resolved; apply memory
      | obtain ⟨_, _, rfl⟩ := resolved; apply constant
  intro entry listed
  simp only [vectorHelperEntries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at listed
  rcases listed with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    ⟨_, _, rfl⟩ <;> apply slot

#print axioms vectorHelperEntries_yields

end CIL.Extraction
