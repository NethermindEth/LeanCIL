import Tests.Support.EnumIdentity
import CIL.Extraction.Scalars

/-! Enum buffers keep exact metadata identity through storage, calls and control-flow joins. -/

namespace Tests.EnumBufferEvidence
open CIL CIL.Extraction

/-- Two same-width enums deliberately differ only in their metadata name. -/
private def element (name : String) : TypeExpr :=
  .enum (Tests.enumIdentity name) .signed8

/-- A writable enum span over the supplied element type. -/
private def span (name : String) : TypeExpr :=
  .apply (.constructor runtimeScope "System.Span`1") (element name)

/-- A small method whose storage and return type share one enum identity. -/
private def method : RawMethod := {
  token := 1, owner := "Fixture", hasThis := false, explicitThis := false,
  callingConvention := 0, attributes := 0, implementation := 0,
  returnType := span "First", parameters := [span "First"], locals := [span "First"],
  initLocals := true, maxStack := 2, genericParameters := [], code := [] }

/-- All eight legal enum bases retain their exact identity and existing integer width. -/
theorem enum_storage_checked :
    [EnumStorage.signed8, .unsigned8, .signed16, .unsigned16, .signed32, .unsigned32, .signed64,
     .unsigned64].all
      (fun storage =>
        arrayElementType (.enum (Tests.enumIdentity "Choice") storage) ==
          some (.enumeration (Tests.enumIdentity "Choice") storage)) = true := by decide +kernel
#print axioms enum_storage_checked

/-- An enum takes the stack kind of its storage: a word for 32 bits, a double word for 64. -/
theorem enumScalarFollowsStorage :
    (scalarType (.enum (Tests.enumIdentity "E") .unsigned8),
      scalarType (.enum (Tests.enumIdentity "E") .signed32),
      scalarType (.enum (Tests.enumIdentity "E") .unsigned64)) = (.word32, .word32, .word64) := by
  decide +kernel
#print axioms enumScalarFollowsStorage

/-- Exact enum identity survives local stores and returns instead of becoming only a width. -/
theorem span_identity_checked :
    scalarTransfer method ⟨0, 10, .none⟩ [scalarType (span "First")] = some [] ∧
    scalarTransfer method ⟨0, 10, .none⟩ [scalarType (span "Second")] = none ∧
    scalarTransfer method ⟨0, 42, .none⟩ [scalarType (span "First")] = some [] ∧
    scalarTransfer method ⟨0, 42, .none⟩ [scalarType (span "Second")] = none := by
  decide +kernel
#print axioms span_identity_checked

/-- A method call cannot silently reinterpret one enum span as another. -/
theorem span_call_identity_checked :
    let call : RawInstruction := ⟨0, 40, .call {
      declared := { convention := 0, parameters := [span "First"] },
      method := {
        owner := .atom "Fixture" "Helpers" .classType, name := name!"Use", hasThis := false,
        genericArity := 0, returnType := .void, parameters := [span "First"] },
      name := "Use", target := .managed 2, typeArguments := [], parameterCount := 1,
      returnsValue := false }⟩
    scalarTransfer method call [scalarType (span "First")] = some [] ∧
    scalarTransfer method call [scalarType (span "Second")] = none := by decide +kernel
#print axioms span_call_identity_checked

/-- Typed element access rejects another enum token even when its byte width agrees. -/
theorem array_identity_checked :
    let stack := [ScalarKind.word32, scalarType (.array (element "First"))]
    (scalarTransfer method ⟨0, 163, .type (element "First")⟩ stack).isSome = true ∧
    scalarTransfer method ⟨0, 163, .type (element "Second")⟩ stack = none ∧
    scalarTransfer method ⟨0, 143, .type (element "Second")⟩ stack = none := by decide +kernel
#print axioms array_identity_checked

/-- Pointer-based in-place construction keeps the enum receiver's exact metadata identity. -/
theorem enum_local_constructor :
    let constructor : CallSite := {
      declared := {
        convention := 0x20, parameters := [.pointer .void, .primitive .int32] },
      method := {
        owner := span "First", name := name!".ctor", hasThis := true, genericArity := 0,
        returnType := .void, parameters := [.pointer .void, .primitive .int32] },
      name := ".ctor",
      target := .external (runtimeScope ++
        "::System.Void System.Span`1<First>::.ctor(System.Void*,System.Int32)"),
      typeArguments := [], parameterCount := 2, returnsValue := false }
    runtimeModel {} .call constructor.method = some (.spanInPlace (.reference 1 true)) ∧
    scalarTransfer method ⟨0, 40, .call constructor⟩
      [.word32, .reference, scalarType (.byref (span "First"))] = some [] ∧
    scalarTransfer method ⟨0, 40, .call constructor⟩
      [.word32, .reference, scalarType (.byref (span "Second"))] = none := by decide +kernel
#print axioms enum_local_constructor

/-- `Span<First>.get_Length`, which takes its span by reference. -/
private def length : RawInstruction := ⟨0, 40, .call {
  declared := { convention := 0x20, returnType := .primitive .int32, parameters := [] },
  method := {
    owner := span "First", name := name!"get_Length", hasThis := true, genericArity := 0,
    returnType := .primitive .int32, parameters := [] },
  name := "get_Length",
  target := .external (runtimeScope ++ "::System.Int32 System.Span`1<First>::get_Length()"),
  typeArguments := [], parameterCount := 0, returnsValue := true }⟩

/-- `ldflda` of the field `Data` of type `type` of a struct `Holder`. -/
private def fieldAddress (type : TypeExpr) : RawInstruction :=
  ⟨0, 124, .field (.aggregate "Fixture::Holder" 0) 0 type name!"Data" false⟩

/-- `ldflda` of an enum span field pushes the receiver kind `get_Length` takes, with the field's
    enum identity; the address of an integer or primitive span field stays a plain reference,
    which the enum span's member refuses. -/
theorem span_field_address_kind :
    scalarTransfer method (fieldAddress (span "First")) [.reference] =
      some [scalarType (.byref (span "First"))] ∧
    scalarTransfer method (fieldAddress (.primitive .int32)) [.reference] = some [.reference] ∧
    scalarTransfer method (fieldAddress (.apply (.constructor runtimeScope "System.Span`1")
      (.primitive .int32))) [.reference] = some [.reference] ∧
    scalarTransfer method length [scalarType (.byref (span "First"))] = some [.word32] ∧
    scalarTransfer method length [scalarType (.byref (span "Second"))] = none ∧
    scalarTransfer method length [.reference] = none := by decide +kernel
#print axioms span_field_address_kind

end Tests.EnumBufferEvidence
