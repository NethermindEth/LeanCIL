import CIL.Extraction.DecodedDefinition
import CIL.Extraction.DecodedMethod
import Tests.Support.RawDecoding

/-! Call decoding: a call, virtual call or construction decodes only with the link, binding or
model its operand needs, and an operand whose declaration, layout or prefix does not match its
model decodes to a hole. -/

namespace Tests.CallDecoding
open CIL CIL.Extraction

/-- A managed member with no runtime model, embedded in a static caller. -/
private def body (opcode : Nat) (owner : TypeExpr) (member : MetadataName) (name : String) :
    RawMethod := {
  token := 1, owner := "Fixture", hasThis := false, explicitThis := false, callingConvention := 0,
  attributes := 0, implementation := 0, returnType := .void, parameters := [], locals := [],
  initLocals := false, maxStack := 0, genericParameters := [],
  code := [⟨0, opcode, .call {
    method := {
      owner, name := member, hasThis := opcode != 40, genericArity := 0,
      returnType := .void, parameters := [] },
    declared := { convention := if opcode == 40 then 0 else 0x20 }, name, target := .managed 2,
    typeArguments := [], parameterCount := 0, returnsValue := false }⟩] }

/-- Removing a managed member's direct link leaves a hole tagged with its own opcode. -/
private def withoutLink (opcode : Nat) (member : MetadataName) (name : String) : Bool := Id.run do
  let source := body opcode (.object "Fixture" "Fixture") member name
  let some raw := source.code.head? | return false
  let requirement := fun link => runtimeCatalog.callRequirement
    (LayoutEnvironment.callLayouts {}) .scalar link raw
  return (requirement (some (.direct 0)) matches .linked) &&
    decide ((decodeRaw .scalar {} [] [true] source []).map Method.code =
      liveHoleAt 0 opcode) &&
    (requirement none).accepts false (.unadmitted opcode) &&
    !(requirement none).accepts true (.unadmitted opcode)

/-- A direct managed call requires its link. -/
theorem unclaimed : withoutLink 40 name!"Run" "Run" = true := rfl
#print axioms unclaimed

/-- A virtual managed call requires its dispatch binding. -/
theorem virtualCall : withoutLink 111 name!"Run" "Run" = true := rfl
#print axioms virtualCall

/-- A managed constructor requires its construction binding. -/
theorem construction : withoutLink 115 name!".ctor" ".ctor" = true := rfl
#print axioms construction

/-- No tuple constructor shares its lookup bucket with any other constructor. -/
theorem constructorBuckets :
    valueTupleEntries.all (fun entry =>
      ((runtimeModels.find? entry.key).map List.length) == some 1) = true := by
  decide +kernel

#print axioms constructorBuckets

/-- A nonzero layout index selects the tuple's row. A size mismatch there refuses the model
    even when the first row has the right size. -/
theorem tupleConstructorSize :
    let identity := integerTupleIdentity 3 "System.Byte"
    let method : MethodRef := {
      owner := .aggregate identity 1, name := name!".ctor", hasThis := true,
      genericArity := 0, returnType := .void, parameters := List.replicate 3 (.primitive .byte) }
    let raw : RawLayout := {
      identity, explicit := false, auto := true, packing := 0, declaredSize := 0,
      fields := List.replicate 3 ⟨.unsigned8, none⟩ }
    let layout := fun size =>
      (⟨⟨size, [⟨0, 1, false⟩, ⟨1, 1, false⟩, ⟨2, 1, false⟩]⟩, 4, []⟩ : ComputedLayout)
    let resolve := fun size => runtimeModel
      { rawLayouts := [raw, raw], layouts := #[layout 4, layout size] } .newobj method
    resolve 4 = some (.intrinsic (.scalar (.valueTuple 8 3 4)) 3) ∧ resolve 3 = none := by
  decide +kernel

#print axioms tupleConstructorSize

/-- Both helpers use the same scoped vector type in each occurrence of their type argument. -/
private def vectorSite (read : Bool) (element : PrimitiveType) : RawInstruction := Id.run do
  let vector := fun name => TypeExpr.apply (.constructor intrinsicsScope
    "System.Runtime.Intrinsics.Vector128`1") (.primitive name)
  let source := vector element
  let target := vector .uint64
  let arguments := if read then [source] else [source, target]
  let byteRef := TypeExpr.byref (.primitive .byte)
  let signature := if read then
    "!!0 System.Runtime.CompilerServices.Unsafe::ReadUnaligned(System.Byte&)"
    else "!!1 System.Runtime.CompilerServices.Unsafe::BitCast(!!0)"
  return ⟨0, 40, .call {
    method := {
      owner := .atom runtimeScope "System.Runtime.CompilerServices.Unsafe" .classType,
      name := if read then name!"ReadUnaligned" else name!"BitCast", hasThis := false,
      genericArity := arguments.length, methodArguments := arguments,
      parameters := [if read then byteRef else source],
      returnType := if read then source else target }
    declared := {
      convention := 0x10, returnType := .parameter (if read then 0 else 1),
      parameters := [if read then byteRef else .parameter 0] }
    name := if read then "ReadUnaligned" else "BitCast", typeArguments := arguments,
    target := .external s!"{runtimeScope}::{signature}", parameterCount := 1,
    returnsValue := true }⟩

/-- A change of vector element alone is sufficient to refuse either transfer. -/
theorem integerVectorTransfers :
    let decode := fun raw => methodCode .scalar {} [] [true]
      { body 40 .void name!"Run" "Run" with code := [raw] }
    let control := vectorSite false .byte
    (match control.operand with
      | .call site => decide (decode control = [.call site.method {}])
      | _ => false) = true ∧
      decode (vectorSite false .double) = [.unadmitted 40] ∧
      (match (vectorSite true .byte).operand with
       | .call site => decide (decode (vectorSite true .byte) = [.call site.method {}])
       | _ => false) = true ∧
      decode (vectorSite true .double) = [.unadmitted 40] := by decide +kernel

#print axioms integerVectorTransfers

/-- The one-instruction decoder requires a model for its live arithmetic call. -/
private def arithmeticCode (env : LayoutEnvironment) (site : CallSite) :=
  (decodeRaw .scalar env [] [true]
    { body 40 .void name!"Run" "Run" with code := [⟨0, 40, .call site⟩] } []).map Method.code

/-- Both arithmetic members bind the raw operand and the closed signature independently. -/
private def arithmeticChecks (env : LayoutEnvironment) (site : CallSite)
    (unsupported : CallSite) (expected : RuntimeModel) : Bool :=
  let method := site.method
  let wrong := TypeExpr.primitive .boolean
  let refusals := [
    { site with method.owner := .atom "Fixture" "System.Math" .classType },
    { site with method.name := name!"Wrong" }, { site with name := "Wrong" },
    { site with method.genericArity := 1 }, { site with method.hasThis := true },
    { site with parameterCount := site.parameterCount + 1 },
    { site with method.parameters := method.parameters.set 0 wrong },
    { site with method.returnType := wrong }, { site with declared.convention := 0x20 },
    { site with target := .external "Wrong" }, unsupported]
  runtimeModel env .call method == some expected &&
    decide (arithmeticCode env site = .ok [.call method {}]) &&
    refusals.all fun changed => decide (arithmeticCode env changed = liveHoleAt 0 40)

/-- A signed widening multiply accepts int32 input and rejects an int16 widening signature. -/
theorem bigMulBinding :
    let site := fun (element : PrimitiveType) =>
      let word := TypeExpr.primitive element
      let method : MethodRef := {
        owner := .atom runtimeScope "System.Math" .classType, name := name!"BigMul",
        hasThis := false,
        genericArity := 0, returnType := .primitive .int64,
        parameters := [word, word] }
      let target := s!"System.Int64 System.Math::BigMul({element.display},{element.display})"
      ({ method, name := "BigMul", declared := method.signature 0,
         target := .external s!"{runtimeScope}::{target}",
         typeArguments := [], parameterCount := 2, returnsValue := true } : CallSite)
    arithmeticChecks {} (site .int32) (site .int16)
      (.intrinsic (.scalar (.bigMul32 true)) 2) = true := by decide +kernel

#print axioms bigMulBinding

/-- A crossed result selects no arithmetic overload even before target text or layouts are read. -/
theorem arithmetic_result_signedness :
    let unsigned := TypeExpr.primitive .uint32
    let multiply : MethodRef := {
      owner := .atom runtimeScope "System.Math" .classType, name := name!"BigMul",
      hasThis := false,
      genericArity := 0, parameters := [unsigned, unsigned],
      returnType := .primitive .int64 }
    let pair := integerTupleIdentity 2
    let divide := { multiply with
      name := name!"DivRem", parameters := [int32Type, int32Type],
      returnType := .aggregate (pair "System.UInt32") 0 }
    let distinguishes := fun (crossed : MethodRef) (result : TypeExpr) =>
      (runtimeCatalog.table.entry? .call crossed).any fun entry =>
        (entry.select? { crossed with returnType := result }).isSome &&
          (entry.select? crossed).isNone
    distinguishes multiply (.primitive .uint64) ∧
      distinguishes divide (.aggregate (pair "System.Int32") 0) := by decide +kernel

#print axioms arithmetic_result_signedness

/-- DivRem binds the tuple's indexed declaration, both field types, packing and alignment. -/
theorem divRemTupleLayout :
    let pair := "System.ValueTuple`2<System.UInt64,System.UInt64>"
    let identity := integerTupleIdentity 2 "System.UInt64"
    let word := TypeExpr.primitive .uint64
    let method : MethodRef := {
      owner := .atom runtimeScope "System.Math" .classType, name := name!"DivRem",
      genericArity := 0, hasThis := false, returnType := .aggregate identity 1,
      parameters := [word, word] }
    let site : CallSite := {
      method, declared := method.signature 0, name := "DivRem",
      target := .external s!"{runtimeScope}::{pair} System.Math::DivRem(System.UInt64,System.UInt64)",
      typeArguments := [], parameterCount := 2, returnsValue := true }
    let row : RawLayout := {
      identity, auto := true, explicit := false, declaredSize := 0,
      packing := 0, fields := [⟨.unsigned64, none⟩, ⟨.unsigned64, none⟩] }
    let env := fun (raw : RawLayout) alignment =>
      let computed := (⟨⟨16, [⟨0, 8, false⟩, ⟨8, 8, false⟩]⟩, alignment, []⟩ : ComputedLayout)
      ({ rawLayouts := [{ row with identity := "Fixture" }, raw],
         layouts := #[computed, computed] } : LayoutEnvironment)
    let refused := fun raw alignment =>
      arithmeticCode (env raw alignment) site = liveHoleAt 0 40
    let boolean := TypeExpr.primitive .boolean
    let result := "System.ValueTuple`2<System.Boolean,System.Boolean>"
    let invalid := { method with
      parameters := [boolean, boolean]
      returnType := .aggregate (integerTupleIdentity 2 "System.Boolean") 1 }
    let target := s!"{result} System.Math::DivRem(System.Boolean,System.Boolean)"
    let unsupported := { site with
      method := invalid, declared := invalid.signature 0,
      target := .external (runtimeScope ++ "::" ++ target) }
    arithmeticChecks (env row 8) site unsupported (.intrinsic (.scalar (.divRem 64 false)) 2) ∧
      arithmeticCode (env row 8) { site with declared.returnType := .aggregate identity 0 } =
        liveHoleAt 0 40 ∧
      refused { row with fields := row.fields.set 0 ⟨.signed64, none⟩ } 8 ∧
      refused { row with fields := row.fields.set 1 ⟨.signed64, none⟩ } 8 ∧
      refused { row with fields := List.replicate 512 ⟨.unsigned64, none⟩ } 8 ∧
      refused { row with packing := 1 } 8 ∧ refused row 1 := by decide +kernel

#print axioms divRemTupleLayout

/-- The open vector parameter of Sum belongs to the method. -/
theorem sumDeclaration :
    let owner := "System.Runtime.Intrinsics.Vector128"
    let vector := TypeExpr.apply (.constructor intrinsicsScope (owner ++ "`1"))
    let word := TypeExpr.primitive .uint64
    let site : CallSite := {
      method := {
        owner := .atom intrinsicsScope owner .classType, name := name!"Sum", hasThis := false,
        genericArity := 1, methodArguments := [word], returnType := word,
        parameters := [vector word] }
      name := "Sum", parameterCount := 1, returnsValue := true, typeArguments := [word],
      declared := {
        convention := 0x10, returnType := .parameter 0, parameters := [vector (.parameter 0)] }
      target := .external s!"{intrinsicsScope}::!!0 {owner}::Sum({owner}`1<!!0>)" }
    runtimeModel {} .call site.method = some (.intrinsic (.vector (.sum64 128)) 1) ∧
      arithmeticCode {} site = .ok [.call site.method {}] ∧
      arithmeticCode {} { site with declared.parameters := [vector (.ownerParameter 0)] } =
        liveHoleAt 0 40 := by decide +kernel

#print axioms sumDeclaration

/-- A direct call to the length getter of a span of the fixture struct. -/
private def lengthBody : RawMethod :=
  let owner := TypeExpr.apply (.constructor runtimeScope "System.Span`1")
    (.aggregate "Fixture::Words" 0)
  let int := TypeExpr.primitive .int32
  let site : CallSite := {
    method := ⟨owner, name!"get_Length", true, 0, int, [], []⟩,
    declared := ⟨0x20, int, []⟩, name := "get_Length", typeArguments := [],
    target := .external s!"{runtimeScope}::System.Int32 System.Span`1<Words>::get_Length()",
    parameterCount := 0, returnsValue := true }
  { body 40 owner site.method.name site.name with code := [⟨0, 40, .call site⟩] }

/-- A resolving getter rejects an unrelated one-in, one-out operation. A getter outside
    the layouts and an unknown span member decode only to their opcode's hole. -/
theorem spanClaims :
    let int := TypeExpr.primitive .int32
    let rows : List RawLayout := [{
      identity := "Fixture::Words", explicit := false, packing := 0, declaredSize := 0,
      fields := [⟨.unsigned32, none⟩] }]
    let full : LayoutEnvironment :=
      { rawLayouts := rows, layouts := (computeLayouts rows).getD #[] }
    let unknown := body 40 (TypeExpr.apply (.constructor runtimeScope "System.Span`1") int)
      name!"Missing" "Missing"
    let missing := fun (source : RawMethod) (claim : SiteClaim) =>
      source.code.all fun raw => siteClaim {} none raw == claim &&
        !(runtimeCatalog.siteAgrees {} .scalar raw .pop none true) &&
        runtimeCatalog.siteAgrees {} .scalar raw (.unadmitted 40) none false &&
        decide ((decodeRaw .scalar {} [] [true] source []).map Method.code =
          liveHoleAt 0 40)
    (lengthBody.code.all fun raw => Id.run do
      let .call site := raw.operand | return false
      let lengthField : FieldRef := ⟨site.method.owner, 0, int, name!"_length"⟩
      return siteClaim full none raw == .model &&
        runtimeCatalog.siteAgrees full .scalar raw (.call site.method {}) none true &&
        !(runtimeCatalog.siteAgrees full .scalar raw (.ldflda lengthField) none true)) ∧
      missing lengthBody .model ∧ missing unknown .refused := by
  decide +kernel

#print axioms spanClaims

/-- The empty layout environment of the method with an unknown call. -/
private def emptyEnvironment : LayoutEnvironment := {}

cil_decoded_method unknownMethod := Method.ofRaw? .scalar emptyEnvironment [] [false]
  (body 40 (.atom "Fixture" "Fixture" .classType) name!"Missing" "Missing") []

/-- The generated code retains the opcode of the dead unresolved member. -/
theorem unknownMethodCode : unknownMethod.code = [.unadmitted 40] := rfl

#print axioms unknownMethodCode

/-- The linked instance slot takes the receiver type from the preceding constrained prefix. -/
private def constrainedSlot : CallSite := {
  method := {
    owner := .object "Fixture" "Fixture.Interface", name := name!"Read",
    hasThis := true, genericArity := 0, returnType := .void, parameters := [] },
  declared := { convention := 0x20 }, name := "Read", target := .managed 1, typeArguments := [],
  parameterCount := 0, returnsValue := false }

/-- Closed decoding preserves a constrained receiver at a linked call and refuses an unowned pc. -/
theorem constrainedLinkCode :
    let receiver := TypeExpr.primitive .int32
    let source := { body 111 constrainedSlot.declaringType name!"Read" "Read" with
      code := [⟨0, 0xFE16, .type receiver⟩, ⟨6, 111, .call constrainedSlot⟩] }
    let decode := fun links =>
      (decodeRaw .scalar {} links [true, true] source []).map Method.code
    decode [(1, .direct 1)] = .ok [.nop, .call constrainedSlot.method
      { constrained := some receiver }] ∧ decode [] = liveHoleAt 1 111 := by
  exact ⟨rfl, rfl⟩

#print axioms constrainedLinkCode

end Tests.CallDecoding
