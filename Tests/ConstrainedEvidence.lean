import CIL.Extraction.Constrained
import CIL.Extraction.ValueDecoding
import CIL.Extraction.CallAgreement
import Tests.Support
import Tests.Support.FixtureAssembly

/-! # Constrained-call evidence

These fixtures check receiver and interface dispatch, including the owner kind of a closed
generic struct, and the emitted calls and type tests against their metadata.
-/
namespace Tests.ConstrainedEvidence
open CIL CIL.Extraction

/-- ASCII acceleration retains Unicode metadata and malformed-name rejection. -/
theorem named_metadata_decoding :
    namedType (.aggregate "Fixture::Counter" 0) =
      some ("Fixture".toList, "Counter".toList) ∧
    namedType (.aggregate "Σcope::Counter" 0) = some ("Σcope".toList, "Counter".toList) ∧
    namedType (.atom "Fixturé" "Counter" .classType) = some ("Fixturé".toList, "Counter".toList) ∧
    namedType (.atom "Fixture" "Countér" .classType) = none ∧
    namedType (.aggregate "Fixture:Counter" 0) = none ∧
    namedType (.aggregate "Fixture::Counter[]" 0) = none ∧
    namedType (.atom "" "Counter" .classType) = none := by decide +kernel
#print axioms named_metadata_decoding

/-- The assembly every fixture type is declared in. -/
private def fixturePin : AssemblyPin := ⟨fixtureAssembly⟩
private def integer : TypeExpr := .primitive .int32
private def receiver : TypeExpr := .aggregate (fixtureScope ++ "::Counter") 0
private def interface : TypeExpr := .atom fixtureScope "IValue" .interfaceType
private def slot : DispatchMethod := {
  token := 5, name := "Read", hasThis := true, isPublic := true, isAbstract := true,
  isVirtual := true, hasBody := false, genericArity := 0, explicitThis := false,
  callingConvention := 0, attributes := 0, implementation := 0,
  returnType := integer, parameters := [], overrides := [] }
private def implementation : DispatchMethod := {
  slot with token := 21, isAbstract := false, hasBody := true }
private def concrete : DispatchType := {
  identity := receiver, valueType := true, interfaceType := false,
  interfaces := [interface], methods := [implementation], assembly := fixturePin }
private def declared : DispatchType := {
  identity := interface, valueType := false, interfaceType := true,
  interfaces := [], methods := [slot], assembly := fixturePin }
private def types := [concrete, declared]
private def site : CallSite := {
  declared := { convention := 0x20, returnType := integer },
  method := {
    owner := interface, name := name!"Read", hasThis := true, genericArity := 0,
    returnType := integer, parameters := [] },
  name := "Read", target := .managed 5, typeArguments := [], parameterCount := 0,
  returnsValue := true }
private def raw : RawMethod := {
  token := 1, owner := (fixtureScope ++ "::Caller"), hasThis := false, explicitThis := false,
  callingConvention := 0, attributes := 0, implementation := 0,
  returnType := integer, parameters := [.byref receiver], locals := [], initLocals := false,
  maxStack := 1, genericParameters := [], code :=
    [⟨0, 2, .none⟩, ⟨1, 65046, .type receiver⟩, ⟨7, 111, .call site⟩, ⟨12, 42, .none⟩] }
private def target : SpecializedMethod := ⟨[], { raw with
  token := 21, owner := (fixtureScope ++ "::Counter"), hasThis := true, parameters := [],
  code := [⟨0, 23, .none⟩, ⟨1, 42, .none⟩] }, fixturePin⟩
private def methods := [⟨[], raw, fixturePin⟩, target]
/-- The receiver load, the dropped prefix and `call` with its prefix, linked to the target. -/
private def constrainedEmitted (receiver : TypeExpr) (site : CallSite) : Method := {
  locals := [], returnsValue := true,
  code := [.ldarg 0, .nop, .call site.method { constrained := some receiver }, .ret],
  links := [(2, .direct 1)] }
private def emitted : Method := constrainedEmitted receiver site
/-- `emitted` with `op` in place of its call. -/
private def callAs (op : Instruction) : Method := { emitted with code := emitted.code.set 2 op }

theorem concrete_call_valid :
    ConstrainedCallsValid types methods raw [true, true, true, true] emitted := by decide +kernel
#print axioms concrete_call_valid

/-- A decoded call must link to the resolved body and name its dispatch receiver. -/
theorem forged_decoded_call_rejected :
    let valid := fun (source : RawMethod) (link : Nat) =>
      ConstrainedCallsValid types methods source [true, true, true, true]
        { emitted with
          code := Instruction.ofRawCode none source.code, links := [(2, .direct link)] }
    let other := raw.code.set 1 ⟨1, 0xFE16, .type (.aggregate (fixtureScope ++ "::Other") 1)⟩
    valid raw 1 ∧ ¬ valid raw 0 ∧ ¬ valid { raw with code := other } 1 := by
  decide +kernel
#print axioms forged_decoded_call_rejected

/-- A link to any body but the resolved implementation, or no direct link, is rejected. -/
theorem changed_target_rejected :
    ¬ ConstrainedCallsValid types methods raw [true, true, true, true]
      { emitted with links := [(2, .direct 0)] } ∧
    ¬ ConstrainedCallsValid types methods raw [true, true, true, true]
      { emitted with links := [] } ∧
    ¬ ConstrainedCallsValid types methods raw [true, true, true, true]
      { emitted with links := [(2, .virtual [(receiver, 1)])] } := by decide +kernel
#print axioms changed_target_rejected

/-- The emitted call names the site's method, carries the site's receiver as its prefix and is
    no tail call. -/
theorem changed_call_rejected :
    ¬ ConstrainedCallsValid types methods raw [true, true, true, true]
      (callAs (.call { site.method with hasThis := false } { constrained := some receiver })) ∧
    ¬ ConstrainedCallsValid types methods raw [true, true, true, true]
      (callAs (.call site.method)) ∧
    ¬ ConstrainedCallsValid types methods raw [true, true, true, true]
      (callAs (.call site.method { constrained := some interface })) ∧
    ¬ ConstrainedCallsValid types methods raw [true, true, true, true]
      (callAs (.call site.method { tail := true, constrained := some receiver })) := by
  decide +kernel
#print axioms changed_call_rejected

theorem prefix_bypass_rejected :
    ¬ ConstrainedCallsValid types methods
      { raw with code := raw.code.set 0 ⟨0, 43, .target 2⟩ }
      [true, true, true, true] emitted := by decide +kernel
#print axioms prefix_bypass_rejected

theorem missing_prefix_rejected :
    ¬ ConstrainedCallsValid types methods
      { raw with code := raw.code.set 1 ⟨1, 0, .none⟩ }
      [true, true, true, true] emitted := by decide +kernel
#print axioms missing_prefix_rejected

theorem changed_signature_rejected :
    ¬ ConstrainedCallsValid types
      [⟨[], raw, fixturePin⟩, { target with closed := { target.closed with returnType := .void } }]
      raw [true, true, true, true] emitted := by decide +kernel
#print axioms changed_signature_rejected

theorem ambiguous_implementation_rejected :
    resolveConstrained
      [{ concrete with methods := [implementation, { implementation with token := 22 }] }, declared]
      receiver site = none := by decide +kernel
#print axioms ambiguous_implementation_rejected

theorem explicit_override_precedes_implicit :
    (resolveConstrained
      [{ concrete with methods := [implementation,
        { implementation with
          token := 22, name := "IValue.Read", isPublic := false, overrides := [(5, interface)] }] }, declared]
      receiver site).map (·.method.token) = some 22 := by decide +kernel
#print axioms explicit_override_precedes_implicit

private def staticSlot : DispatchMethod := { slot with token := 6, hasThis := false }
private def staticImplementation : DispatchMethod := {
  staticSlot with token := 31, isAbstract := false, isVirtual := false, hasBody := true }
private def staticTypes : List DispatchType :=
  [{ concrete with methods := [staticImplementation] }, { declared with methods := [staticSlot] }]
private def staticSite : CallSite := { site with target := .managed 6, method.hasThis := false }
private def staticRaw : RawMethod := { raw with
  parameters := [], code := [⟨0, 65046, .type receiver⟩, ⟨6, 40, .call staticSite⟩, ⟨11, 42, .none⟩] }
private def staticTarget : SpecializedMethod := ⟨[], { raw with
  token := 31, owner := (fixtureScope ++ "::Counter"), parameters := [],
  code := [⟨0, 22, .none⟩, ⟨1, 42, .none⟩] }, fixturePin⟩
private def staticMethods := [⟨[], staticRaw, fixturePin⟩, staticTarget]
/-- The dropped prefix and the prefixed static `call` of `site` on `receiver`. -/
private def staticCall (receiver : TypeExpr) (site : CallSite) : Method := {
  locals := [], returnsValue := true,
  code := [.nop, .call site.method { constrained := some receiver }, .ret],
  links := [(1, .direct 1)] }
private def staticEmitted : Method := staticCall receiver staticSite
/-- The static slot's call with a receiver argument added. -/
private def receiverCall : Instruction :=
  .call { staticSite.method with hasThis := true } { constrained := some receiver }

/-- A static interface slot (`constrained. T; call`) resolves to the receiver's static
    implementation, called without a receiver argument. -/
theorem static_call_valid :
    ConstrainedCallsValid staticTypes staticMethods staticRaw [true, true, true] staticEmitted := by
  decide +kernel
#print axioms static_call_valid

theorem static_call_with_receiver_rejected :
    ¬ ConstrainedCallsValid staticTypes staticMethods staticRaw [true, true, true]
      { staticEmitted with code := staticEmitted.code.set 1 receiverCall } := by decide +kernel
#print axioms static_call_with_receiver_rejected

/-- `callvirt` never dispatches a static slot, and `call` never dispatches an instance slot. -/
theorem call_opcode_mismatch_rejected :
    ¬ ConstrainedCallsValid staticTypes staticMethods
      { staticRaw with code := staticRaw.code.set 1 ⟨6, 111, .call staticSite⟩ }
      [true, true, true] staticEmitted ∧
    ¬ ConstrainedCallsValid types methods
      { raw with code := raw.code.set 2 ⟨7, 40, .call site⟩ }
      [true, true, true, true] emitted := by decide +kernel
#print axioms call_opcode_mismatch_rejected

/-- A static slot is never implemented by an instance method or declared on the struct itself. -/
theorem static_slot_mismatches_rejected :
    resolveConstrained [concrete, { declared with methods := [staticSlot] }]
      receiver staticSite = none ∧
    resolveConstrained [{ concrete with methods := [{ staticImplementation with token := 6 }] }]
      receiver { staticSite with method.owner := receiver } = none := by decide +kernel
#print axioms static_slot_mismatches_rejected

/-- An instance default interface method slot is rejected even when the struct implements it:
    its body would run on a boxed receiver. -/
theorem default_interface_slot_rejected :
    resolveConstrained
      [concrete, { declared with methods := [{ slot with isAbstract := false, hasBody := true }] }]
      receiver site = none := by decide +kernel
#print axioms default_interface_slot_rejected

private def boolean : TypeExpr := .primitive .boolean
private def allowance : TypeExpr := .aggregate (fixtureScope ++ "::Allowance") 0
private def price : TypeExpr := .aggregate (fixtureScope ++ "::Price") 1
private def allowanceOwner : TypeExpr := .objectConstructor fixtureScope "IAllowance`1"
private def allowanceInterface : TypeExpr := .apply allowanceOwner allowance
/-- `static virtual bool Spend<TPrice>(ref TSelf self)` with a body, on `IAllowance<Allowance>`. -/
private def defaultSlot : DispatchMethod := {
  token := 40, name := "Spend", hasThis := false, isPublic := true, isAbstract := false,
  isVirtual := true, hasBody := true, genericArity := 1, explicitThis := false,
  callingConvention := 16, attributes := 0, implementation := 0,
  returnType := boolean, parameters := [.byref allowance], overrides := [],
  owner := allowanceOwner, ownerArguments := [allowance] }
/-- The struct's recorded generic implementation of the default slot. -/
private def genericOverride : DispatchMethod := {
  defaultSlot with
    token := 41, name := "IAllowance.Spend", isPublic := false, isVirtual := false,
    overrides := [(40, allowanceInterface)], owner := .void, ownerArguments := [] }
private def defaultConcrete : DispatchType := {
  identity := allowance, valueType := true, interfaceType := false,
  interfaces := [allowanceInterface], methods := [], assembly := fixturePin }
private def defaultDeclared : DispatchType := {
  identity := allowanceInterface, valueType := false, interfaceType := true,
  interfaces := [], methods := [defaultSlot], assembly := fixturePin }
private def defaultTypes := [defaultConcrete, defaultDeclared]
private def overrideTypes :=
  [{ defaultConcrete with methods := [genericOverride] }, defaultDeclared]
/-- `constrained. Allowance; call bool IAllowance<Allowance>::Spend<Price>(TSelf&)`. -/
private def defaultSite : CallSite := {
  declared := { convention := 0x10, returnType := boolean, parameters := [.byref (.parameter 0)] },
  method := {
    owner := allowanceInterface, name := name!"Spend", hasThis := false, genericArity := 1,
    returnType := boolean, parameters := [.byref allowance], methodArguments := [price] },
  name := "Spend", target := .managed 40, typeArguments := [price, allowance],
  ownerArgumentCount := 1, parameterCount := 1, returnsValue := true }
private def defaultRaw : RawMethod := { raw with
  parameters := [.byref allowance],
  code := [⟨0, 2, .none⟩, ⟨1, 65046, .type allowance⟩, ⟨7, 40, .call defaultSite⟩,
    ⟨12, 42, .none⟩] }
/-- The default body instantiated at `TPrice := Price` and `TSelf := Allowance`. -/
private def defaultTarget : SpecializedMethod := ⟨[price, allowance], { raw with
  token := 40, owner := (fixtureScope ++ "::IAllowance`1"), ownerArgumentCount := 1,
  returnType := boolean, parameters := [.byref allowance],
  code := [⟨0, 2, .none⟩, ⟨1, 42, .none⟩] }, fixturePin⟩
/-- The recorded override instantiated at `TPrice := Price`. -/
private def overrideTarget : SpecializedMethod := ⟨[price], { defaultTarget.closed with
  token := 41, owner := (fixtureScope ++ "::Allowance"), ownerArgumentCount := 0 }, fixturePin⟩
private def defaultEmitted : Method := constrainedEmitted allowance defaultSite

/-- Without an implementation on the receiver, a generic static virtual slot runs its own body,
    instantiated at the site's method and interface arguments. -/
theorem static_default_valid :
    resolveConstrained defaultTypes allowance defaultSite =
      some (.interfaceBody allowanceInterface defaultSlot) ∧
    ConstrainedCallsValid defaultTypes [⟨[], defaultRaw, fixturePin⟩, defaultTarget] defaultRaw
      [true, true, true, true] defaultEmitted := by decide +kernel
#print axioms static_default_valid

/-- A recorded generic override wins over the default body, and only it may be emitted. -/
theorem static_override_precedes_default :
    (resolveConstrained overrideTypes allowance defaultSite).map (·.method.token) = some 41 ∧
    ConstrainedCallsValid overrideTypes [⟨[], defaultRaw, fixturePin⟩, overrideTarget] defaultRaw
      [true, true, true, true] defaultEmitted ∧
    ¬ ConstrainedCallsValid overrideTypes [⟨[], defaultRaw, fixturePin⟩, defaultTarget] defaultRaw
      [true, true, true, true] defaultEmitted ∧
    ¬ ConstrainedCallsValid defaultTypes [⟨[], defaultRaw, fixturePin⟩, overrideTarget] defaultRaw
      [true, true, true, true] defaultEmitted := by decide +kernel
#print axioms static_override_precedes_default

/-- An unrecorded public same-signature method beside a default body is ambiguous, and an
    abstract generic slot with no implementation has no target. -/
theorem static_default_ambiguity_rejected :
    resolveConstrained [{ defaultConcrete with methods := [{ genericOverride with
        name := "Spend", isPublic := true, overrides := [] }] }, defaultDeclared]
      allowance defaultSite = none ∧
    resolveConstrained [defaultConcrete, { defaultDeclared with methods :=
        [{ defaultSlot with isAbstract := true, hasBody := false }] }]
      allowance defaultSite = none := by decide +kernel
#print axioms static_default_ambiguity_rejected

/-- The emitted instance must carry the site's method type argument, the site must supply
    exactly the slot's method arity, closed, and instance slots take no method arguments. -/
theorem static_default_arguments_rejected :
    ¬ ConstrainedCallsValid defaultTypes
      [⟨[], defaultRaw, fixturePin⟩, { defaultTarget with arguments := [allowance, allowance] }]
      defaultRaw [true, true, true, true] defaultEmitted ∧
    resolveConstrained defaultTypes allowance
      { defaultSite with typeArguments := [allowance] } = none ∧
    resolveConstrained defaultTypes allowance
      { defaultSite with typeArguments := [price, price, allowance] } = none ∧
    resolveConstrained defaultTypes allowance
      { defaultSite with typeArguments := [.parameter 0, allowance] } = none ∧
    resolveConstrained
      [{ concrete with methods :=
          [{ implementation with genericArity := 1, callingConvention := 16 }] },
        { declared with methods := [{ slot with genericArity := 1, callingConvention := 16 }] }]
      receiver { site with typeArguments := [integer] } = none := by
  decide +kernel
#print axioms static_default_arguments_rejected

/-- A default body is never reached through another interface instantiation, a receiver that
    does not implement it, or a default declared with mismatched owner metadata. -/
theorem static_default_owner_rejected :
    resolveConstrained [{ defaultConcrete with interfaces := [] }, defaultDeclared]
      allowance defaultSite = none ∧
    resolveConstrained [defaultConcrete, { defaultDeclared with methods :=
        [{ defaultSlot with ownerArguments := [price] }] }] allowance defaultSite = none ∧
    resolveConstrained [defaultConcrete, { defaultDeclared with methods :=
        [{ defaultSlot with owner := .objectConstructor "Other" "IAllowance`1" }] }]
      allowance defaultSite = none := by decide +kernel
#print axioms static_default_owner_rejected

private def derivedInterface : TypeExpr :=
  .apply (.objectConstructor fixtureScope "IRefund`1") allowance
/-- `IRefund<TSelf>`'s `MethodImpl` of `IAllowance<TSelf>.Spend<TPrice>`, closed at `Allowance`. -/
private def derivedBody : DispatchMethod := { genericOverride with
  token := 50, owner := .objectConstructor fixtureScope "IRefund`1",
  ownerArguments := [allowance] }
/-- `IRefund<TSelf> : IAllowance<TSelf>` re-implementing `IAllowance<TSelf>.Spend<TPrice>`. -/
private def derivedDeclared : DispatchType := {
  identity := derivedInterface, valueType := false, interfaceType := true,
  interfaces := [allowanceInterface], methods := [derivedBody], assembly := fixturePin }
private def derivedConcrete : DispatchType :=
  { defaultConcrete with interfaces := [allowanceInterface, derivedInterface] }
private def derivedTypes := [derivedConcrete, defaultDeclared, derivedDeclared]
/-- The derived interface's body instantiated at `TPrice := Price` and `TSelf := Allowance`. -/
private def derivedTarget : SpecializedMethod := ⟨[price, allowance], { defaultTarget.closed with
  token := 50, owner := (fixtureScope ++ "::IRefund`1") }, fixturePin⟩

/-- A derived interface of the receiver that re-implements the generic slot is more specific than
    the default body, so it runs, specialized at its own closed interface; emitting the less
    specific default instead is rejected. -/
theorem static_derived_body_valid :
    resolveConstrained derivedTypes allowance defaultSite =
      some (.interfaceBody derivedInterface derivedBody) ∧
    ConstrainedCallsValid derivedTypes [⟨[], defaultRaw, fixturePin⟩, derivedTarget] defaultRaw
      [true, true, true, true] defaultEmitted ∧
    ¬ ConstrainedCallsValid derivedTypes [⟨[], defaultRaw, fixturePin⟩, defaultTarget] defaultRaw
      [true, true, true, true] defaultEmitted ∧
    resolveConstrained [derivedConcrete, defaultDeclared, { derivedDeclared with methods := [] }]
      allowance defaultSite = some (.interfaceBody allowanceInterface defaultSlot) := by
  decide +kernel
#print axioms static_derived_body_valid

/-- Without the derived interface's entry, or when the receiver omits an inherited interface,
    an unseen body could be more specific, so selection fails closed. -/
theorem static_interface_closure_rejected :
    resolveConstrained [derivedConcrete, defaultDeclared] allowance defaultSite = none ∧
    resolveConstrained [defaultConcrete, { defaultDeclared with interfaces := [derivedInterface] }]
      allowance defaultSite = none := by decide +kernel
#print axioms static_interface_closure_rejected

private def scaleInterface : TypeExpr := .atom fixtureScope "IScale" .interfaceType
private def moreInterface : TypeExpr := .atom fixtureScope "IScaleMore" .interfaceType
private def mostInterface : TypeExpr := .atom fixtureScope "IScaleMost" .interfaceType
private def sideInterface : TypeExpr := .atom fixtureScope "IScaleSide" .interfaceType
private def scaled : TypeExpr := .aggregate (fixtureScope ++ "::Scaled") 2
/-- `static virtual int Scale()` with a body, declared on `IScale`. -/
private def scaleSlot : DispatchMethod := {
  staticSlot with token := 60, name := "Scale", isAbstract := false, hasBody := true }
/-- An interface-level `MethodImpl` of `IScale.Scale`, as C# emits for `static int IScale.Scale()`
    in a derived interface: private, static and not virtual. -/
private def scaleBody (token : Nat) : DispatchMethod :=
  { scaleSlot with
    token := token, name := "IScale.Scale", isPublic := false, isVirtual := false
    overrides := [(60, scaleInterface)] }
private def scaleEntry : DispatchType := {
  identity := scaleInterface, valueType := false, interfaceType := true, interfaces := [],
  methods := [scaleSlot], assembly := fixturePin }
/-- `IScaleMore : IScale`, `IScaleMost : IScaleMore` (listing only its direct base) and the
    unrelated `IScaleSide : IScale`, each re-implementing the slot. -/
private def moreEntry : DispatchType := { scaleEntry with
  identity := moreInterface, interfaces := [scaleInterface], methods := [scaleBody 61] }
private def mostEntry : DispatchType := { scaleEntry with
  identity := mostInterface, interfaces := [moreInterface], methods := [scaleBody 62] }
private def sideEntry : DispatchType := { scaleEntry with
  identity := sideInterface, interfaces := [scaleInterface], methods := [scaleBody 63] }
/-- An empty struct listing `interfaces`, which must include every inherited interface. -/
private def scaledEntry (interfaces : List TypeExpr) : DispatchType := {
  identity := scaled, valueType := true, interfaceType := false, interfaces, methods := [],
  assembly := fixturePin }
private def scaleSite : CallSite := {
  staticSite with method.owner := scaleInterface, name := "Scale", target := .managed 60 }
private def scaleRaw : RawMethod := { staticRaw with
  code := [⟨0, 65046, .type scaled⟩, ⟨6, 40, .call scaleSite⟩, ⟨11, 42, .none⟩] }
/-- The program body of the interface-level method `token` declared by `owner`. -/
private def scaleProgram (token : Nat) (owner : String) : SpecializedMethod :=
  ⟨[], { staticTarget.closed with token, owner }, fixturePin⟩
private def scaleChain := [scaledEntry [moreInterface, scaleInterface], scaleEntry, moreEntry]
private def scaleEmitted : Method := staticCall scaled scaleSite

/-- A derived interface's override of a static virtual slot runs instead of the default, and
    only its own program body may be emitted for the call. -/
theorem derived_override_valid :
    resolveConstrained scaleChain scaled scaleSite =
      some (.interfaceBody moreInterface (scaleBody 61)) ∧
    ConstrainedCallsValid scaleChain
      [⟨[], scaleRaw, fixturePin⟩, scaleProgram 61 (fixtureScope ++ "::IScaleMore")] scaleRaw
      [true, true, true]
      scaleEmitted ∧
    ¬ ConstrainedCallsValid scaleChain
      [⟨[], scaleRaw, fixturePin⟩, scaleProgram 60 (fixtureScope ++ "::IScale")] scaleRaw
      [true, true, true]
      scaleEmitted ∧
    ¬ ConstrainedCallsValid scaleChain
      [⟨[], scaleRaw, fixturePin⟩, scaleProgram 61 (fixtureScope ++ "::IScale")] scaleRaw
      [true, true, true]
      scaleEmitted := by decide +kernel
#print axioms derived_override_valid

/-- A derived interface supplies the body of a base `static abstract` slot. -/
theorem derived_body_for_abstract_valid :
    resolveConstrained [scaledEntry [moreInterface, scaleInterface],
        { scaleEntry with methods := [{ scaleSlot with isAbstract := true, hasBody := false }] },
        moreEntry] scaled scaleSite =
      some (.interfaceBody moreInterface (scaleBody 61)) := by decide +kernel
#print axioms derived_body_for_abstract_valid

/-- In a chain the most derived body wins, found through inheritance the catalog lists only
    transitively; a forged program method naming the intermediate body is rejected. -/
theorem most_derived_body_valid :
    resolveConstrained
      [scaledEntry [mostInterface, moreInterface, scaleInterface], scaleEntry, moreEntry,
        mostEntry] scaled scaleSite = some (.interfaceBody mostInterface (scaleBody 62)) ∧
    ¬ ConstrainedCallsValid
      [scaledEntry [mostInterface, moreInterface, scaleInterface], scaleEntry, moreEntry,
        mostEntry]
      [⟨[], scaleRaw, fixturePin⟩, scaleProgram 61 (fixtureScope ++ "::IScaleMore")] scaleRaw
      [true, true, true]
      scaleEmitted := by decide +kernel
#print axioms most_derived_body_valid

/-- Two unrelated interfaces overriding the slot leave no most specific body, so the call is
    rejected rather than resolved to either or to the default. -/
theorem diamond_rejected :
    resolveConstrained
      [scaledEntry [moreInterface, sideInterface, scaleInterface], scaleEntry, moreEntry,
        sideEntry] scaled scaleSite = none ∧
    ¬ ConstrainedCallsValid
      [scaledEntry [moreInterface, sideInterface, scaleInterface], scaleEntry, moreEntry,
        sideEntry]
      [⟨[], scaleRaw, fixturePin⟩, scaleProgram 60 (fixtureScope ++ "::IScale")] scaleRaw
      [true, true, true]
      scaleEmitted ∧
    resolveConstrained [scaledEntry [moreInterface, scaleInterface], scaleEntry,
        { moreEntry with methods := [scaleBody 61, scaleBody 64] }] scaled scaleSite = none := by
  decide +kernel
#print axioms diamond_rejected

/-- A derived interface that re-abstracts the slot is the most specific declaration, so the call
    has no body: neither the default nor a less derived body is selected. -/
theorem reabstraction_rejected :
    resolveConstrained [scaledEntry [moreInterface, scaleInterface], scaleEntry,
        { moreEntry with methods := [{ scaleBody 61 with isAbstract := true, hasBody := false }] }]
      scaled scaleSite = none ∧
    resolveConstrained
      [scaledEntry [mostInterface, moreInterface, scaleInterface], scaleEntry, moreEntry,
        { mostEntry with methods := [{ scaleBody 62 with isAbstract := true, hasBody := false }] }]
      scaled scaleSite = none := by decide +kernel
#print axioms reabstraction_rejected

/-- The receiver's own `MethodImpl` beats every interface-level body. -/
theorem struct_override_precedes_interfaces :
    resolveConstrained
      [{ scaledEntry [mostInterface, moreInterface, scaleInterface] with methods :=
          [{ staticImplementation with token := 70, overrides := [(60, scaleInterface)] }] },
        scaleEntry, moreEntry, mostEntry] scaled scaleSite =
      some (.implementation
        { staticImplementation with token := 70, overrides := [(60, scaleInterface)] }) := by
  decide +kernel
#print axioms struct_override_precedes_interfaces

private def appPin : AssemblyPin := ⟨unsignedAssembly name!"App"⟩
private def appScope : String := "App, Version=1.0.0.0, Culture=neutral, PublicKeyToken=null"
private def appReceiver : TypeExpr := .aggregate (appScope ++ "::Mine") 3
private def appConcrete : DispatchType :=
  { concrete with identity := appReceiver, methods := [staticImplementation], assembly := appPin }
private def appDeclared : DispatchType := { declared with methods := [staticSlot] }
private def appTypes : List DispatchType := [appConcrete, appDeclared]
private def appRaw : RawMethod := { staticRaw with
  code := [⟨0, 65046, .type appReceiver⟩, ⟨6, 40, .call staticSite⟩, ⟨11, 42, .none⟩] }
private def appTarget : SpecializedMethod :=
  ⟨[], { staticTarget.closed with owner := (appScope ++ "::Mine") }, appPin⟩
private def appEmitted : Method := staticCall appReceiver staticSite

/-- A struct of one pinned assembly implements a slot of another pinned assembly's interface, and
    the emitted body must carry the struct's own scope. -/
theorem cross_pin_implementation_valid :
    ConstrainedCallsValid appTypes [⟨[], appRaw, fixturePin⟩, appTarget] appRaw [true, true, true]
      appEmitted ∧
    ¬ ConstrainedCallsValid appTypes [⟨[], appRaw, fixturePin⟩, staticTarget] appRaw [true, true, true]
      appEmitted := by decide +kernel
#print axioms cross_pin_implementation_valid

/-- Every catalog entry dispatch reads must name a valid pin scoping its type: a receiver, slot
    interface or inherited interface moved to another scope fails closed. -/
theorem unpinned_catalog_rejected :
    resolveConstrained [{ appConcrete with assembly := fixturePin }, appDeclared]
      appReceiver staticSite = none ∧
    resolveConstrained [appConcrete, { appDeclared with assembly := appPin }]
      appReceiver staticSite = none ∧
    resolveConstrained [appConcrete,
        { appDeclared with assembly := ⟨unsignedAssembly name!"A:B"⟩ }]
      appReceiver staticSite = none ∧
    resolveConstrained [scaledEntry [moreInterface, scaleInterface], scaleEntry,
        { moreEntry with assembly := appPin }] scaled scaleSite = none := by decide +kernel
#print axioms unpinned_catalog_rejected

/-- Lowering keeps the default body's closed interface and method type argument, and moves an
    override to the receiver with only the method type argument. -/
theorem lowered_default_exact :
    (lowerConstrainedRaw defaultTypes defaultRaw).code[2]? =
      some ⟨7, 40, .call defaultSite⟩ ∧
    (lowerConstrainedRaw overrideTypes defaultRaw).code[2]? =
      some ⟨7, 40, .call { defaultSite with
        target := .managed 41, method.owner := allowance, typeArguments := [price],
        ownerArgumentCount := 0 }⟩ := by decide +kernel
#print axioms lowered_default_exact

theorem missing_interface_rejected :
    resolveConstrained [{ concrete with interfaces := [] }, declared] receiver site = none := by
  decide +kernel
#print axioms missing_interface_rejected

theorem reference_receiver_rejected :
    resolveConstrained [{ concrete with valueType := false }, declared] receiver site = none := by
  decide +kernel
#print axioms reference_receiver_rejected

/-- Even an unreachable switch arm cannot bypass the constrained prefix. -/
theorem unreachable_switch_bypass_rejected :
    ¬ ConstrainedCallsValid types methods
      { raw with code := raw.code.set 0 ⟨0, 69, .targets [3, 2, 2]⟩ }
      [false, true, true, true] emitted := by decide +kernel
#print axioms unreachable_switch_bypass_rejected

/-- A missing reachability entry is not an unreachable instruction exemption. -/
theorem short_reachability_rejected :
    ¬ ConstrainedCallsValid types methods raw [true, true, true] emitted := by decide +kernel
#print axioms short_reachability_rejected

/-- A branch to the prefix is allowed; only entering after it bypasses the receiver check. -/
theorem prefix_target_valid :
    ConstrainedCallsValid types methods
      { raw with code := raw.code.set 0 ⟨0, 43, .target 1⟩ }
      [true, true, true, true] emitted := by decide +kernel
#print axioms prefix_target_valid
/-- Lowering retains byte offsets while replacing the prefix and resolved call target. -/
theorem lowered_call_exact :
    (lowerConstrainedRaw types raw).code =
      [⟨0, 2, .none⟩, ⟨1, 0, .none⟩,
        ⟨7, 40, .call { site with target := .managed 21, method.owner := receiver }⟩,
        ⟨12, 42, .none⟩] := by decide +kernel
#print axioms lowered_call_exact

/-- Index zero has no prefix; lowering must not invent one through truncated subtraction. -/
theorem lowering_first_call_unchanged :
    lowerConstrainedRaw types { raw with code := [⟨0, 111, .call site⟩] } =
      { raw with code := [⟨0, 111, .call site⟩] } := by decide +kernel
#print axioms lowering_first_call_unchanged

/-- Failure to resolve metadata retains the original call for the later validator to reject. -/
theorem lowering_unresolved_call_retained :
    (lowerConstrainedRaw [] raw).code[2]? = raw.code[2]? := by decide +kernel
#print axioms lowering_unresolved_call_retained
/-- A trailing prefix cannot read a nonexistent next instruction from the streaming cursor. -/
theorem trailing_prefix_rejected :
    ¬ ConstrainedCallsValid types methods { raw with code := [⟨0, 65046, .type receiver⟩] }
      [true] { emitted with code := [.nop] } := by decide +kernel
#print axioms trailing_prefix_rejected

/-- Streaming completion still rejects extra emitted instructions. -/
theorem extra_emitted_rejected :
    ¬ ConstrainedCallsValid types methods raw [true, true, true, true]
      { emitted with code := emitted.code ++ [.nop] } := by decide +kernel
#print axioms extra_emitted_rejected
/-- Exact identities reject duplicates and distinguish aggregate indexes and assembly scopes. -/
theorem indexed_type_identity :
    (DispatchIndex.ofTypes [concrete, concrete, declared]).resolve receiver site = none ∧
    (DispatchIndex.ofTypes [concrete, declared]).resolve
      (.aggregate (fixtureScope ++ "::Counter") 1) site = none ∧
    (DispatchIndex.ofTypes [concrete, declared]).resolve receiver
      { site with method.owner := .atom "Other" "IValue" .interfaceType } = none := by
  decide +kernel
#print axioms indexed_type_identity

/-- Repeated override tokens do not duplicate one implementation; explicit still wins. -/
theorem indexed_override_precedence :
    ((DispatchIndex.ofTypes [{ concrete with methods := [implementation,
      { implementation with
        token := 22, name := "IValue.Read", isPublic := false, overrides := [(5, interface), (5, interface)] }] },
      declared]).resolve receiver site).map (·.method.token) = some 22 := by
  decide +kernel
#print axioms indexed_override_precedence

/-- Multiple matching methods remain ambiguous for token, explicit and implicit selection. -/
theorem indexed_method_ambiguity :
    (DispatchIndex.ofTypes [concrete, { declared with methods := [slot, slot] }]).resolve
      receiver site = none ∧
    (DispatchIndex.ofTypes [{ concrete with methods := [implementation, implementation] },
      declared]).resolve receiver site = none ∧
    (DispatchIndex.ofTypes [{ concrete with methods := [
      { implementation with overrides := [(5, interface)] },
      { implementation with token := 22, overrides := [(5, interface)] }] }, declared]).resolve
      receiver site = none := by decide +kernel
#print axioms indexed_method_ambiguity
private def genericOwner : TypeExpr := .constructor fixtureScope "Counter`1"
private def genericReceiver : TypeExpr :=
  .aggregate ((fixtureScope ++ "::Counter`1<") ++ runtimeScope ++ "::System.Int32>") 0
private def genericImplementation : DispatchMethod := {
  implementation with owner := genericOwner, ownerArguments := [integer] }
private def genericTypes : List DispatchType := [
  { concrete with identity := genericReceiver, methods := [genericImplementation] }, declared]
private def genericRaw : RawMethod := { raw with
  parameters := [.byref genericReceiver],
  code := raw.code.set 1 ⟨1, 65046, .type genericReceiver⟩ }
private def genericTarget : SpecializedMethod := ⟨[integer], {
  target.closed with owner := (fixtureScope ++ "::Counter`1"), ownerArgumentCount := 1 },
  fixturePin⟩
private def genericEmitted : Method := constrainedEmitted genericReceiver site

/-- Closed owner specialization composes with the existing exact constrained-call rule. -/
theorem generic_call_valid :
    ConstrainedCallsValid genericTypes [⟨[], genericRaw, fixturePin⟩, genericTarget]
      genericRaw [true, true, true, true] genericEmitted := by decide +kernel
#print axioms generic_call_valid

/-- A different specialization of the same method token cannot satisfy the receiver. -/
theorem changed_owner_arguments_rejected :
    ¬ ConstrainedCallsValid genericTypes [⟨[], genericRaw, fixturePin⟩,
      { genericTarget with arguments := [.primitive .int64] }]
      genericRaw [true, true, true, true] genericEmitted := by decide +kernel
#print axioms changed_owner_arguments_rejected

/-- The owner arity cannot be dropped while retaining a selected generic method body. -/
theorem changed_owner_arity_rejected :
    ¬ ConstrainedCallsValid genericTypes [⟨[], genericRaw, fixturePin⟩,
      { genericTarget with closed := { genericTarget.closed with ownerArgumentCount := 0 } }]
      genericRaw [true, true, true, true] genericEmitted := by decide +kernel
#print axioms changed_owner_arity_rejected

/-- Dispatch metadata cannot substitute a same-named owner from another assembly. -/
theorem changed_owner_scope_rejected :
    resolveConstrained [
      { concrete with identity := genericReceiver, methods := [
        { genericImplementation with owner := .constructor "Other" "Counter`1" }] }, declared]
      genericReceiver site = none := by decide +kernel
#print axioms changed_owner_scope_rejected

/-- The class head with the same scope and name as the generic struct. -/
private def classOwner : TypeExpr := .objectConstructor fixtureScope "Counter`1"

/-- A method with a class owner cannot implement an interface slot on the struct. -/
theorem class_implementation_owner_rejected :
    Not (ConstrainedCallsValid
      [{ concrete with identity := genericReceiver, methods := [
        { genericImplementation with owner := classOwner }] }, declared]
      [SpecializedMethod.mk [] genericRaw fixturePin, genericTarget] genericRaw
      [true, true, true, true] genericEmitted) := by decide +kernel
#print axioms class_implementation_owner_rejected

/-- A slot declared on the same-named class has no target on the struct receiver. -/
theorem class_declaring_owner_rejected :
    resolveConstrained genericTypes genericReceiver
      { site with
        method.owner := .apply classOwner integer, target := .managed 21,
        typeArguments := [integer], ownerArgumentCount := 1 } = none := by decide +kernel
#print axioms class_declaring_owner_rejected

/-- The struct lists the closed interface on which slot 5 is declared. -/
private def genericSlotTypes (owner : TypeExpr) : List DispatchType :=
  [{ concrete with
      identity := genericReceiver, interfaces := [.apply owner integer],
      methods := [genericImplementation] },
    { declared with identity := .apply owner integer }]

/-- An instance call of slot 5 on the supplied generic interface at Int32. -/
private def genericSlotSite (owner : TypeExpr) : CallSite :=
  { site with
    method.owner := .apply owner integer, typeArguments := [integer], ownerArgumentCount := 1 }

/-- The caller and its direct link to token 21 must agree with resolution of slot 5. -/
private def genericSlotCallValid (owner : TypeExpr) : Prop :=
  let callSite := genericSlotSite owner
  let caller := { genericRaw with code := genericRaw.code.set 2 (.mk 7 111 (.call callSite)) }
  ConstrainedCallsValid (genericSlotTypes owner) [.mk [] caller fixturePin, genericTarget] caller
    [true, true, true, true] (constrainedEmitted genericReceiver callSite)

/-- The receiver's own scoped type cannot also declare interface slot 5. -/
theorem conflicting_interface_slot_rejected :
    resolveConstrained (genericSlotTypes classOwner) genericReceiver
      (genericSlotSite classOwner) = none := by decide +kernel
#print axioms conflicting_interface_slot_rejected

/-- A link to token 21 cannot certify slot 5 on the conflicting interface. -/
theorem conflicting_interface_call_rejected : Not (genericSlotCallValid classOwner) := by
  unfold genericSlotCallValid
  decide +kernel
#print axioms conflicting_interface_call_rejected

/-- The same receiver implements slot 5 of a distinct closed generic interface with token 21. -/
theorem distinct_generic_interface_call_valid :
    genericSlotCallValid (.objectConstructor fixtureScope "IValue`1") := by
  unfold genericSlotCallValid
  decide +kernel
#print axioms distinct_generic_interface_call_valid

/-- A bare Counter constructor cannot select token 21 from the Counter<> aggregate. -/
theorem bare_constructor_slot_rejected :
    let counter : TypeExpr := .aggregate (fixtureScope ++ "::Counter<>") 0
    resolveConstrained [{ concrete with identity := counter, interfaces := [] }] counter
      { site with
        method.owner := .constructor fixtureScope "Counter", target := .managed 21,
        typeArguments := [], ownerArgumentCount := 0 } = none := by decide +kernel
#print axioms bare_constructor_slot_rejected

/-- A class of the fixture assembly that type tests name. -/
private def dogClass : TypeExpr := .object fixtureScope "Fixture.Dog"
private def dogEntry : DispatchType := {
  identity := dogClass, valueType := false, interfaceType := false, interfaces := [],
  methods := [], assembly := fixturePin }
/-- `castclass Dog` of the argument, returned. -/
private def castRaw : RawMethod := { raw with
  parameters := [dogClass], returnType := dogClass,
  code := [⟨0, 2, .none⟩, ⟨1, 116, .type dogClass⟩, ⟨6, 42, .none⟩] }
private def castEmitted : Method := {
  locals := [], returnsValue := true, code := [.ldarg 0, .castclass dogClass, .ret] }

/-- A cast to a pinned catalog class is a type test of that class. -/
theorem class_cast_valid :
    ConstrainedCallsValid [dogEntry] [⟨[], castRaw, fixturePin⟩] castRaw [true, true, true] castEmitted := by
  decide +kernel
#print axioms class_cast_valid

/-- An instance's lineage omits its interfaces, so a test against an interface is rejected. -/
theorem interface_cast_rejected :
    ¬ ConstrainedCallsValid [{ dogEntry with interfaceType := true }] [⟨[], castRaw, fixturePin⟩] castRaw
      [true, true, true] castEmitted := by decide +kernel
#print axioms interface_cast_rejected

/-- A class missing from the catalog is not known to be a pinned class. -/
theorem uncataloged_cast_rejected :
    ¬ ConstrainedCallsValid [] [⟨[], castRaw, fixturePin⟩] castRaw [true, true, true] castEmitted := by
  decide +kernel
#print axioms uncataloged_cast_rejected

/-- An instance's lineage omits `System.Object`, so a test against it is rejected. -/
theorem root_cast_rejected :
    let root : TypeExpr := .object fixtureScope "System.Object"
    ¬ ConstrainedCallsValid [{ dogEntry with identity := root }]
      [⟨[], { castRaw with code := [⟨0, 2, .none⟩, ⟨1, 116, .type root⟩, ⟨6, 42, .none⟩] }, fixturePin⟩]
      { castRaw with code := [⟨0, 2, .none⟩, ⟨1, 116, .type root⟩, ⟨6, 42, .none⟩] }
      [true, true, true]
      { castEmitted with code := [.ldarg 0, .castclass root, .ret] } := by decide +kernel
#print axioms root_cast_rejected

/-- A type test emitted for an instruction that is no cast is rejected. -/
theorem misplaced_test_rejected :
    ¬ ConstrainedCallsValid [dogEntry] [⟨[], castRaw, fixturePin⟩]
      { castRaw with code := [⟨0, 2, .none⟩, ⟨1, 0, .none⟩, ⟨2, 42, .none⟩] }
      [true, true, true] castEmitted := by decide +kernel
#print axioms misplaced_test_rejected

/-- A cast emitted for a raw `isinst` is rejected: a type test stays in the opcode it lowers. -/
theorem isinst_emitted_as_cast_rejected :
    ¬ ConstrainedCallsValid [dogEntry] [⟨[], castRaw, fixturePin⟩]
      { castRaw with code := [⟨0, 2, .none⟩, ⟨1, 117, .type dogClass⟩, ⟨6, 42, .none⟩] }
      [true, true, true] castEmitted := by decide +kernel
#print axioms isinst_emitted_as_cast_rejected

/-- `isinst Dog` of the argument, returned. -/
private def isinstRaw : RawMethod :=
  { castRaw with code := [⟨0, 2, .none⟩, ⟨1, 117, .type dogClass⟩, ⟨6, 42, .none⟩] }

/-- A raw `isinst` of a pinned catalog class emitted as `isinst` is valid. -/
theorem class_isinst_valid :
    ConstrainedCallsValid [dogEntry] [⟨[], isinstRaw, fixturePin⟩] isinstRaw [true, true, true]
      { castEmitted with code := [.ldarg 0, .isinst dogClass, .ret] } := by decide +kernel
#print axioms class_isinst_valid

/-- An `isinst` emitted for a raw `castclass` is rejected: the two differ on a failed test. -/
theorem cast_emitted_as_isinst_rejected :
    ¬ ConstrainedCallsValid [dogEntry] [⟨[], castRaw, fixturePin⟩] castRaw [true, true, true]
      { castEmitted with code := [.ldarg 0, .isinst dogClass, .ret] } := by decide +kernel
#print axioms cast_emitted_as_isinst_rejected

/-- `INumberBase<byte>.CreateTruncating<ushort>`, as a site on the closed `byte` states it. -/
private def truncatingSite : CallSite := {
  declared := createTruncatingDeclaration,
  method := {
    owner := numberBase .byte, name := name!"CreateTruncating", hasThis := false,
    genericArity := 1, returnType := .primitive .byte, parameters := [.primitive .uint16],
    methodArguments := [.primitive .uint16] },
  name := "CreateTruncating", target := .external "System.Runtime::CreateTruncating",
  typeArguments := [.primitive .uint16], parameterCount := 1, returnsValue := true }
/-- `ldarg.0; constrained. byte; call CreateTruncating<ushort>; ret`. -/
private def truncatingRaw : RawMethod := { raw with
  parameters := [.primitive .uint16],
  code := [⟨0, 2, .none⟩, ⟨1, 65046, .type (.primitive .byte)⟩, ⟨7, 40, .call truncatingSite⟩,
    ⟨12, 42, .none⟩] }
private def truncatingMethods : List SpecializedMethod := [⟨[], truncatingRaw, fixturePin⟩]
private def truncatingLive := [true, true, true, true]
/-- The decoded body: the prefix is dropped and the call keeps its method, with no link. -/
private def truncatingCode : List Instruction :=
  [.ldarg 0, .nop, .call truncatingSite.method {}, .ret]
private def truncatingEmitted : Method := {
  locals := [], returnsValue := true, code := truncatingCode }

/-- The slot on `byte` runs the conversion `byte` runs for its own `CreateTruncating`. -/
theorem truncating_slot_model :
    runtimeModel {} .call truncatingSite.method =
      some (.intrinsic (.scalar (.createTruncating 16 false 8 false)) 1) := by decide +kernel
#print axioms truncating_slot_model

/-- Under `constrained. byte` the slot decodes to a call of its method, which has a model.
    Lowering keeps the call, and the window accepts it unlinked. -/
theorem truncating_call_valid :
    methodCode .scalar {} [] truncatingLive truncatingRaw = truncatingCode ∧
    (lowerConstrainedRaw [] truncatingRaw).code =
      [⟨0, 2, .none⟩, ⟨1, 0, .none⟩, ⟨7, 40, .call truncatingSite⟩, ⟨12, 42, .none⟩] ∧
    ConstrainedCallsValid [] truncatingMethods truncatingRaw truncatingLive truncatingEmitted := by
  decide +kernel
#print axioms truncating_call_valid

/-- The slot's call with no prefix before it. -/
private def unprefixedRaw : RawMethod := { truncatingRaw with
  code := [⟨0, 2, .none⟩, ⟨1, 40, .call truncatingSite⟩, ⟨6, 42, .none⟩] }
/-- The slot's call under `constrained. sbyte`, which `INumberBase<byte>` does not name. -/
private def otherReceiverRaw : RawMethod := { truncatingRaw with
  code := truncatingRaw.code.set 1 ⟨1, 65046, .type (.primitive .sbyte)⟩ }

/-- The same call with no prefix decodes to a hole, and so does one under another receiver. -/
theorem truncating_call_requires_receiver :
    methodCode .scalar {} [] [true, true, true] unprefixedRaw =
      [.ldarg 0, .unadmitted 40, .ret] ∧
    methodCode .scalar {} [] truncatingLive otherReceiverRaw =
      [.ldarg 0, .nop, .unadmitted 40, .ret] := by decide +kernel
#print axioms truncating_call_requires_receiver

/-- The window refuses a link, a kept prefix, another method and a prefix on another type. -/
theorem truncating_call_mismatches_rejected :
    ¬ ConstrainedCallsValid [] truncatingMethods truncatingRaw truncatingLive
      { truncatingEmitted with links := [(2, .direct 0)] } ∧
    ¬ ConstrainedCallsValid [] truncatingMethods truncatingRaw truncatingLive
      { truncatingEmitted with code := [.ldarg 0, .nop,
        .call truncatingSite.method { constrained := some (.primitive .byte) }, .ret] } ∧
    ¬ ConstrainedCallsValid [] truncatingMethods truncatingRaw truncatingLive
      { truncatingEmitted with code := [.ldarg 0, .nop,
        .call { truncatingSite.method with name := name!"CreateSaturating" } {}, .ret] } ∧
    ¬ ConstrainedCallsValid [] truncatingMethods otherReceiverRaw truncatingLive
      truncatingEmitted := by decide +kernel
#print axioms truncating_call_mismatches_rejected

/-- The `call` of `truncatingSite` at offset 7. -/
private def truncatingCallRaw : RawInstruction := ⟨7, 40, .call truncatingSite⟩

/-- The slot takes its instruction from the runtime table only after `constrained. byte`.
    No prefix, another receiver, a `callvirt` and a `tail.` prefix leave it a hole.
    A call of any other owner takes it only with no prefix. -/
theorem truncating_slot_requires_prefix :
    modelSite (some ⟨1, 65046, .type (.primitive .byte)⟩) truncatingCallRaw = true ∧
    modelSite none truncatingCallRaw = false ∧
    modelSite (some ⟨1, 65046, .type (.primitive .sbyte)⟩) truncatingCallRaw = false ∧
    modelSite (some ⟨1, 65046, .type (.primitive .byte)⟩) ⟨7, 111, .call truncatingSite⟩ = false ∧
    modelSite (some ⟨1, 0xFE14, .none⟩) truncatingCallRaw = false ∧
    modelSite none ⟨7, 40, .call site⟩ = true ∧
    modelSite (some ⟨1, 65046, .type receiver⟩) ⟨7, 40, .call site⟩ = false ∧
    (runtimeCatalog.callRequirement (LayoutEnvironment.callLayouts {}) .scalar none
      truncatingCallRaw).accepts true (.call truncatingSite.method {}) = true := by decide +kernel
#print axioms truncating_slot_requires_prefix

/-- Only `INumberBase<self>` itself names an integer primitive `self`.
    A non-integer argument, another interface, a nested application and another scope name none. -/
theorem number_base_owner_exact :
    numberBaseSelf (numberBase .char) = some .char ∧
    numberBaseSelf (numberBase .uintPtr) = some .uintPtr ∧
    numberBaseSelf (numberBase .double) = none ∧
    numberBaseSelf (numberBase .boolean) = none ∧
    numberBaseSelf (genericMathInterface "System.Numerics.IBinaryInteger`1" .byte) = none ∧
    numberBaseSelf (.apply (.apply numberBaseHead (.primitive .byte)) (.primitive .byte)) = none ∧
    numberBaseSelf (.apply (.objectConstructor fixtureScope "System.Numerics.INumberBase`1")
      (.primitive .byte)) = none := by decide +kernel
#print axioms number_base_owner_exact

/-- `IBinaryInteger<!!0>` holds for an integer primitive at `!!0`, `char` and `nint` among them.
    It fails for a floating-point or Boolean primitive.
    It fails for an interface closed over another primitive and for another runtime interface. -/
theorem generic_math_constraints :
    let binaryInteger : TypeExpr :=
      .apply (.objectConstructor runtimeScope "System.Numerics.IBinaryInteger`1") (.parameter 0)
    openConstraintValid [] [.primitive .byte] (.primitive .byte) binaryInteger = true ∧
    openConstraintValid [] [.primitive .char] (.primitive .char) binaryInteger = true ∧
    openConstraintValid [] [.primitive .intPtr] (.primitive .intPtr) binaryInteger = true ∧
    openConstraintValid [] [.primitive .byte] (.primitive .byte)
      (.apply numberBaseHead (.parameter 0)) = true ∧
    openConstraintValid [] [.primitive .double] (.primitive .double) binaryInteger = false ∧
    openConstraintValid [] [.primitive .boolean] (.primitive .boolean) binaryInteger = false ∧
    openConstraintValid [] [.primitive .byte, .primitive .int32] (.primitive .byte)
      (.apply (.objectConstructor runtimeScope "System.Numerics.IBinaryInteger`1")
        (.parameter 1)) = false ∧
    openConstraintValid [] [.primitive .byte] (.primitive .byte)
      (.apply (.objectConstructor runtimeScope "System.IComparable`1") (.parameter 0)) = false := by
  decide +kernel
#print axioms generic_math_constraints

end Tests.ConstrainedEvidence
