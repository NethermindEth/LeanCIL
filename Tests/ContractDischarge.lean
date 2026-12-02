import Tests.WordFields
import CIL.Safety.CallingFields
import CIL.Safety.LocalSnapshotSteps

/-!
# Contract discharge, half-store composition, rereads, 512-byte statics, and stepping diagnostics

Regression coverage for:
- non-free-variable memory/reference terms during precondition matching (`closeConjunctByHead`),
- bundled consumer preconditions with extra readable inputs, operator pre-states, multi-home
  outputs, operand-word reads, and automatic distinctness of local homes from `WritableHomes`,
- composing two 16-byte half-width stores (and upper-half repair writes) into 32-byte readback
  and confinement,
- rereading a written 256-bit vector after writes to apart caller allocations,
- 512-byte literal RVA static lookup getters at default `maxRecDepth`, accessible `static*` facts,
  and direct composition inside a caller's snapshot walk,
- non-snapshot empty-footprint helper calls, `cil_contract_call` well-formedness lookup and
  diagnostics, missing-`form` diagnostics and write transport, post-entry snapshot formation, and
  substituting `CallResult.post` equalities before `ret`.
-/

namespace Tests.ContractDischarge

open CIL.Safety

/-- Pair 16-byte argument view helper. -/
private abbrev pairView (r : Reference) : ArgumentView := ⟨r, 16⟩

/-- 32-byte (four-word) argument view helper. -/
private abbrev wideView (r : Reference) : ArgumentView := ⟨r, 32⟩

/-- Minimal stub method used as a placeholder callee slot in synthetic test programs. -/
@[cil_code] private def stubCallee : CIL.Method := {
  code := [.ret], locals := [], localKinds := [], returnsValue := false }

@[cil_code] private def vector256UInt64 : CIL.Extraction.TypeExpr :=
  .apply (.constructor CIL.Extraction.intrinsicsScope "System.Runtime.Intrinsics.Vector256`1")
    (.primitive .uint64)

private def readOnlyByteSpanType : CIL.Extraction.TypeExpr :=
  .apply (.constructor CIL.Extraction.runtimeScope "System.ReadOnlySpan`1") (.primitive .byte)

private def readOnlyByteSpanCtor : CIL.Extraction.MethodRef := {
  owner := readOnlyByteSpanType
  name := name!".ctor"
  hasThis := true
  genericArity := 0
  parameters := [.pointer .void, .primitive .int32]
  returnType := .void }

private def byteGetRef : CIL.Extraction.MethodRef := {
  owner := .atom CIL.Extraction.runtimeScope "System.Runtime.InteropServices.MemoryMarshal"
    .classType
  name := name!"GetReference"
  hasThis := false
  genericArity := 1
  methodArguments := [.primitive .byte]
  parameters := [readOnlyByteSpanType]
  returnType := .byref (.primitive .byte) }

/-- Consumer-style `Prop` structure bundling `ValidCall` and `StaticWorldValid`. -/
private structure CallingCond (descriptors : List CIL.StaticDescriptor) (memory : Memory)
    (inputs outputs : List ArgumentView) : Prop where
  valid : ValidCall memory inputs outputs
  world : StaticWorldValid descriptors memory

/-- Consumer-style `bind_entry` `Checked` structure carrying `setup`, `EntryMemory`, and a
    `WritableHomes` projection method. -/
structure EntryChecked (body : CIL.Method) (args : List Value) (frame : Frame)
    (caller entered : Memory) (kinds : List CIL.LocalKind) (slots : List LocalSlot) : Prop where
  setup : enterFrame body args caller = .ok (frame, entered)
  entryMemory : EntryMemory caller entered
  homes : CompleteWritableHomes entered caller.nextIdentity kinds slots

theorem EntryChecked.writableHomes {body : CIL.Method} {args : List Value} {frame : Frame}
    {caller entered : Memory} {kinds : List CIL.LocalKind} {slots : List LocalSlot}
    (c : EntryChecked body args frame caller entered kinds slots) :
    WritableHomes entered caller.nextIdentity kinds slots :=
  c.homes.writable

#print axioms EntryChecked.writableHomes

/-! ## Non-FVar memory/reference precondition discharge -/

private def offsetReadRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Ops" .classType
  name := name!"ReadOffset8"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64)]
  returnType := .primitive .uint64 }

/-- Contract whose precondition contains a non-FVar offset reference (`{ r with offset := ... }`)
    that previously triggered an `Expr.fvarId!` panic in `closeConjunctByHead`. -/
private def offsetReadContract : MethodContract (Reference × CIL.W64) CIL.W64 where
  args input := [.reference (.address input.1)]
  results out := [.scalar (.i64 out)]
  pre input m :=
    ValidCall m [wideView input.1] [] ∧
    read m { input.1 with offset := input.1.offset + 8 } 8 1 =
      .ok (numberBytes input.2.toNat 8)
  footprint _ := []
  post input _ _ out := out = input.2

@[cil_code] private def callOffsetReadMethod : CIL.Method := {
  code := [.ldarg 0, .call offsetReadRef {}, .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(1, .direct 1)] }

/-- Precondition matching handles non-FVar offset reference expressions without panicking and
    instantiates the ghost word from a matching `read` hypothesis. -/
theorem non_fvar_reference_precondition_no_panic (memory : Memory) (inRef : Reference)
    (w : CIL.W64)
    (valid : ValidCall memory [wideView inRef] [])
    (wordRead : read memory { inRef with offset := inRef.offset + 8 } 8 1 =
      .ok (numberBytes w.toNat 8))
    (hCallee : offsetReadContract.Holds [callOffsetReadMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [callOffsetReadMethod, stubCallee] fuel 0 0
      [.reference (.address inRef)] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 w)]) := by
  cil_contract_steps [hCallee]
  obtain rfl := call.post
  rfl

#print axioms non_fvar_reference_precondition_no_panic

/-! ## Bundled preconditions, extra readable inputs, operator pre-states, multi-home outputs,
    operand-word reads, and automatic local-home apartness -/

private def extraInputCalleeRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Ops" .classType
  name := name!"CompareWithCopy"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64), .byref (.primitive .uint64)]
  returnType := .primitive .int32 }

private def extraInputContract (descriptors : List CIL.StaticDescriptor) :
    MethodContract (Reference × Reference) CIL.W32 where
  args input := [.reference (.address input.1), .reference (.address input.2)]
  results out := [.scalar (.i32 out)]
  pre input m := CallingCond descriptors m [pairView input.1, pairView input.2] []
  footprint _ := []
  post _ _ _ out := out = 1#32

@[cil_code] private def callWithExtraReadableInput : CIL.Method := {
  code := [.ldarg 0, .ldloca 0, .call extraInputCalleeRef {}, .ret]
  locals := [.aggregate (List.replicate 16 0)], localKinds := [.aggregate 16], returnsValue := true
  links := [(2, .direct 1)] }

/-- A callee requiring a bundled `CallingCond` with an extra readable local-home copy discharges
    automatically from caller `CallingCond` + `EntryChecked` + the home's read fact. -/
theorem bundled_calling_conditions_with_extra_readable_input
    (descriptors : List CIL.StaticDescriptor) (caller entered : Memory) (inRef h0 : Reference)
    (copyBytes : List (BitVec 8))
    (cond : CallingCond descriptors caller [pairView inRef] [])
    (checked : EntryChecked callWithExtraReadableInput [.reference (.address inRef)]
      ⟨0, [.bytes (.aggregate 16) h0], [h0.allocation], 0, []⟩ caller entered
      [.aggregate 16] [.bytes (.aggregate 16) h0])
    (copyRead : read entered h0 16 1 = .ok copyBytes)
    (hCallee : (extraInputContract descriptors).Holds
      [callWithExtraReadableInput, stubCallee] 1) :
    WP (Execution (fun fuel => run [callWithExtraReadableInput, stubCallee] fuel 0 0
      [.reference (.address inRef)]
      ⟨0, [.bytes (.aggregate 16) h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i32 1#32)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hCallee]
  obtain rfl := call.post
  rfl

#print axioms bundled_calling_conditions_with_extra_readable_input

private def binaryOpRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Ops" .classType
  name := name!"WrappingBinary"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64), .byref (.primitive .uint64),
    .byref (.primitive .uint64)]
  returnType := .void }

private def wrappingBinaryContract (descriptors : List CIL.StaticDescriptor)
    (outBytes : List (BitVec 8)) :
    MethodContract (Reference × Reference × Reference) Unit where
  args input := [.reference (.address input.1), .reference (.address input.2.1),
    .reference (.address input.2.2)]
  results _ := []
  pre input m :=
    CallingCond descriptors m [pairView input.1, pairView input.2.1] [pairView input.2.2]
  footprint input := [(input.2.2, 16)]
  post input _ after _ := read after input.2.2 16 1 = .ok outBytes

@[cil_code] private def operatorWrapperMethod : CIL.Method := {
  code := [.ldarg 2, .stloc 1, .ldarg 0, .ldarg 1, .ldloca 0, .call binaryOpRef {}, .ldloc 0, .ret]
  locals := [.aggregate (List.replicate 16 0), .i64 0]
  localKinds := [.aggregate 16, .word64], returnsValue := true
  links := [(5, .direct 1)] }

/-- An operator template discharges its callee's bundled `CallingCond` (combining post-entry
    `ValidCall`, home writability from `EntryChecked`, and `StaticWorldValid`) across an
    intervening local store without building a named `permitted` fact. -/
theorem operator_pre_state_discharged_across_entry_and_store
    (descriptors : List CIL.StaticDescriptor) (caller entered : Memory)
    (xRef yRef hOut hTmp : Reference) (tag : CIL.W64) (outBytes : List (BitVec 8))
    (cond : CallingCond descriptors caller [pairView xRef, pairView yRef] [])
    (checked : EntryChecked operatorWrapperMethod
      [.reference (.address xRef), .reference (.address yRef), .scalar (.i64 tag)]
      ⟨0, [.bytes (.aggregate 16) hOut, .bytes .word64 hTmp],
        [hOut.allocation, hTmp.allocation], 0, []⟩ caller entered
      [.aggregate 16, .word64] [.bytes (.aggregate 16) hOut, .bytes .word64 hTmp])
    (hOp : (wrappingBinaryContract descriptors outBytes).Holds
      [operatorWrapperMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [operatorWrapperMethod, stubCallee] fuel 0 0
      [.reference (.address xRef), .reference (.address yRef), .scalar (.i64 tag)]
      ⟨0, [.bytes (.aggregate 16) hOut, .bytes .word64 hTmp],
        [hOut.allocation, hTmp.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.aggregate outBytes)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hOp]
  rfl

#print axioms operator_pre_state_discharged_across_entry_and_store

private def prepareFourRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Ops" .classType
  name := name!"PrepareFour"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64), .byref (.primitive .uint64),
    .byref (.primitive .uint64), .byref (.primitive .uint64), .byref (.primitive .uint64)]
  returnType := .primitive .uint64 }

/-- Multi-home output contract mirroring `PrepareAdd`: four private local homes as outputs with
    pairwise distinctness and apartness from a caller output. -/
private def prepareFourContract (callerOut : Reference) :
    MethodContract (Reference × Reference × Reference × Reference × Reference) CIL.W64 where
  args input := [
    .reference (.address input.1),
    .reference (.address input.2.1),
    .reference (.address input.2.2.1),
    .reference (.address input.2.2.2.1),
    .reference (.address input.2.2.2.2)]
  results out := [.scalar (.i64 out)]
  pre input m :=
    let x := input.1
    let h0 := input.2.1
    let h1 := input.2.2.1
    let h2 := input.2.2.2.1
    let h3 := input.2.2.2.2
    ValidCall m [wideView x] [wideView h0, wideView h1, wideView h2, wideView h3] ∧
    h0.allocation ≠ h1.allocation ∧ h0.allocation ≠ h2.allocation ∧
    h0.allocation ≠ h3.allocation ∧ h1.allocation ≠ h2.allocation ∧
    h1.allocation ≠ h3.allocation ∧ h2.allocation ≠ h3.allocation ∧
    Apart h0 32 (callerOut, 32) ∧ Apart h1 32 (callerOut, 32)
  footprint _ := []
  post _ _ _ out := out = 7#64

@[cil_code] private def callPrepareFourMethod : CIL.Method := {
  code := [.ldarg 0, .ldloca 0, .ldloca 1, .ldloca 2, .ldloca 3,
    .call prepareFourRef {}, .ret]
  locals := [.aggregate (List.replicate 32 0), .aggregate (List.replicate 32 0),
    .aggregate (List.replicate 32 0), .aggregate (List.replicate 32 0)]
  localKinds := [.aggregate 32, .aggregate 32, .aggregate 32, .aggregate 32]
  returnsValue := true
  links := [(5, .direct 1)] }

/-- Four private local homes passed as callee outputs discharge `ValidCall`, all six pairwise
    allocation inequalities, and apartness from a caller output automatically from `WritableHomes`
    without manual `homes.distinct` or `prePrep`. -/
theorem four_private_homes_apartness_and_outputs_discharged
    (caller entered : Memory) (xRef callerOut h0 h1 h2 h3 : Reference)
    (valid : ValidCall caller [wideView xRef] [wideView callerOut])
    (entry : EntryMemory caller entered)
    (homes : CompleteWritableHomes entered caller.nextIdentity
      [.aggregate 32, .aggregate 32, .aggregate 32, .aggregate 32]
      [.bytes (.aggregate 32) h0, .bytes (.aggregate 32) h1,
       .bytes (.aggregate 32) h2, .bytes (.aggregate 32) h3])
    (hPrep : (prepareFourContract callerOut).Holds [callPrepareFourMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [callPrepareFourMethod, stubCallee] fuel 0 0
      [.reference (.address xRef), .reference (.address callerOut)]
      ⟨0, [.bytes (.aggregate 32) h0, .bytes (.aggregate 32) h1,
           .bytes (.aggregate 32) h2, .bytes (.aggregate 32) h3],
        [h0.allocation, h1.allocation, h2.allocation, h3.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i64 7#64)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hPrep]
  obtain rfl := call.post
  rfl

#print axioms four_private_homes_apartness_and_outputs_discharged

private def twoHomesCarryRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Ops" .classType
  name := name!"BorrowStep"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64), .byref (.primitive .uint64)]
  returnType := .primitive .uint64 }

private def twoHomesCarryContract : MethodContract (Reference × Reference) CIL.W64 where
  args input := [.reference (.address input.1), .reference (.address input.2)]
  results out := [.scalar (.i64 out)]
  pre input m :=
    ValidCall m [] [⟨input.1, 8⟩, ⟨input.2, 8⟩] ∧
    input.1.allocation ≠ input.2.allocation ∧
    Apart input.1 8 (input.2, 8)
  footprint _ := []
  post _ _ _ out := out = 3#64

@[cil_code] private def callTwoHomesMethod : CIL.Method := {
  code := [.ldloca 0, .ldloca 1, .call twoHomesCarryRef {}, .ret]
  locals := [.i64 0, .i64 0], localKinds := [.word64, .word64], returnsValue := true
  links := [(2, .direct 1)] }

/-- Distinct local homes passed by reference to one callee discharge both `≠` and `Apart`
    automatically from `WritableHomes`. -/
theorem distinct_local_homes_discharged_from_writableHomes
    (caller entered : Memory) (h0 h1 : Reference)
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64, .word64]
      [.bytes .word64 h0, .bytes .word64 h1])
    (formed : entered.WellFormed)
    (hBorrow : twoHomesCarryContract.Holds [callTwoHomesMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [callTwoHomesMethod, stubCallee] fuel 0 0 []
      ⟨0, [.bytes .word64 h0, .bytes .word64 h1], [h0.allocation, h1.allocation], 0, []⟩
      [] entered))
      (fun result => result.2 = [.scalar (.i64 3#64)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hBorrow]
  obtain rfl := call.post
  rfl

#print axioms distinct_local_homes_discharged_from_writableHomes

private def partialProductRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Ops" .classType
  name := name!"PartialProduct"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64), .byref (.primitive .uint64)]
  returnType := .primitive .uint64 }

/-- Partial-product helper whose precondition reads an operand word at offset 8 of a 32-byte input
    with a ghost `W64` parameter, mirroring Multiply partial-product helpers. -/
private def partialProductContract :
    MethodContract (Reference × Reference × CIL.W64) CIL.W64 where
  args input := [.reference (.address input.1), .reference (.address input.2.1)]
  results out := [.scalar (.i64 out)]
  pre input m :=
    ValidCall m [wideView input.1] [wideView input.2.1] ∧
    read m { input.1 with offset := input.1.offset + 8 } 8 1 =
      .ok (numberBytes input.2.2.toNat 8)
  footprint _ := []
  post input _ _ out := out = input.2.2

@[cil_code] private def callPartialProductAfterStore : CIL.Method := {
  code := [.ldarg 2, .stloc 0, .ldarg 0, .ldarg 1, .call partialProductRef {}, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(4, .direct 1)] }

/-- Operand-word reads of a caller's input view discharge automatically across frame entry and
    private local stores, unifying the ghost word with `(wideView inRef).word caller 8`. -/
theorem operand_word_read_discharged_across_entry_and_store
    (caller entered : Memory) (inRef outRef h0 : Reference) (tmp : CIL.W64)
    (valid : ValidCall caller [wideView inRef] [wideView outRef])
    (entry : EntryMemory caller entered)
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (hPart : partialProductContract.Holds [callPartialProductAfterStore, stubCallee] 1) :
    WP (Execution (fun fuel => run [callPartialProductAfterStore, stubCallee] fuel 0 0
      [.reference (.address inRef), .reference (.address outRef), .scalar (.i64 tmp)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i64 ((wideView inRef).word caller 8))]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hPart]
  obtain rfl := call.post
  rfl

#print axioms operand_word_read_discharged_across_entry_and_store

/-! ## Composing two 16-byte half-width stores and upper-half repair writes -/

/-- Two consecutive 16-byte `Vector128` writes compose directly into a 32-byte `read` of the
    concatenated `BitVec 256` value and `Confined [(out, 32)]` via `Confined.two_half_writes` and
    `numberBytes_bitvec_append`. -/
theorem two_vector128_half_stores_compose (m0 m1 m2 : Memory) (out : Reference)
    (vLow vHigh : CIL.Vector.V128)
    (covered : access m0 out 32 1 true = .ok ())
    (wLow : write m0 out (numberBytes vLow.toNat 16) 1 = .ok m1)
    (wHigh : write m1 { out with offset := out.offset + 16 }
      (numberBytes vHigh.toNat 16) 1 = .ok m2) :
    Confined [(out, 32)] m0 m2 ∧
    read m2 out 32 1 = .ok (numberBytes (vHigh ++ vLow).toNat 32) := by
  have covered2 : access m2 out (16 + 16) 1 true = .ok () :=
    write_preserves_access wHigh (write_preserves_access wLow covered)
  have ⟨confined, _, readback⟩ := Confined.two_half_writes covered2
    wLow (numberBytes_length _ _) wHigh (numberBytes_length _ _)
  rw [numberBytes_bitvec_append (left := 16) (right := 16) vLow vHigh] at readback
  exact ⟨confined, readback⟩

#print axioms two_vector128_half_stores_compose

/-- After two 16-byte stores and an intervening private-home step preserving memory below
    `watermark`, a second high-half repair write preserves the low 16 bytes and yields the
    repaired 32-byte readback and confinement via `Confined.repair_upper_write`. -/
theorem repair_upper_half_store_after_private_writes (m0 m1 m2 m3 m4 : Memory)
    (out : Reference) (watermark : Nat) (vLow vHigh1 vHigh2 : CIL.Vector.V128)
    (covered : access m0 out 32 1 true = .ok ())
    (wLow : write m0 out (numberBytes vLow.toNat 16) 1 = .ok m1)
    (wHigh1 : write m1 { out with offset := out.offset + 16 }
      (numberBytes vHigh1.toNat 16) 1 = .ok m2)
    (below : MemoryBelow watermark m2 m3) (grown : m2.nextIdentity ≤ m3.nextIdentity)
    (old : out.allocation < watermark) (within : m0.nextIdentity ≤ watermark)
    (wHigh2 : write m3 { out with offset := out.offset + 16 }
      (numberBytes vHigh2.toNat 16) 1 = .ok m4) :
    Confined [(out, 32)] m0 m4 ∧
    read m4 out 32 1 = .ok (numberBytes (vHigh2 ++ vLow).toNat 32) := by
  have covered2 : access m2 out (16 + 16) 1 true = .ok () :=
    write_preserves_access wHigh1 (write_preserves_access wLow covered)
  have ⟨initial, lowRead, _⟩ := Confined.two_half_writes covered2
    wLow (numberBytes_length _ _) wHigh1 (numberBytes_length _ _)
  have covered4 : access m4 out (16 + 16) 1 true = .ok () :=
    write_preserves_access wHigh2 ((below.access out old (16 + 16) 1 true).trans covered2)
  have ⟨confined, _, readback⟩ := Confined.repair_upper_write initial lowRead below grown
    old within wHigh2 (numberBytes_length _ _) covered4
  rw [numberBytes_bitvec_append (left := 16) (right := 16) vLow vHigh2] at readback
  exact ⟨confined, readback⟩

#print axioms repair_upper_half_store_after_private_writes

/-! ## Vector reread across writes to apart caller allocations -/

@[cil_code] private def writeThreeThenRereadFirst : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [
    .ldarg 0, .ldarg 3, .stobj vector256UInt64,
    .ldarg 1, .ldarg 4, .stobj vector256UInt64,
    .ldarg 2, .ldarg 5, .stobj vector256UInt64,
    .ldarg 0, .ldobj vector256UInt64, .stloc 0,
    .ldarg 0, .ldobj vector256UInt64, .pop,
    .ldloc 0, .ret]
  locals := [.v256 0], localKinds := [.vector256], returnsValue := true }

/-- Writing three apart caller `Vector256` outputs (`sum`, `m`, `i`) and rereading `sum` twice
    steps automatically in snapshot mode without manual `read_apart` or `load_vector` facts. -/
theorem vector256_reread_across_apart_caller_writes (caller entered : Memory)
    (sumRef mRef iRef h0 : Reference) (vSum vM vI : CIL.Vector.V256)
    (valid : ValidCall caller [] [wideView sumRef, wideView mRef, wideView iRef])
    (entry : EntryMemory caller entered)
    (homes : CompleteWritableHomes entered caller.nextIdentity [.vector256]
      [.bytes .vector256 h0])
    (apartM : Apart sumRef 32 (mRef, 32))
    (apartI : Apart sumRef 32 (iRef, 32)) :
    WP (Execution (fun fuel => run [writeThreeThenRereadFirst] fuel 0 0
      [.reference (.address sumRef), .reference (.address mRef), .reference (.address iRef),
       .scalar (.v256 vSum), .scalar (.v256 vM), .scalar (.v256 vI)]
      ⟨0, [.bytes .vector256 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.v256 vSum)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  rfl

#print axioms vector256_reread_across_apart_caller_writes

/-! ## 512-byte literal RVA static lookup getter at default `maxRecDepth` and caller walk -/

/-- Concrete 512-byte literal lookup table (same representation as extracted RVA byte tables). -/
private def cascadeTable512 : List (BitVec 8) := [
  0#8, 1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 8#8, 9#8, 10#8, 11#8, 12#8, 13#8, 14#8, 15#8,
  16#8, 17#8, 18#8, 19#8, 20#8, 21#8, 22#8, 23#8, 24#8, 25#8, 26#8, 27#8, 28#8, 29#8, 30#8, 31#8,
  32#8, 33#8, 34#8, 35#8, 36#8, 37#8, 38#8, 39#8, 40#8, 41#8, 42#8, 43#8, 44#8, 45#8, 46#8, 47#8,
  48#8, 49#8, 50#8, 51#8, 52#8, 53#8, 54#8, 55#8, 56#8, 57#8, 58#8, 59#8, 60#8, 61#8, 62#8, 63#8,
  64#8, 65#8, 66#8, 67#8, 68#8, 69#8, 70#8, 71#8, 72#8, 73#8, 74#8, 75#8, 76#8, 77#8, 78#8, 79#8,
  80#8, 81#8, 82#8, 83#8, 84#8, 85#8, 86#8, 87#8, 88#8, 89#8, 90#8, 91#8, 92#8, 93#8, 94#8, 95#8,
  96#8, 97#8, 98#8, 99#8, 100#8, 101#8, 102#8, 103#8, 104#8, 105#8, 106#8, 107#8, 108#8, 109#8,
  110#8, 111#8, 112#8, 113#8, 114#8, 115#8, 116#8, 117#8, 118#8, 119#8, 120#8, 121#8, 122#8, 123#8,
  124#8, 125#8, 126#8, 127#8, 128#8, 129#8, 130#8, 131#8, 132#8, 133#8, 134#8, 135#8, 136#8, 137#8,
  138#8, 139#8, 140#8, 141#8, 142#8, 143#8, 144#8, 145#8, 146#8, 147#8, 148#8, 149#8, 150#8, 151#8,
  152#8, 153#8, 154#8, 155#8, 156#8, 157#8, 158#8, 159#8, 160#8, 161#8, 162#8, 163#8, 164#8, 165#8,
  166#8, 167#8, 168#8, 169#8, 170#8, 171#8, 172#8, 173#8, 174#8, 175#8, 176#8, 177#8, 178#8, 179#8,
  180#8, 181#8, 182#8, 183#8, 184#8, 185#8, 186#8, 187#8, 188#8, 189#8, 190#8, 191#8, 192#8, 193#8,
  194#8, 195#8, 196#8, 197#8, 198#8, 199#8, 200#8, 201#8, 202#8, 203#8, 204#8, 205#8, 206#8, 207#8,
  208#8, 209#8, 210#8, 211#8, 212#8, 213#8, 214#8, 215#8, 216#8, 217#8, 218#8, 219#8, 220#8, 221#8,
  222#8, 223#8, 224#8, 225#8, 226#8, 227#8, 228#8, 229#8, 230#8, 231#8, 232#8, 233#8, 234#8, 235#8,
  236#8, 237#8, 238#8, 239#8, 240#8, 241#8, 242#8, 243#8, 244#8, 245#8, 246#8, 247#8, 248#8, 249#8,
  250#8, 251#8, 252#8, 253#8, 254#8, 255#8,
  0#8, 1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 8#8, 9#8, 10#8, 11#8, 12#8, 13#8, 14#8, 15#8,
  16#8, 17#8, 18#8, 19#8, 20#8, 21#8, 22#8, 23#8, 24#8, 25#8, 26#8, 27#8, 28#8, 29#8, 30#8, 31#8,
  32#8, 33#8, 34#8, 35#8, 36#8, 37#8, 38#8, 39#8, 40#8, 41#8, 42#8, 43#8, 44#8, 45#8, 46#8, 47#8,
  48#8, 49#8, 50#8, 51#8, 52#8, 53#8, 54#8, 55#8, 56#8, 57#8, 58#8, 59#8, 60#8, 61#8, 62#8, 63#8,
  64#8, 65#8, 66#8, 67#8, 68#8, 69#8, 70#8, 71#8, 72#8, 73#8, 74#8, 75#8, 76#8, 77#8, 78#8, 79#8,
  80#8, 81#8, 82#8, 83#8, 84#8, 85#8, 86#8, 87#8, 88#8, 89#8, 90#8, 91#8, 92#8, 93#8, 94#8, 95#8,
  96#8, 97#8, 98#8, 99#8, 100#8, 101#8, 102#8, 103#8, 104#8, 105#8, 106#8, 107#8, 108#8, 109#8,
  110#8, 111#8, 112#8, 113#8, 114#8, 115#8, 116#8, 117#8, 118#8, 119#8, 120#8, 121#8, 122#8, 123#8,
  124#8, 125#8, 126#8, 127#8, 128#8, 129#8, 130#8, 131#8, 132#8, 133#8, 134#8, 135#8, 136#8, 137#8,
  138#8, 139#8, 140#8, 141#8, 142#8, 143#8, 144#8, 145#8, 146#8, 147#8, 148#8, 149#8, 150#8, 151#8,
  152#8, 153#8, 154#8, 155#8, 156#8, 157#8, 158#8, 159#8, 160#8, 161#8, 162#8, 163#8, 164#8, 165#8,
  166#8, 167#8, 168#8, 169#8, 170#8, 171#8, 172#8, 173#8, 174#8, 175#8, 176#8, 177#8, 178#8, 179#8,
  180#8, 181#8, 182#8, 183#8, 184#8, 185#8, 186#8, 187#8, 188#8, 189#8, 190#8, 191#8, 192#8, 193#8,
  194#8, 195#8, 196#8, 197#8, 198#8, 199#8, 200#8, 201#8, 202#8, 203#8, 204#8, 205#8, 206#8, 207#8,
  208#8, 209#8, 210#8, 211#8, 212#8, 213#8, 214#8, 215#8, 216#8, 217#8, 218#8, 219#8, 220#8, 221#8,
  222#8, 223#8, 224#8, 225#8, 226#8, 227#8, 228#8, 229#8, 230#8, 231#8, 232#8, 233#8, 234#8, 235#8,
  236#8, 237#8, 238#8, 239#8, 240#8, 241#8, 242#8, 243#8, 244#8, 245#8, 246#8, 247#8, 248#8, 249#8,
  250#8, 251#8, 252#8, 253#8, 254#8, 255#8]

private def rva512Field : CIL.Extraction.FieldRef := {
  owner := .atom "T" "Tables" .classType
  name := name!"BroadcastLookupData"
  index := 0
  type := .primitive .byte }

private def rva512Descriptor : CIL.StaticDescriptor := {
  identity := 512
  field := rva512Field
  bytes := cascadeTable512
  initializer := none
  scalar := none
  alignment := 1
  opaqueValue := false }

@[cil_code] private def rva512SpanGetter : CIL.Method := {
  code := [.ldsflda rva512Field, .ldc_i4 512, .newobj readOnlyByteSpanCtor, .ret]
  locals := [], localKinds := [], returnsValue := true
  staticSites := [(0, rva512Descriptor)] }

private def getBroadcastLookupRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Tables" .classType
  name := name!"get_BroadcastLookup"
  hasThis := false
  genericArity := 0
  parameters := []
  returnType := readOnlyByteSpanType }

private def lookup512Contract (descriptors : List CIL.StaticDescriptor) :
    MethodContract Unit Reference where
  args _ := []
  results r := [.bufferSpan ⟨.address r, 512, 1, false⟩]
  pre _ m := m.WellFormed ∧ StaticWorldValid descriptors m
  footprint _ := []
  post _ _ after r :=
    SpanView.validate ⟨.address r, 512, 1, false⟩ after = .ok () ∧
    read after r 512 1 = .ok cascadeTable512 ∧
    StaticWorldValid descriptors after

/-- Walking a concrete 512-byte literal RVA lookup getter succeeds at default `maxRecDepth` and
    exposes user-accessible `staticRead` (at literal 512 against `cascadeTable512`),
    `staticSpanValid`, `staticBelow`, `staticWorld`, and `staticBinding`. -/
theorem rva512_getter_contract_default_maxRecDepth :
    (lookup512Contract [rva512Descriptor]).Holds [rva512SpanGetter] 0 := by
  intro _ memory ⟨formed, world⟩
  cil_contract_steps []
  exact ⟨Confined.of_memoryBelow staticBelow staticGrown, staticRef, rfl,
    staticSpanValid, staticRead, staticWorld⟩

#print axioms rva512_getter_contract_default_maxRecDepth

/-- Concrete 512-byte lookup table with a leading scalar `let` binding, verifying `proveListLength`
    keeps scalar `let`s intact while still proving the 512-byte literal length at default
    `maxRecDepth`. -/
private def cascadeTable512ScalarLet : List (BitVec 8) :=
  let zero : BitVec 8 := 0
  [ zero, 1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 8#8, 9#8, 10#8, 11#8, 12#8, 13#8, 14#8, 15#8,
    16#8, 17#8, 18#8, 19#8, 20#8, 21#8, 22#8, 23#8, 24#8, 25#8, 26#8, 27#8, 28#8, 29#8, 30#8, 31#8,
    32#8, 33#8, 34#8, 35#8, 36#8, 37#8, 38#8, 39#8, 40#8, 41#8, 42#8, 43#8, 44#8, 45#8, 46#8, 47#8,
    48#8, 49#8, 50#8, 51#8, 52#8, 53#8, 54#8, 55#8, 56#8, 57#8, 58#8, 59#8, 60#8, 61#8, 62#8, 63#8,
    64#8, 65#8, 66#8, 67#8, 68#8, 69#8, 70#8, 71#8, 72#8, 73#8, 74#8, 75#8, 76#8, 77#8, 78#8, 79#8,
    80#8, 81#8, 82#8, 83#8, 84#8, 85#8, 86#8, 87#8, 88#8, 89#8, 90#8, 91#8, 92#8, 93#8, 94#8, 95#8,
    96#8, 97#8, 98#8, 99#8, 100#8, 101#8, 102#8, 103#8, 104#8, 105#8, 106#8, 107#8, 108#8, 109#8,
    110#8, 111#8, 112#8, 113#8, 114#8, 115#8, 116#8, 117#8, 118#8, 119#8, 120#8, 121#8, 122#8,
    123#8, 124#8, 125#8, 126#8, 127#8, 128#8, 129#8, 130#8, 131#8, 132#8, 133#8, 134#8, 135#8,
    136#8, 137#8, 138#8, 139#8, 140#8, 141#8, 142#8, 143#8, 144#8, 145#8, 146#8, 147#8, 148#8,
    149#8, 150#8, 151#8, 152#8, 153#8, 154#8, 155#8, 156#8, 157#8, 158#8, 159#8, 160#8, 161#8,
    162#8, 163#8, 164#8, 165#8, 166#8, 167#8, 168#8, 169#8, 170#8, 171#8, 172#8, 173#8, 174#8,
    175#8, 176#8, 177#8, 178#8, 179#8, 180#8, 181#8, 182#8, 183#8, 184#8, 185#8, 186#8, 187#8,
    188#8, 189#8, 190#8, 191#8, 192#8, 193#8, 194#8, 195#8, 196#8, 197#8, 198#8, 199#8, 200#8,
    201#8, 202#8, 203#8, 204#8, 205#8, 206#8, 207#8, 208#8, 209#8, 210#8, 211#8, 212#8, 213#8,
    214#8, 215#8, 216#8, 217#8, 218#8, 219#8, 220#8, 221#8, 222#8, 223#8, 224#8, 225#8, 226#8,
    227#8, 228#8, 229#8, 230#8, 231#8, 232#8, 233#8, 234#8, 235#8, 236#8, 237#8, 238#8, 239#8,
    240#8, 241#8, 242#8, 243#8, 244#8, 245#8, 246#8, 247#8, 248#8, 249#8, 250#8, 251#8, 252#8,
    253#8, 254#8, 255#8,
    zero, 1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 8#8, 9#8, 10#8, 11#8, 12#8, 13#8, 14#8, 15#8,
    16#8, 17#8, 18#8, 19#8, 20#8, 21#8, 22#8, 23#8, 24#8, 25#8, 26#8, 27#8, 28#8, 29#8, 30#8, 31#8,
    32#8, 33#8, 34#8, 35#8, 36#8, 37#8, 38#8, 39#8, 40#8, 41#8, 42#8, 43#8, 44#8, 45#8, 46#8, 47#8,
    48#8, 49#8, 50#8, 51#8, 52#8, 53#8, 54#8, 55#8, 56#8, 57#8, 58#8, 59#8, 60#8, 61#8, 62#8, 63#8,
    64#8, 65#8, 66#8, 67#8, 68#8, 69#8, 70#8, 71#8, 72#8, 73#8, 74#8, 75#8, 76#8, 77#8, 78#8, 79#8,
    80#8, 81#8, 82#8, 83#8, 84#8, 85#8, 86#8, 87#8, 88#8, 89#8, 90#8, 91#8, 92#8, 93#8, 94#8, 95#8,
    96#8, 97#8, 98#8, 99#8, 100#8, 101#8, 102#8, 103#8, 104#8, 105#8, 106#8, 107#8, 108#8, 109#8,
    110#8, 111#8, 112#8, 113#8, 114#8, 115#8, 116#8, 117#8, 118#8, 119#8, 120#8, 121#8, 122#8,
    123#8, 124#8, 125#8, 126#8, 127#8, 128#8, 129#8, 130#8, 131#8, 132#8, 133#8, 134#8, 135#8,
    136#8, 137#8, 138#8, 139#8, 140#8, 141#8, 142#8, 143#8, 144#8, 145#8, 146#8, 147#8, 148#8,
    149#8, 150#8, 151#8, 152#8, 153#8, 154#8, 155#8, 156#8, 157#8, 158#8, 159#8, 160#8, 161#8,
    162#8, 163#8, 164#8, 165#8, 166#8, 167#8, 168#8, 169#8, 170#8, 171#8, 172#8, 173#8, 174#8,
    175#8, 176#8, 177#8, 178#8, 179#8, 180#8, 181#8, 182#8, 183#8, 184#8, 185#8, 186#8, 187#8,
    188#8, 189#8, 190#8, 191#8, 192#8, 193#8, 194#8, 195#8, 196#8, 197#8, 198#8, 199#8, 200#8,
    201#8, 202#8, 203#8, 204#8, 205#8, 206#8, 207#8, 208#8, 209#8, 210#8, 211#8, 212#8, 213#8,
    214#8, 215#8, 216#8, 217#8, 218#8, 219#8, 220#8, 221#8, 222#8, 223#8, 224#8, 225#8, 226#8,
    227#8, 228#8, 229#8, 230#8, 231#8, 232#8, 233#8, 234#8, 235#8, 236#8, 237#8, 238#8, 239#8,
    240#8, 241#8, 242#8, 243#8, 244#8, 245#8, 246#8, 247#8, 248#8, 249#8, 250#8, 251#8, 252#8,
    253#8, 254#8, 255#8]

private def rva512ScalarLetDescriptor : CIL.StaticDescriptor := {
  identity := 513
  field := rva512Field
  bytes := cascadeTable512ScalarLet
  initializer := none
  scalar := none
  alignment := 1
  opaqueValue := false }

@[cil_code] private def rva512ScalarLetSpanGetter : CIL.Method := {
  code := [.ldsflda rva512Field, .ldc_i4 512, .newobj readOnlyByteSpanCtor, .ret]
  locals := [], localKinds := [], returnsValue := true
  staticSites := [(0, rva512ScalarLetDescriptor)] }

private def lookup512ScalarLetContract (descriptors : List CIL.StaticDescriptor) :
    MethodContract Unit Reference where
  args _ := []
  results r := [.bufferSpan ⟨.address r, 512, 1, false⟩]
  pre _ m := m.WellFormed ∧ StaticWorldValid descriptors m
  footprint _ := []
  post _ _ after r :=
    SpanView.validate ⟨.address r, 512, 1, false⟩ after = .ok () ∧
    read after r 512 1 = .ok cascadeTable512ScalarLet ∧
    StaticWorldValid descriptors after

/-- A scalar `let` binding at the start of a 512-byte RVA table still exposes `staticRead` and
    `staticSpanValid` at literal byte count 512 under the default recursion limit. -/
theorem rva512_scalar_let_getter_contract_default_maxRecDepth :
    (lookup512ScalarLetContract [rva512ScalarLetDescriptor]).Holds
      [rva512ScalarLetSpanGetter] 0 := by
  intro _ memory ⟨formed, world⟩
  cil_contract_steps []
  exact ⟨Confined.of_memoryBelow staticBelow staticGrown, staticRef, rfl,
    staticSpanValid, staticRead, staticWorld⟩

#print axioms rva512_scalar_let_getter_contract_default_maxRecDepth

@[cil_code] private def finishAddLookupCaller : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [
    .call getBroadcastLookupRef {},
    .call byteGetRef {},
    .ldobj vector256UInt64,
    .stloc 0,
    .ldloc 0,
    .ret]
  locals := [.v256 0], localKinds := [.vector256], returnsValue := true
  links := [(0, .direct 1)] }

/-- Composing a 512-byte static getter's `Holds` directly inside a caller's snapshot walk
    continues through `MemoryMarshal.GetReference`, `ldobj Vector256`, `stloc`, `ldloc`, and
    `ret` in a single `cil_contract_steps (snapshots := ...)` call. -/
theorem rva512_getter_composes_through_getReference_and_ldobj
    (caller entered : Memory) (inRef h0 : Reference)
    (cond : CallingCond [rva512Descriptor] caller [wideView inRef] [])
    (checked : EntryChecked finishAddLookupCaller [.reference (.address inRef)]
      ⟨0, [.bytes .vector256 h0], [h0.allocation], 0, []⟩ caller entered
      [.vector256] [.bytes .vector256 h0])
    (hLookup : (lookup512Contract [rva512Descriptor]).Holds
      [finishAddLookupCaller, rva512SpanGetter] 1) :
    WP (Execution (fun fuel => run [finishAddLookupCaller, rva512SpanGetter] fuel 0 0
      [.reference (.address inRef)]
      ⟨0, [.bytes .vector256 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 =
        [.scalar (.v256 (BitVec.ofNat 256 (byteNumber (cascadeTable512.take 32))))]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hLookup]
  rfl

#print axioms rva512_getter_composes_through_getReference_and_ldobj

/-! ## Non-snapshot empty-footprint calls, `cil_contract_call`, diagnostics, post-entry `form`,
    and equality-post substitution before `ret` -/

private def pureAddOneRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Helpers" .classType
  name := name!"PureAddOne"
  hasThis := false
  genericArity := 0
  parameters := [.primitive .uint64]
  returnType := .primitive .uint64 }

private def pureAddOneContract : MethodContract CIL.W64 CIL.W64 where
  args x := [.scalar (.i64 x)]
  results r := [.scalar (.i64 r)]
  pre _ _ := True
  footprint _ := []
  post x _ _ r := r = x + 1

@[cil_code] private def subtractWithBorrowShape : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 2, .call pureAddOneRef {}, .pop, .ldarg 0, .ldfld Tests.WordFields.low,
    .ldarg 1, .ldind .i8, .add, .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(1, .direct 1)] }

/-- A non-snapshot walk without local homes crosses an empty-footprint helper call and continues
    stepping both `ValidCall` input loads and bare `read` facts without a resume line. -/
theorem non_snapshot_empty_footprint_call_continues_stepping
    (memory : Memory) (inRef carryRef : Reference) (word carry : CIL.W64)
    (valid : ValidCall memory [pairView inRef] [])
    (carryRead : read memory carryRef 8 1 = .ok (numberBytes carry.toNat 8))
    (hPure : pureAddOneContract.Holds [subtractWithBorrowShape, stubCallee] 1) :
    WP (Execution (fun fuel => run [subtractWithBorrowShape, stubCallee] fuel 0 0
      [.reference (.address inRef), .reference (.address carryRef), .scalar (.i64 word)]
      ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 ((pairView inRef).word memory 0 + carry))]) := by
  cil_contract_steps [hPure, carryRead]
  rfl

#print axioms non_snapshot_empty_footprint_call_continues_stepping

/-- An unrelated `LocalSnapshots` hypothesis in scope does not disable non-snapshot empty-footprint
    fact transport during an ordinary `cil_contract_steps` walk. -/
theorem non_snapshot_empty_footprint_call_ignores_unrelated_snapshot
    (memory otherMem : Memory) (inRef carryRef : Reference) (word carry : CIL.W64)
    (valid : ValidCall memory [pairView inRef] [])
    (carryRead : read memory carryRef 8 1 = .ok (numberBytes carry.toNat 8))
    (_irrelevant : LocalSnapshots otherMem [] (fun _ => none))
    (hPure : pureAddOneContract.Holds [subtractWithBorrowShape, stubCallee] 1) :
    WP (Execution (fun fuel => run [subtractWithBorrowShape, stubCallee] fuel 0 0
      [.reference (.address inRef), .reference (.address carryRef), .scalar (.i64 word)]
      ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 ((pairView inRef).word memory 0 + carry))]) := by
  cil_contract_steps [hPure, carryRead]
  rfl

#print axioms non_snapshot_empty_footprint_call_ignores_unrelated_snapshot

private def simpleRefCallRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Helpers" .classType
  name := name!"InspectRef"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64)]
  returnType := .primitive .uint64 }

private def simpleRefContract : MethodContract Reference CIL.W64 where
  args r := [.reference (.address r)]
  results out := [.scalar (.i64 out)]
  pre _ _ := True
  footprint _ := []
  post _ _ _ out := out = 9#64

@[cil_code] private def callSimpleRefMethod : CIL.Method := {
  code := [.ldarg 0, .call simpleRefCallRef {}, .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(1, .direct 1)] }

/-- `deriveFormFromContext` transports a local home's `form` across an intervening `write` so a
    subsequent call receiving that home's address composes automatically. -/
theorem home_form_transported_across_write_for_call
    (caller entered afterWrite : Memory) (h0 otherRef : Reference) (otherBytes : List (BitVec 8))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (written : write entered otherRef otherBytes 1 = .ok afterWrite)
    (hCallee : simpleRefContract.Holds [callSimpleRefMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [callSimpleRefMethod, stubCallee] fuel 0 0
      [.reference (.address h0)] ⟨0, [.bytes .word64 h0], [], 0, []⟩ [] afterWrite))
      (fun result => result.2 = [.scalar (.i64 9#64)]) := by
  cil_contract_steps [hCallee]
  obtain rfl := call.post
  rfl

#print axioms home_form_transported_across_write_for_call

/-- `cil_contract_call` derives `Memory.WellFormed` for the active memory even when an unrelated
    earlier `Memory.WellFormed` hypothesis is already in scope. -/
theorem cil_contract_call_ignores_unrelated_wellFormed
    (otherMemory caller current : Memory) (h0 : Reference)
    (_otherFormed : otherMemory.WellFormed)
    (frame : LoopFrame [] caller current [.word64] [.bytes .word64 h0] (fun _ => none))
    (hCallee : simpleRefContract.Holds [callSimpleRefMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [callSimpleRefMethod, stubCallee] fuel 0 1
      [.reference (.address h0)] ⟨0, [.bytes .word64 h0], [], 0, []⟩
      [.reference (.address h0)] current))
      (fun result => result.2 = [.scalar (.i64 9#64)]) := by
  cil_contract_call hCallee h0 []
  · trivial
  · intro _ _ call
    cil_contract_steps []
    obtain rfl := call.post
    rfl

#print axioms cil_contract_call_ignores_unrelated_wellFormed

/-- When stopped at a call whose stack reference lacks a `form` proof, both `cil_contract_steps
    ... with ...` and `cil_contract_steps (snapshots := ...)` report the missing `form` fact, and
    `cil_contract_call` names the missing `WellFormed` and `form` facts rather than raw `simp`
    failure. -/
theorem missing_form_and_wellFormed_diagnostics (memory : Memory) (unknownRef : Reference)
    (hCallee : simpleRefContract.Holds [callSimpleRefMethod, stubCallee] 1) : True := by
  let _ := memory; let _ := unknownRef; let _ := hCallee
  run_tac do
    let lctx ← Lean.MonadLCtx.getLCtx
    let memT ← Lean.Elab.Term.exprToSyntax (lctx.findFromUserName? `memory |>.get!).toExpr
    let refT ← Lean.Elab.Term.exprToSyntax (lctx.findFromUserName? `unknownRef |>.get!).toExpr
    let goalType ← Lean.Elab.Term.elabTerm
      (← `(WP (Execution (fun fuel => run [callSimpleRefMethod, stubCallee] fuel 0 1
        [.reference (.address $refT)] ⟨0, [], [], 0, []⟩
        [.reference (.address $refT)] $memT)) (fun _ => True)))
      (some (Lean.mkSort .zero))
    let checkErr (tac : Lean.TSyntax `tactic) (expected : String) :
        Lean.Elab.Tactic.TacticM Unit := do
      let mvar ← Lean.Meta.mkFreshExprMVar goalType
      let saved ← Lean.saveState
      let mut msg := ""
      try
        discard <| Lean.Elab.Tactic.run mvar.mvarId! (Lean.Elab.Tactic.evalTactic tac)
        throwError "Expected tactic to fail"
      catch e =>
        msg ← e.toMessageData.toString
      saved.restore
      unless (msg.splitOn expected).length > 1 do
        throwError "Expected diagnostic containing `{expected}`, got: {msg}"
    checkErr (← `(tactic| cil_contract_call hCallee $refT [])) "WellFormed"
    checkErr (← `(tactic| cil_contract_call hCallee $refT [])) "missing `form"
    checkErr (← `(tactic| cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hCallee]))
      "missing `form"
    checkErr (← `(tactic| cil_contract_steps [hCallee])) "missing `form"
  trivial

#print axioms missing_form_and_wellFormed_diagnostics

@[cil_code] private def allocateThenReadInput : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .ldfld Tests.WordFields.low, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

/-- Entering an allocating frame directly from `invoke` in snapshot mode derives post-entry
    `ValidCall` formation and read facts immediately at pc 0 without manual setup. -/
theorem snapshot_invoke_allocating_frame_derives_post_entry_form
    (caller : Memory) (inRef : Reference)
    (valid : ValidCall caller [pairView inRef] []) :
    WP (Execution (fun fuel => invoke [allocateThenReadInput] fuel 0
      [.reference (.address inRef)] caller))
      (fun result => result.2 = [.scalar (.i64 ((pairView inRef).word caller 0))]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  rfl

#print axioms snapshot_invoke_allocating_frame_derives_post_entry_form

@[cil_code] private def enterThenStoreInputWord : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .ldfld Tests.WordFields.low, .stloc 0, .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

/-- A direct `enterFrame` setup equation provides post-entry `ValidCall` formation and read facts
    to snapshot stepping even when a weaker `MemoryBelow 0 caller entered` hypothesis is in
    scope. -/
theorem direct_enterFrame_provides_post_entry_form_and_read
    (caller entered : Memory) (inRef h0 : Reference)
    (valid : ValidCall caller [pairView inRef] [])
    (_weak : MemoryBelow 0 caller entered)
    (setup : enterFrame enterThenStoreInputWord [.reference (.address inRef)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (formed : entered.WellFormed) :
    WP (Execution (fun fuel => run [enterThenStoreInputWord] fuel 0 0
      [.reference (.address inRef)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i64 ((pairView inRef).word caller 0))]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  rfl

#print axioms direct_enterFrame_provides_post_entry_form_and_read

private def listResultRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Helpers" .classType
  name := name!"ReturnListValue"
  hasThis := false
  genericArity := 0
  parameters := [.primitive .uint64]
  returnType := .primitive .uint64 }

/-- Contract returning an abstract `List Value` whose postcondition is a conjunction containing
    `out = [.scalar (.i64 (x + 2))]`. -/
private def listResultContract : MethodContract CIL.W64 (List Value) where
  args x := [.scalar (.i64 x)]
  results out := out
  pre _ _ := True
  footprint _ := []
  post x _ _ out := True ∧ out = [.scalar (.i64 (x + 2))]

/-- Contract placing the output equality in the seventh right-associated conjunct. -/
private def deepListResultContract : MethodContract CIL.W64 (List Value) where
  args x := [.scalar (.i64 x)]
  results out := out
  pre _ _ := True
  footprint _ := []
  post x _ _ out := True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ out = [.scalar (.i64 (x + 2))]

@[cil_code] private def forwardListResultMethod : CIL.Method := {
  code := [.ldarg 0, .call listResultRef {}, .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(1, .direct 1)] }

/-- When a callee returns an abstract `List Value` constrained by a conjunction `call.post`,
    `cil_contract_steps` substitutes the equality conjunct automatically before `ret`. -/
theorem conjunction_equality_post_substituted_before_ret (memory : Memory) (x : CIL.W64)
    (hCallee : listResultContract.Holds [forwardListResultMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [forwardListResultMethod, stubCallee] fuel 0 0
      [.scalar (.i64 x)] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 (x + 2))]) := by
  cil_contract_steps [hCallee]
  rfl

#print axioms conjunction_equality_post_substituted_before_ret

/-- Output equality substitution traverses arbitrarily deep right-associated `And` chains in
    `call.post` (here in the seventh conjunct) before `ret`. -/
theorem deep_conjunction_equality_post_substituted_before_ret (memory : Memory) (x : CIL.W64)
    (hCallee : deepListResultContract.Holds [forwardListResultMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [forwardListResultMethod, stubCallee] fuel 0 0
      [.scalar (.i64 x)] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 (x + 2))]) := by
  cil_contract_steps [hCallee]
  rfl

#print axioms deep_conjunction_equality_post_substituted_before_ret

end Tests.ContractDischarge
