import Tests.WordFields
import CIL.Safety.CallingFields
import CIL.Safety.IntrinsicExecution
import CIL.Safety.LocalSnapshotSteps
import CIL.Safety.EntryBinding
import CIL.Safety.ConstructContract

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
    `numberBytes_bitvec_append`, requiring only `m2.WellFormed` (no full-width `access` witness). -/
theorem two_vector128_half_stores_compose (m0 m1 m2 : Memory) (out : Reference)
    (vLow vHigh : CIL.Vector.V128)
    (formed : m0.WellFormed)
    (wLow : write m0 out (numberBytes vLow.toNat 16) 1 = .ok m1)
    (wHigh : write m1 { out with offset := out.offset + 16 }
      (numberBytes vHigh.toNat 16) 1 = .ok m2) :
    Confined [(out, 32)] m0 m2 ∧
    read m2 out 32 1 = .ok (numberBytes (vHigh ++ vLow).toNat 32) := by
  have formed1 := write_preserves_wellFormed _ _ _ _ _ formed wLow
  have formed2 := write_preserves_wellFormed _ _ _ _ _ formed1 wHigh
  have ⟨confined, _, readback⟩ := Confined.two_half_writes formed2
    wLow (numberBytes_length _ _) wHigh (numberBytes_length _ _)
  rw [numberBytes_bitvec_append (left := 16) (right := 16) vLow vHigh] at readback
  exact ⟨confined, readback⟩

#print axioms two_vector128_half_stores_compose

/-- After two 16-byte stores and an intervening private-home step preserving memory below
    `watermark`, a second high-half repair write preserves the low 16 bytes and yields the
    repaired 32-byte readback and confinement via `Confined.repair_upper_write`, requiring only
    `m4.WellFormed`. -/
theorem repair_upper_half_store_after_private_writes (m0 m1 m2 m3 m4 : Memory)
    (out : Reference) (watermark : Nat) (vLow vHigh1 vHigh2 : CIL.Vector.V128)
    (formed0 : m0.WellFormed) (formed3 : m3.WellFormed)
    (wLow : write m0 out (numberBytes vLow.toNat 16) 1 = .ok m1)
    (wHigh1 : write m1 { out with offset := out.offset + 16 }
      (numberBytes vHigh1.toNat 16) 1 = .ok m2)
    (below : MemoryBelow watermark m2 m3) (grown : m2.nextIdentity ≤ m3.nextIdentity)
    (old : out.allocation < watermark) (within : m0.nextIdentity ≤ watermark)
    (wHigh2 : write m3 { out with offset := out.offset + 16 }
      (numberBytes vHigh2.toNat 16) 1 = .ok m4) :
    Confined [(out, 32)] m0 m4 ∧
    read m4 out 32 1 = .ok (numberBytes (vHigh2 ++ vLow).toNat 32) := by
  have formed1 := write_preserves_wellFormed _ _ _ _ _ formed0 wLow
  have formed2 := write_preserves_wellFormed _ _ _ _ _ formed1 wHigh1
  have ⟨initial, lowRead, _⟩ := Confined.two_half_writes formed2
    wLow (numberBytes_length _ _) wHigh1 (numberBytes_length _ _)
  have formed4 := write_preserves_wellFormed _ _ _ _ _ formed3 wHigh2
  have ⟨confined, _, readback⟩ := Confined.repair_upper_write initial lowRead below grown
    old within wHigh2 (numberBytes_length _ _) formed4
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
  exact ⟨(Confined.enterActivation _ memory).trans
    (Confined.of_memoryBelow staticBelow staticGrown),
    staticRef, rfl,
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
  exact ⟨(Confined.enterActivation _ memory).trans
    (Confined.of_memoryBelow staticBelow staticGrown),
    staticRef, rfl,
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
  intro _ _ call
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

/-! ## Long pure call chains (#723) -/

private def purePairAddRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Helpers" .classType
  name := name!"PurePairAdd"
  hasThis := false
  genericArity := 0
  parameters := [.primitive .uint64, .primitive .uint64]
  returnType := .primitive .uint64 }

private def purePairAddContract : MethodContract (CIL.W64 × CIL.W64) CIL.W64 where
  args input := [.scalar (.i64 input.1), .scalar (.i64 input.2)]
  results out := [.scalar (.i64 out)]
  pre _ _ := True
  footprint _ := []
  post input _ _ out := out = input.1 + input.2

private def storeWideWordRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Helpers" .classType
  name := name!"StoreWideWord"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64), .primitive .uint64]
  returnType := .void }

private def storeWideWordContract : MethodContract (Reference × CIL.W64) Unit where
  args input := [.reference (.address input.1), .scalar (.i64 input.2)]
  results _ := []
  pre input m := m.WellFormed ∧ access m input.1 8 1 true = .ok ()
  footprint input := [(input.1, 8)]
  post input _ after _ := read after input.1 8 1 = .ok (numberBytes input.2.toNat 8)

private def repeatPureCallsNonSnapshot (count : Nat) : List CIL.Instruction :=
  (List.replicate count [.ldarg 1, .call purePairAddRef {}]).flatten

@[cil_code] private def longPureChainNonSnapshotMethod : CIL.Method := {
  code := [.ldarg 0, .ldarg 1] ++ repeatPureCallsNonSnapshot 35 ++
    [.call storeWideWordRef {}, .ret]
  locals := [], localKinds := [], returnsValue := false
  links := ((List.range 35).map fun i => (3 + 2 * i, .direct 1)) ++ [(2 + 2 * 35, .direct 2)] }

/-- A 35-call chain of empty-footprint pure helpers followed by a write-access callee steps in
    non-snapshot mode well within the default heartbeat budget. -/
theorem long_pure_call_chain_non_snapshot
    (memory : Memory) (outRef : Reference) (x : CIL.W64)
    (valid : ValidCall memory [] [wideView outRef])
    (world : StaticWorldValid [] memory)
    (hPure : purePairAddContract.Holds
      [longPureChainNonSnapshotMethod, stubCallee, stubCallee] 1)
    (hStore : storeWideWordContract.Holds
      [longPureChainNonSnapshotMethod, stubCallee, stubCallee] 2) :
    WP (Execution (fun fuel =>
      run [longPureChainNonSnapshotMethod, stubCallee, stubCallee] fuel 0 0
        [.reference (.address outRef), .scalar (.i64 x)] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = []) := by
  have _ : StaticWorldValid [] memory := world
  cil_contract_steps [hPure, hStore]
  rfl

#print axioms long_pure_call_chain_non_snapshot

private def repeatPureCallsSnapshot (count : Nat) : List CIL.Instruction :=
  (List.replicate count [.ldloc 0, .ldarg 1, .call purePairAddRef {}, .stloc 0]).flatten

@[cil_code] private def longPureChainSnapshotMethod : CIL.Method := {
  code := [.ldarg 1, .stloc 0] ++ repeatPureCallsSnapshot 35 ++
    [.ldarg 0, .ldloc 0, .call storeWideWordRef {}, .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := ((List.range 35).map fun i => (4 + 4 * i, .direct 1)) ++ [(4 + 4 * 35, .direct 2)] }

/-- A 35-call chain of empty-footprint pure helpers interleaved with `stloc` updates followed by
    an output-writing callee steps in snapshot mode well within the default heartbeat budget. -/
theorem long_pure_call_chain_snapshot
    (caller entered : Memory) (outRef h0 : Reference) (x : CIL.W64)
    (cond : CallingCond [] caller [] [wideView outRef])
    (checked : EntryChecked longPureChainSnapshotMethod
      [.reference (.address outRef), .scalar (.i64 x)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ caller entered
      [.word64] [.bytes .word64 h0])
    (hPure : purePairAddContract.Holds
      [longPureChainSnapshotMethod, stubCallee, stubCallee] 1)
    (hStore : storeWideWordContract.Holds
      [longPureChainSnapshotMethod, stubCallee, stubCallee] 2) :
    WP (Execution (fun fuel =>
      run [longPureChainSnapshotMethod, stubCallee, stubCallee] fuel 0 0
        [.reference (.address outRef), .scalar (.i64 x)]
        ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => ∃ w, result.2 = [.scalar (.i64 w)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hPure, hStore]
  exact ⟨_, rfl⟩

#print axioms long_pure_call_chain_snapshot

/-! ## Remaining precondition discharge patterns (#724) -/

private def callerBundleContract (descriptors : List CIL.StaticDescriptor)
    (tailViews : List ArgumentView) : MethodContract Reference Unit where
  args r := [.reference (.address r)]
  results _ := []
  pre _ m := CallingCond descriptors m tailViews [] ∧ m.WellFormed
  footprint _ := []
  post _ _ _ _ := True

private def tailExtraInputContract (descriptors : List CIL.StaticDescriptor)
    (tailViews : List ArgumentView) : MethodContract (Reference × Reference) CIL.W32 where
  args input := [.reference (.address input.1), .reference (.address input.2)]
  results out := [.scalar (.i32 out)]
  pre input m := CallingCond descriptors m (wideView input.2 :: tailViews) []
  footprint _ := []
  post _ _ _ out := out = 1#32

@[cil_code] private def copyThenCallTailMethod : CIL.Method := {
  code := [.ldarg 1, .stloc 0, .ldarg 0, .ldloca 0, .call extraInputCalleeRef {}, .ret]
  locals := [.v256 0], localKinds := [.vector256], returnsValue := true
  links := [(4, .direct 1)] }

/-- Precondition discharge unpacks `CallingCond` directly from an un-destructured
    `callerContract.pre`, takes a by-value copy home's readback from `stloc` (`write_readback`),
    and proves `ValidCall` over a non-literal `extra :: tailViews` input list. -/
theorem caller_pre_and_stobj_copy_home_discharge_validCall_with_tail
    (descriptors : List CIL.StaticDescriptor) (tailViews : List ArgumentView)
    (caller entered : Memory) (inRef h0 : Reference) (copyVec : BitVec 256)
    (permitted : (callerBundleContract descriptors tailViews).pre inRef caller)
    (checked : EntryChecked copyThenCallTailMethod
      [.reference (.address inRef), .scalar (.v256 copyVec)]
      ⟨0, [.bytes .vector256 h0], [h0.allocation], 0, []⟩ caller entered
      [.vector256] [.bytes .vector256 h0])
    (inForm : form entered inRef = .ok inRef)
    (hCallee : (tailExtraInputContract descriptors tailViews).Holds
      [copyThenCallTailMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [copyThenCallTailMethod, stubCallee] fuel 0 0
      [.reference (.address inRef), .scalar (.v256 copyVec)]
      ⟨0, [.bytes .vector256 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i32 1#32)]) := by
  have _ := permitted
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hCallee, inForm]
  obtain rfl := call.post
  rfl

#print axioms caller_pre_and_stobj_copy_home_discharge_validCall_with_tail

private def opInputViews (r : Reference) : List ArgumentView := [pairView r]

private def opTemplateContract (descriptors : List CIL.StaticDescriptor) :
    MethodContract (Reference × Reference) CIL.W32 where
  args input := [.reference (.address input.1), .reference (.address input.2)]
  results out := [.scalar (.i32 out)]
  pre input m :=
    CallingCond descriptors m (opInputViews input.1) [] ∧
    access m input.2 16 1 true = .ok ()
  footprint _ := []
  post _ _ _ out := out = 7#32

@[cil_code] private def storeThenCallOpTemplate : CIL.Method := {
  code := [.ldarg 2, .stloc 1, .ldarg 0, .ldloca 0, .call extraInputCalleeRef {}, .ret]
  locals := [.aggregate (List.replicate 16 0), .i64 0]
  localKinds := [.aggregate 16, .word64], returnsValue := true
  links := [(4, .direct 1)] }

/-- Operator pre-states with `EntryHome` and a non-literal `def` view list (`opInputViews`)
    discharge automatically after a private local store. -/
theorem operator_entryHome_and_def_view_list_discharged
    (descriptors : List CIL.StaticDescriptor) (caller entered : Memory)
    (inRef h0 h1 : Reference) (w : CIL.W64)
    (cond : CallingCond descriptors caller [pairView inRef] [])
    (entryHome : EntryHome caller entered (.aggregate 16) h0)
    (checked : EntryChecked storeThenCallOpTemplate
      [.reference (.address inRef), .reference (.address inRef), .scalar (.i64 w)]
      ⟨0, [.bytes (.aggregate 16) h0, .bytes .word64 h1], [h0.allocation, h1.allocation], 0, []⟩
      caller entered [.aggregate 16, .word64] [.bytes (.aggregate 16) h0, .bytes .word64 h1])
    (hCallee : (opTemplateContract descriptors).Holds
      [storeThenCallOpTemplate, stubCallee] 1) :
    WP (Execution (fun fuel => run [storeThenCallOpTemplate, stubCallee] fuel 0 0
      [.reference (.address inRef), .reference (.address inRef), .scalar (.i64 w)]
      ⟨0, [.bytes (.aggregate 16) h0, .bytes .word64 h1], [h0.allocation, h1.allocation], 0, []⟩
      [] entered))
      (fun result => result.2 = [.scalar (.i32 7#32)]) := by
  have _ := entryHome
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hCallee]
  obtain rfl := call.post
  rfl

#print axioms operator_entryHome_and_def_view_list_discharged

private def threeHomeRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Ops" .classType
  name := name!"ThreeHomeApart"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64), .byref (.primitive .uint64),
    .byref (.primitive .uint64)]
  returnType := .primitive .int32 }

private def pairwiseApartContract : MethodContract (Reference × Reference × Reference) CIL.W32 where
  args input := [.reference (.address input.1), .reference (.address input.2.1),
    .reference (.address input.2.2)]
  results out := [.scalar (.i32 out)]
  pre input m :=
    m.WellFormed ∧
    List.Pairwise (fun a b => Apart a.1 a.2 b)
      [(input.1, 8), (input.2.1, 8), (input.2.2, 8)] ∧
    (∀ a ∈ [(input.1, 8), (input.2.1, 8)], ∀ b ∈ [(input.2.2, 8)], Apart a.1 a.2 b) ∧
    Apart input.2.2 8 (input.1, 8)
  footprint _ := []
  post _ _ _ out := out = 3#32

@[cil_code] private def callThreeHomesMethod : CIL.Method := {
  code := [.ldarg 0, .ldarg 1, .ldarg 2, .call threeHomeRef {}, .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(3, .direct 1)] }

/-- `List.Pairwise` apartness, nested quantified apartness, and reversed `Apart` discharge
    automatically from an opaque `slots` list witnessed by `slots[i]? = some (.bytes k h)`. -/
theorem pairwise_and_quantified_apartness_from_opaque_slots
    (caller entered : Memory) (h0 h1 h2 : Reference) (slots : List LocalSlot)
    (formed : entered.WellFormed)
    (homes : WritableHomes entered caller.nextIdentity [.word64, .word64, .word64] slots)
    (s0 : slots[0]? = some (.bytes .word64 h0))
    (s1 : slots[1]? = some (.bytes .word64 h1))
    (s2 : slots[2]? = some (.bytes .word64 h2))
    (hCallee : pairwiseApartContract.Holds [callThreeHomesMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [callThreeHomesMethod, stubCallee] fuel 0 0
      [.reference (.address h0), .reference (.address h1), .reference (.address h2)]
      ⟨0, [], [], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i32 3#32)]) := by
  have f0 := access_reference_valid _ _ _ _ _ (homes.writable_at s0)
  have f1 := access_reference_valid _ _ _ _ _ (homes.writable_at s1)
  have f2 := access_reference_valid _ _ _ _ _ (homes.writable_at s2)
  cil_contract_steps [hCallee, f0, f1, f2]
  obtain rfl := call.post
  rfl

#print axioms pairwise_and_quantified_apartness_from_opaque_slots

private def wordReadFixedRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Ops" .classType
  name := name!"ReadWordFixed"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64), .primitive .uint64]
  returnType := .primitive .uint64 }

private def wordReadOnlyContract : MethodContract (Reference × CIL.W64) CIL.W64 where
  args input := [.reference (.address input.1), .scalar (.i64 input.2)]
  results out := [.scalar (.i64 out)]
  pre input m := read m input.1 8 1 = .ok (numberBytes input.2.toNat 8)
  footprint _ := []
  post input _ _ out := out = input.2

@[cil_code] private def callWordReadFixedMethod : CIL.Method := {
  code := [.ldarg 0, .ldarg 1, .call wordReadFixedRef {}, .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(2, .direct 1)] }

/-- Operand-word reads under a `split` equality `(pairView inRef).word caller 0 = x0` discharge
    across a multi-hop `MemoryBelow` chain where a later hop has a higher watermark. -/
theorem split_word_equality_read_discharged_across_weaker_watermark
    (caller mid after : Memory) (inRef : Reference) (x0 : CIL.W64)
    (valid : ValidCall caller [pairView inRef] [])
    (split0 : (pairView inRef).word caller 0 = x0)
    (below1 : MemoryBelow caller.nextIdentity caller mid)
    (grown : caller.nextIdentity ≤ mid.nextIdentity)
    (below2 : MemoryBelow mid.nextIdentity mid after)
    (formedAfter : after.WellFormed)
    (hCallee : wordReadOnlyContract.Holds [callWordReadFixedMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [callWordReadFixedMethod, stubCallee] fuel 0 0
      [.reference (.address inRef), .scalar (.i64 x0)] ⟨0, [], [], 0, []⟩ [] after))
      (fun result => result.2 = [.scalar (.i64 x0)]) := by
  have _ : caller.nextIdentity ≤ mid.nextIdentity := grown
  have _ : (pairView inRef).word caller 0 = x0 := split0
  have fIn : form after inRef = .ok inRef :=
    valid.input_formed_after_below (below1.trans (below2.weaken grown)) (pairView inRef) (by simp)
  cil_contract_steps [hCallee, fIn]
  obtain rfl := call.post
  rfl

#print axioms split_word_equality_read_discharged_across_weaker_watermark

@[cil_code] private def callLookupSpanOnly : CIL.Method := {
  code := [.call getBroadcastLookupRef {}, .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(0, .direct 1)] }

/-- `cil_contract_call` automatically discharges `WellFormed ∧ StaticWorldValid` transported
    across an intervening write, leaving only the continuation goal. -/
theorem cil_contract_call_auto_discharges_transported_static_world
    (before after : Memory) (outRef : Reference) (w : CIL.W64)
    (formed : before.WellFormed)
    (world : StaticWorldValid [rva512Descriptor] before)
    (wrote : write before outRef (numberBytes w.toNat 8) 1 = .ok after)
    (hLookup : (lookup512Contract [rva512Descriptor]).Holds
      [callLookupSpanOnly, rva512SpanGetter] 1) :
    WP (Execution (fun fuel => run [callLookupSpanOnly, rva512SpanGetter] fuel 0 0
      [] ⟨0, [], [], 0, []⟩ [] after))
      (fun result => ∃ r, result.2 = [.bufferSpan ⟨.address r, 512, 1, false⟩]) := by
  have _ := wrote
  cil_contract_call hLookup () []
  intro called output call
  cil_contract_steps [call.post.1]
  exact ⟨output, rfl⟩

#print axioms cil_contract_call_auto_discharges_transported_static_world

/-! ## Scalar `ldind` and `ldfld` reread transport across apart writes and pure calls (#725) -/

@[cil_code] private def ldindAcrossApartWriteAndPureCall : CIL.Method := {
  code := [
    .ldarg 0, .ldarg 2, .stind .i8,
    .ldarg 2, .call pureAddOneRef {}, .pop,
    .ldarg 1, .ldind .i8, .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(4, .direct 1)] }

/-- A scalar `ldind` reread survives both an apart `stind` write and an intervening empty-footprint
    pure helper call without manually restating `Confined.read_apart`. -/
theorem scalar_ldind_reread_across_apart_write_and_pure_call
    (memory : Memory) (outRef carryRef : Reference) (w carry : CIL.W64)
    (valid : ValidCall memory [] [pairView outRef])
    (apart : Apart carryRef 8 (outRef, 8))
    (carryRead : read memory carryRef 8 1 = .ok (numberBytes carry.toNat 8))
    (hPure : pureAddOneContract.Holds [ldindAcrossApartWriteAndPureCall, stubCallee] 1) :
    WP (Execution (fun fuel => run [ldindAcrossApartWriteAndPureCall, stubCallee] fuel 0 0
      [.reference (.address outRef), .reference (.address carryRef), .scalar (.i64 w)]
      ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 carry)]) := by
  have _ := valid
  have _ := apart
  have fCarry := read_reference_valid _ _ _ _ _ carryRead
  cil_contract_steps [hPure, fCarry, carryRead]
  rfl

#print axioms scalar_ldind_reread_across_apart_write_and_pure_call

@[cil_code] private def ldfldAcrossApartWrite : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .ldarg 2, .stind .i8, .ldarg 1, .ldfld Tests.WordFields.low, .ret]
  locals := [], localKinds := [], returnsValue := true }

/-- A scalar `ldfld` reread from a readable reference survives an apart `stind` write without
    manually restating `write_read_apart`. -/
theorem scalar_ldfld_reread_across_apart_write
    (memory : Memory) (outRef inRef : Reference) (w lowWord : CIL.W64)
    (valid : ValidCall memory [] [pairView outRef])
    (apart : Apart inRef 8 (outRef, 8))
    (inRead : read memory inRef 8 1 = .ok (numberBytes lowWord.toNat 8)) :
    WP (Execution (fun fuel => run [ldfldAcrossApartWrite] fuel 0 0
      [.reference (.address outRef), .reference (.address inRef), .scalar (.i64 w)]
      ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 lowWord)]) := by
  have _ := valid
  have _ := apart
  have fIn := read_reference_valid _ _ _ _ _ inRead
  cil_contract_steps [fIn, inRead]
  rfl

#print axioms scalar_ldfld_reread_across_apart_write

/-! ## Non-final snapshot branch lookup getter (#726) and non-shadowing `valid` (#727) -/

@[cil_code] private def subtractImplBranchCaller : CIL.Method := {
  code := [
    .ldarg 2, .stloc 0, .ldarg 2, .stloc 1, .ldarg 2, .stloc 2, .ldarg 2, .stloc 3,
    .ldarg 2, .stloc 4, .ldarg 2, .stloc 5, .ldarg 2, .stloc 6, .ldarg 2, .stloc 7,
    .ldarg 3, .stloc 8, .ldarg 3, .stloc 9,
    .ldarg 1, .ldloc 8, .stobj vector256UInt64,
    .call getBroadcastLookupRef {}, .call byteGetRef {},
    .ldobj vector256UInt64, .stloc 9, .ldloc 9, .ret]
  locals := [.i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0,
    .v256 0, .v256 0]
  localKinds := [.word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64,
    .vector256, .vector256]
  returnsValue := true
  links := [(23, .direct 1)] }

/-- A non-final snapshot branch with ten local homes, an output `stobj`, and a static lookup
    getter call steps past the getter, `MemoryMarshal.GetReference`, and `ldobj` in one walk,
    while keeping the caller's original `valid` hypothesis unshadowed. -/
theorem subtractImpl_non_final_branch_lookup_getter_in_snapshot_mode
    (caller entered : Memory) (inRef outRef : Reference)
    (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 : Reference) (w : CIL.W64) (v : BitVec 256)
    (valid : ValidCall caller [wideView inRef] [wideView outRef])
    (world : StaticWorldValid [rva512Descriptor] caller)
    (setup : enterFrame subtractImplBranchCaller
      [.reference (.address inRef), .reference (.address outRef),
       .scalar (.i64 w), .scalar (.v256 v)] caller =
      .ok (⟨0, [.bytes .word64 h0, .bytes .word64 h1, .bytes .word64 h2, .bytes .word64 h3,
        .bytes .word64 h4, .bytes .word64 h5, .bytes .word64 h6, .bytes .word64 h7,
        .bytes .vector256 h8, .bytes .vector256 h9],
        [h0.allocation, h1.allocation, h2.allocation, h3.allocation, h4.allocation,
         h5.allocation, h6.allocation, h7.allocation, h8.allocation, h9.allocation], 0, []⟩,
        entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity
      [.word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64,
       .vector256, .vector256]
      [.bytes .word64 h0, .bytes .word64 h1, .bytes .word64 h2, .bytes .word64 h3,
       .bytes .word64 h4, .bytes .word64 h5, .bytes .word64 h6, .bytes .word64 h7,
       .bytes .vector256 h8, .bytes .vector256 h9])
    (formed : entered.WellFormed)
    (hLookup : (lookup512Contract [rva512Descriptor]).Holds
      [subtractImplBranchCaller, rva512SpanGetter] 1) :
    WP (Execution (fun fuel => run [subtractImplBranchCaller, rva512SpanGetter] fuel 0 0
      [.reference (.address inRef), .reference (.address outRef),
       .scalar (.i64 w), .scalar (.v256 v)]
      ⟨0, [.bytes .word64 h0, .bytes .word64 h1, .bytes .word64 h2, .bytes .word64 h3,
        .bytes .word64 h4, .bytes .word64 h5, .bytes .word64 h6, .bytes .word64 h7,
        .bytes .vector256 h8, .bytes .vector256 h9],
        [h0.allocation, h1.allocation, h2.allocation, h3.allocation, h4.allocation,
         h5.allocation, h6.allocation, h7.allocation, h8.allocation, h9.allocation], 0, []⟩
      [] entered))
      (fun result => result.2 =
        [.scalar (.v256 (BitVec.ofNat 256 (byteNumber (cascadeTable512.take 32))))]) := by
  have _ := world
  have _ := setup
  have _ := homes
  have _ := formed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hLookup]
  have _ : ValidCall caller [wideView inRef] [wideView outRef] := valid
  rfl

#print axioms subtractImpl_non_final_branch_lookup_getter_in_snapshot_mode

/-! ## Named static byte-table matching (#727) -/

/-- Computed 512-byte table equal to `cascadeTable512` but with a distinct non-cons definition. -/
private def namedTable512 : List (BitVec 8) :=
  (List.range 512).map fun i => BitVec.ofNat 8 (i % 256)

/-- One-byte prefix of `namedTable512` placed before the 512-byte read in the getter postcondition
    to check that candidate selection skips narrower reads instead of stopping at the first one. -/
private def firstByte : List (BitVec 8) := namedTable512.take 1

private def lookupNamed512Contract (descriptors : List CIL.StaticDescriptor) :
    MethodContract Unit Reference where
  args _ := []
  results r := [.bufferSpan ⟨.address r, 512, 1, false⟩]
  pre _ m := m.WellFormed ∧ StaticWorldValid descriptors m
  footprint _ := []
  post _ _ after r :=
    SpanView.validate ⟨.address r, 512, 1, false⟩ after = .ok () ∧
    read after r 1 1 = .ok firstByte ∧
    read after r 512 1 = .ok namedTable512 ∧
    StaticWorldValid descriptors after

/-- When a getter's postcondition names a narrower prefix read before a computed 512-byte table
    `namedTable512`, `staticRead` skips the narrower candidate and binds `namedTable512`. -/
theorem rva512_getter_matches_named_table_without_decide :
    (lookupNamed512Contract [rva512Descriptor]).Holds [rva512SpanGetter] 0 := by
  intro _ memory ⟨formed, world⟩
  cil_contract_steps []
  guard_hyp staticRead :ₐ read staticMemory staticRef 512 1 = .ok namedTable512
  exact ⟨(Confined.enterActivation _ memory).trans
    (Confined.of_memoryBelow staticBelow staticGrown),
    staticRef, rfl,
    staticSpanValid, read_slice_bytes_zero staticFormed staticRead 1 (by decide) (by decide),
    staticRead, staticWorld⟩

#print axioms rva512_getter_matches_named_table_without_decide

/-! ## Flag-negating wrapper postcondition substitution (#728) -/

private def compareFlagRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Helpers" .classType
  name := name!"CompareFlag"
  hasThis := false
  genericArity := 0
  parameters := [.primitive .uint64]
  returnType := .primitive .boolean }

private def readOnlyComparePost (x : CIL.W64) (out : List Value) : Prop :=
  True ∧ out = [.scalar (.i32 (if x = 0#64 then 1#32 else 0#32))]

private def listCompareContract : MethodContract CIL.W64 (List Value) where
  args x := [.scalar (.i64 x)]
  results out := out
  pre _ _ := True
  footprint _ := []
  post x _ _ out := readOnlyComparePost x out

@[cil_code] private def negateFlagCeqMethod : CIL.Method := {
  code := [.ldarg 0, .call compareFlagRef {}, .ldc_i4 0, .ceq, .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(1, .direct 1)] }

@[cil_code] private def negateFlagXorMethod : CIL.Method := {
  code := [.ldarg 0, .call compareFlagRef {}, .ldc_i4 1, .xor, .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(1, .direct 1)] }

/-- A flag-negating `ldc.i4.0; ceq; ret` wrapper over a `def`-wrapped `List Value` postcondition
    substitutes the callee output equality and steps through `ceq` and `ret` automatically. -/
theorem flag_negating_ceq_wrapper_substitutes_def_post (memory : Memory) (x : CIL.W64)
    (hCmp : listCompareContract.Holds [negateFlagCeqMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [negateFlagCeqMethod, stubCallee] fuel 0 0
      [.scalar (.i64 x)] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i32
        (if (if x = 0#64 then 1#32 else 0#32) = 0#32 then 1#32 else 0#32))]) := by
  cil_contract_steps [hCmp]
  rfl

#print axioms flag_negating_ceq_wrapper_substitutes_def_post

/-- A flag-negating `ldc.i4.1; xor; ret` wrapper over a `def`-wrapped `List Value` postcondition
    substitutes the callee output equality and steps through `xor` and `ret` automatically. -/
theorem flag_negating_xor_wrapper_substitutes_def_post (memory : Memory) (x : CIL.W64)
    (hCmp : listCompareContract.Holds [negateFlagXorMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [negateFlagXorMethod, stubCallee] fuel 0 0
      [.scalar (.i64 x)] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i32
        ((if x = 0#64 then 1#32 else 0#32) ^^^ 1#32))]) := by
  cil_contract_steps [hCmp]
  rfl

#print axioms flag_negating_xor_wrapper_substitutes_def_post

/-! ## Long literal `ValidCall` view lists and large consumer caller bundles -/

/-- Callee requiring a 16-entry literal `ValidCall` input list of the same readable view. -/
private def sixteenViewReadContract : MethodContract (Reference × CIL.W64) CIL.W64 where
  args input := [.reference (.address input.1)]
  results out := [.scalar (.i64 out)]
  pre input m :=
    ValidCall m [
      wideView input.1, wideView input.1, wideView input.1, wideView input.1,
      wideView input.1, wideView input.1, wideView input.1, wideView input.1,
      wideView input.1, wideView input.1, wideView input.1, wideView input.1,
      wideView input.1, wideView input.1, wideView input.1, wideView input.1] [] ∧
    read m { input.1 with offset := input.1.offset + 8 } 8 1 =
      .ok (numberBytes input.2.toNat 8)
  footprint _ := []
  post input _ _ out := out = input.2

/-- A callee requiring a 16-element literal `ValidCall` list discharges from the caller's single
    readable view without classifying the terminal `[]` as an abstract tail. -/
theorem sixteen_view_literal_validCall_discharges_without_tail_witness (memory : Memory)
    (inRef : Reference) (w : CIL.W64)
    (valid : ValidCall memory [wideView inRef] [])
    (wordRead : read memory { inRef with offset := inRef.offset + 8 } 8 1 =
      .ok (numberBytes w.toNat 8))
    (hCallee : sixteenViewReadContract.Holds [callOffsetReadMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [callOffsetReadMethod, stubCallee] fuel 0 0
      [.reference (.address inRef)] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 w)]) := by
  cil_contract_steps [hCallee]
  obtain rfl := call.post
  rfl

#print axioms sixteen_view_literal_validCall_discharges_without_tail_witness

/-- Consumer caller bundle with nine fields (`valid`, `world`, and seven `True` fields). -/
private structure LargeCallingBundle (descriptors : List CIL.StaticDescriptor) (m : Memory)
    (inputs outputs : List ArgumentView) : Prop where
  valid : ValidCall m inputs outputs
  world : StaticWorldValid descriptors m
  pad1 : True
  pad2 : True
  pad3 : True
  pad4 : True
  pad5 : True
  pad6 : True
  pad7 : True

/-- Snapshot stepping and precondition discharge inspect consumer caller bundles with more than
    eight fields and leave the caller bundle intact through `ret`. -/
theorem large_nine_field_caller_bundle_steps_and_discharges
    (descriptors : List CIL.StaticDescriptor) (caller entered : Memory) (inRef h0 : Reference)
    (copyBytes : List (BitVec 8))
    (cond : LargeCallingBundle descriptors caller [pairView inRef] [])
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
  have _ : LargeCallingBundle descriptors caller [pairView inRef] [] := cond
  obtain rfl := call.post
  rfl

#print axioms large_nine_field_caller_bundle_steps_and_discharges

/-! ## Frame-entry carry order, post-getter `WellFormed`, pre-call homes, and post-call `stloc` -/

private def storeThenRereadCallerRef : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [
    .ldarg 0, .ldfld Tests.WordFields.low, .stloc 0,
    .ldarg 0, .ldfld Tests.WordFields.high, .ldloc 0, .add, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

/-- Entering a frame via an explicit `enter.setup` fact derives post-entry `ValidCall` formation
    and reads before pc 0, and keeps rereads of a caller reference after a private local store
    stated at the caller's memory even when a post-entry `ValidCall` is also in scope (#733). -/
theorem enter_store_then_reread_caller_reference_in_snapshot_mode
    (caller entered : Memory) (inRef h0 : Reference)
    (valid : ValidCall caller [pairView inRef] [])
    (enter : EntryChecked storeThenRereadCallerRef [.reference (.address inRef)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ caller entered
      [.word64] [.bytes .word64 h0]) :
    WP (Execution (fun fuel => invoke [storeThenRereadCallerRef] fuel 0
      [.reference (.address inRef)] caller))
      (fun result => result.2 = [.scalar (.i64
        ((pairView inRef).word caller 8 + (pairView inRef).word caller 0))]) := by
  have found : ([storeThenRereadCallerRef] : CIL.Program)[0]? = some storeThenRereadCallerRef := rfl
  have validEntered : ValidCall entered [pairView inRef] [] :=
    valid.after_memoryBelow enter.entryMemory.kept enter.entryMemory.wellFormed
  have _ := validEntered
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup]
  rfl

#print axioms enter_store_then_reread_caller_reference_in_snapshot_mode

/-- Entering a frame from `invoke` via a direct `enterFrame` equation (without `EntryChecked` or
    `EntryMemory`) derives post-entry `ValidCall` formation and reads before pc 0 and keeps
    post-store rereads stated at the caller's memory (#733). -/
theorem direct_enterFrame_store_then_reread_caller_reference
    (caller entered : Memory) (inRef h0 : Reference)
    (valid : ValidCall caller [pairView inRef] [])
    (setup : enterFrame storeThenRereadCallerRef [.reference (.address inRef)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (formed : entered.WellFormed) :
    WP (Execution (fun fuel => invoke [storeThenRereadCallerRef] fuel 0
      [.reference (.address inRef)] caller))
      (fun result => result.2 = [.scalar (.i64
        ((pairView inRef).word caller 8 + (pairView inRef).word caller 0))]) := by
  have found : ([storeThenRereadCallerRef] : CIL.Program)[0]? = some storeThenRereadCallerRef := rfl
  have _ := homes
  have _ := formed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, setup]
  rfl

#print axioms direct_enterFrame_store_then_reread_caller_reference

/-- Synthetic `Unsafe.Add<Vector256<ulong>>` call reference for symbolic static table indexing. -/
private def unsafeAddVec256Ref : CIL.Extraction.MethodRef := {
  owner := CIL.Extraction.unsafeOwner
  name := name!"Add"
  hasThis := false
  genericArity := 1
  methodArguments := [vector256UInt64]
  parameters := [.byref vector256UInt64, .primitive .int32]
  returnType := .byref vector256UInt64 }

/-- Consumer-style symbolic table row address lemma requiring `m.WellFormed` and the 512-byte
    table read produced by the lookup getter. -/
private theorem table_row_add {m : Memory} {r : Reference} {idx : BitVec 32}
    (formed : m.WellFormed) (loaded : read m r 512 1 = .ok cascadeTable512)
    (bound : idx.toNat < 16) :
    add m r 32 (BitVec.ofInt 64 idx.toInt) =
      .ok { r with offset := r.offset + 32 * idx.toNat } := by
  have hNonNeg : idx.toNat < 2 ^ 31 := by omega
  have hInt : idx.toInt = (idx.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp [show 2 * idx.toNat < 2 ^ 32 by omega]
  have hCast : BitVec.ofInt 64 idx.toInt = BitVec.ofNat 64 idx.toNat := by
    rw [hInt]
    rfl
  rw [hCast]
  simpa using add_slice_of_read formed loaded 32 idx.toNat (by decide) (by omega)

#print axioms table_row_add

/-- Consumer-style symbolic table row vector load lemma requiring `m.WellFormed` and the 512-byte
    table read produced by the lookup getter. -/
private theorem table_row_load {m : Memory} {r : Reference} {idx : BitVec 32}
    (formed : m.WellFormed) (loaded : read m r 512 1 = .ok cascadeTable512)
    (bound : idx.toNat < 16) :
    loadValue m (.address { r with offset := r.offset + 32 * idx.toNat }) 32 false =
      .ok (.v256 (BitVec.ofNat 256
        (byteNumber ((cascadeTable512.drop (32 * idx.toNat)).take 32)))) := by
  have slice := read_slice_bytes formed loaded (32 * idx.toNat) 32 (by decide) (by omega)
  have loadedVal := loadValue_of_read (width := 32) (by decide) slice
  simpa [numericOfWidth, decode_vector256] using loadedVal

#print axioms table_row_load

@[cil_code] private def getterThenSymbolicTableLoad : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [
    .call getBroadcastLookupRef {},
    .call byteGetRef {},
    .ldarg 1,
    .call unsafeAddVec256Ref {},
    .ldobj vector256UInt64,
    .stloc 0,
    .ldloc 0,
    .ret]
  locals := [.v256 0], localKinds := [.vector256], returnsValue := true
  links := [(0, .direct 1)] }

/-- After a static lookup getter in snapshot mode, a symbolic `Unsafe.Add<Vector256<ulong>>` and
    `ldobj` driven by consumer lemmas requiring `m.WellFormed` see the post-getter `WellFormed`
    automatically and continue through `stloc`, `ldloc`, and `ret` in one walk (#734). -/
theorem lookup_getter_then_symbolic_unsafeAdd_ldobj_stloc_in_one_walk
    (caller entered : Memory) (inRef h0 : Reference) (idx : BitVec 32)
    (bound : idx.toNat < 16)
    (cond : CallingCond [rva512Descriptor] caller [wideView inRef] [])
    (checked : EntryChecked getterThenSymbolicTableLoad
      [.reference (.address inRef), .scalar (.i32 idx)]
      ⟨0, [.bytes .vector256 h0], [h0.allocation], 0, []⟩ caller entered
      [.vector256] [.bytes .vector256 h0])
    (hLookup : (lookup512Contract [rva512Descriptor]).Holds
      [getterThenSymbolicTableLoad, rva512SpanGetter] 1) :
    WP (Execution (fun fuel => run [getterThenSymbolicTableLoad, rva512SpanGetter] fuel 0 0
      [.reference (.address inRef), .scalar (.i32 idx)]
      ⟨0, [.bytes .vector256 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.v256 (BitVec.ofNat 256
        (byteNumber ((cascadeTable512.drop (32 * idx.toNat)).take 32))))]) := by
  have _ := cond
  have _ := checked
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _)
    [hLookup, table_row_add, table_row_load, bound]
  rfl

#print axioms lookup_getter_then_symbolic_unsafeAdd_ldobj_stloc_in_one_walk

/-- Bundled table-row rewrite rules passed through dotted field projections (`rules.add`,
    `rules.load`), which Lean parses as identifiers requiring elaboration in
    `factsMentionWellFormed`. -/
private structure RowRules : Prop where
  add : type_of% @table_row_add
  load : type_of% @table_row_load

/-- Passing `Memory.WellFormed`-guarded rewrite rules via unparenthesized structure field
    projections (`rules.add`, `rules.load`) still supplies the post-getter `WellFormed` proof
    and steps through `Unsafe.Add`, `ldobj`, `stloc`, `ldloc`, and `ret` (#734). -/
theorem lookup_getter_then_projected_row_rules_in_one_walk
    (caller entered : Memory) (inRef h0 : Reference) (idx : BitVec 32)
    (bound : idx.toNat < 16) (rules : RowRules)
    (cond : CallingCond [rva512Descriptor] caller [wideView inRef] [])
    (checked : EntryChecked getterThenSymbolicTableLoad
      [.reference (.address inRef), .scalar (.i32 idx)]
      ⟨0, [.bytes .vector256 h0], [h0.allocation], 0, []⟩ caller entered
      [.vector256] [.bytes .vector256 h0])
    (hLookup : (lookup512Contract [rva512Descriptor]).Holds
      [getterThenSymbolicTableLoad, rva512SpanGetter] 1) :
    WP (Execution (fun fuel => run [getterThenSymbolicTableLoad, rva512SpanGetter] fuel 0 0
      [.reference (.address inRef), .scalar (.i32 idx)]
      ⟨0, [.bytes .vector256 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.v256 (BitVec.ofNat 256
        (byteNumber ((cascadeTable512.drop (32 * idx.toNat)).take 32))))]) := by
  have _ := cond
  have _ := checked
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _)
    [hLookup, rules.add, rules.load, bound]
  rfl

#print axioms lookup_getter_then_projected_row_rules_in_one_walk

/-- Resuming a snapshot walk after a composed getter call using the pre-call snapshot identifier
    adopts the carried post-call `LocalSnapshots` hypothesis at the active memory and completes
    the subsequent vector `stloc` through `ret` (#734). -/
theorem resume_snapshot_walk_after_call_uses_carried_snapshots_for_stloc
    (caller entered : Memory) (inRef h0 : Reference) (idx : BitVec 32)
    (bound : idx.toNat < 16)
    (cond : CallingCond [rva512Descriptor] caller [wideView inRef] [])
    (checked : EntryChecked getterThenSymbolicTableLoad
      [.reference (.address inRef), .scalar (.i32 idx)]
      ⟨0, [.bytes .vector256 h0], [h0.allocation], 0, []⟩ caller entered
      [.vector256] [.bytes .vector256 h0])
    (hLookup : (lookup512Contract [rva512Descriptor]).Holds
      [getterThenSymbolicTableLoad, rva512SpanGetter] 1) :
    WP (Execution (fun fuel => run [getterThenSymbolicTableLoad, rva512SpanGetter] fuel 0 0
      [.reference (.address inRef), .scalar (.i32 idx)]
      ⟨0, [.bytes .vector256 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.v256 (BitVec.ofNat 256
        (byteNumber ((cascadeTable512.drop (32 * idx.toNat)).take 32))))]) := by
  have _ := cond
  have _ := checked
  have initSnap := LocalSnapshots.empty entered [.bytes .vector256 h0]
  cil_contract_steps (snapshots := initSnap) 2 [hLookup]
  cil_contract_steps (snapshots := initSnap) [table_row_add, table_row_load, bound]
  rfl

#print axioms resume_snapshot_walk_after_call_uses_carried_snapshots_for_stloc

private def storeProductRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Kernel" .classType
  name := name!"StoreProduct"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64), .primitive .uint64, .primitive .uint64]
  returnType := .void }

/-- External/caller-output store helper matching a multiply kernel's terminal `StoreProduct` call
    whose footprint lies below the caller's local-home boundary. -/
private def storeProductContract : MethodContract (Reference × CIL.W64 × CIL.W64) Unit where
  args input := [.reference (.address input.1), .scalar (.i64 input.2.1), .scalar (.i64 input.2.2)]
  results _ := []
  pre input m := ValidCall m [] [wideView input.1]
  footprint input := [(input.1, 32)]
  post input _ after _ :=
    read after input.1 8 1 = .ok (numberBytes input.2.1.toNat 8)

@[cil_code] private def kernelWithPureCallThenStoreProduct : CIL.Method := {
  code := [
    .ldarg 1, .stloc 0,
    .ldloc 0, .call pureAddOneRef {}, .stloc 1,
    .ldarg 0, .ldloc 0, .ldloc 1, .call storeProductRef {},
    .ret]
  locals := [.i64 0, .i64 0], localKinds := [.word64, .word64], returnsValue := false
  links := [(3, .direct 1), (8, .direct 2)] }

/-- On a caller-output call (Case 2 in `carrySnapshotsAcrossCall`), `CompleteWritableHomes` at the
    pre-call memory (`storedLocal_1`) stays in scope alongside the post-call copy (`called_1`),
    while earlier walk memories before an empty-footprint helper call (`storedLocal`) are still
    cleared (#735). -/
theorem caller_output_call_retains_pre_call_complete_writable_homes
    (caller entered : Memory) (outRef h0 h1 : Reference) (x : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef])
    (setup : enterFrame kernelWithPureCallThenStoreProduct
      [.reference (.address outRef), .scalar (.i64 x)] caller =
      .ok (⟨0, [.bytes .word64 h0, .bytes .word64 h1], [h0.allocation, h1.allocation], 0, []⟩,
        entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity
      [.word64, .word64] [.bytes .word64 h0, .bytes .word64 h1])
    (formed : entered.WellFormed)
    (hPure : pureAddOneContract.Holds
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] 1)
    (hStore : storeProductContract.Holds
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] 2) :
    WP (Execution (fun fuel => run
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] fuel 0 0
      [.reference (.address outRef), .scalar (.i64 x)]
      ⟨0, [.bytes .word64 h0, .bytes .word64 h1], [h0.allocation, h1.allocation], 0, []⟩
      [] entered))
      (fun result => result.2 = [] ∧
        read result.1 outRef 8 1 = .ok (numberBytes x.toNat 8)) := by
  have _ := valid
  have _ := setup
  have _ := homes
  have _ := formed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hPure, hStore]
  have preStoreHomes : CompleteWritableHomes storedLocal_1 caller.nextIdentity
      [.word64, .word64] [.bytes .word64 h0, .bytes .word64 h1] := by assumption
  have _postStoreHomes : CompleteWritableHomes called_1 caller.nextIdentity
      [.word64, .word64] [.bytes .word64 h0, .bytes .word64 h1] := by assumption
  fail_if_success (
    have _cleared : CompleteWritableHomes storedLocal caller.nextIdentity
      [.word64, .word64] [.bytes .word64 h0, .bytes .word64 h1] := by assumption)
  have h0Fresh := preStoreHomes.writable.home_bound 0 .word64 h0 rfl
  have h1Fresh := preStoreHomes.writable.home_bound 1 .word64 h1 rfl
  have outOld : outRef.allocation < caller.nextIdentity :=
    valid.wellFormed.access_bound (valid.writable (wideView outRef) (by simp))
  have leftBelow := leaveFrame_preserves_memory_below
    ⟨0, [.bytes .word64 h0, .bytes .word64 h1], [h0.allocation, h1.allocation], 0, []⟩
    called_1 caller.nextIdentity (by
      intro id mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> assumption)
  exact ⟨rfl, (leftBelow.read outRef outOld 8 1).trans call_1.post⟩

#print axioms caller_output_call_retains_pre_call_complete_writable_homes

/-- Reducible abbreviation for a contract's abstract `List Value` result stack. -/
private abbrev ResultStack := List Value

/-- Contract returning an abstract `ResultStack` abbreviation fixed by a `CallResult.post`
    conjunction equality. -/
private def resultStackContract : MethodContract CIL.W64 ResultStack where
  args x := [.scalar (.i64 x)]
  results out := out
  pre _ _ := True
  footprint _ := []
  post x _ _ out := True ∧ out = [.scalar (.i64 (x + 2))]

@[cil_code] private def callListResultThenStloc : CIL.Method := {
  code := [.ldarg 0, .call listResultRef {}, .stloc 0, .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(1, .direct 1)] }

/-- A byte-backed `stloc` immediately after a composed call whose `ResultStack` (`List Value`
    abbreviation) output is fixed by a conjunction equality in `CallResult.post` rewrites the
    abstract output before storing, introducing `storedLocal`, `localBelow`, and `localWrite`
    and reaching `ret` (#736). -/
theorem snapshot_stloc_after_call_substitutes_list_value_post
    (caller entered : Memory) (h0 : Reference) (x : CIL.W64)
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (formed : entered.WellFormed)
    (hList : resultStackContract.Holds [callListResultThenStloc, stubCallee] 1) :
    WP (Execution (fun fuel => run [callListResultThenStloc, stubCallee] fuel 0 0
      [.scalar (.i64 x)] ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i64 (x + 2))]) := by
  have _ := homes
  have _ := formed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hList]
  have _ := storedLocal
  have _ := localBelow
  have _ := localWrite
  rfl

#print axioms snapshot_stloc_after_call_substitutes_list_value_post

/-! ## Pure-call post rewriting, post-entry `ValidCall` form derivation, and walk-tail names -/

/-- `def`-wrapped postcondition equating both a tuple result and the final memory to the entry
    memory (mirroring `sub_borrow` / `add_carry` helpers). -/
private def purePairSubPost (input : CIL.W64 × CIL.W64) (before after : Memory)
    (out : CIL.W64 × CIL.W64) : Prop :=
  out = (input.1 - input.2, if input.1 < input.2 then 1#64 else 0#64) ∧ after = before

private def purePairSubRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Scalar" .classType
  name := name!"SubBorrow"
  hasThis := false
  genericArity := 0
  parameters := [.primitive .uint64, .primitive .uint64]
  returnType := .primitive .uint64 }

private def purePairSubContract : MethodContract (CIL.W64 × CIL.W64) (CIL.W64 × CIL.W64) where
  args input := [.scalar (.i64 input.1), .scalar (.i64 input.2)]
  results out := [.scalar (.i64 out.1)]
  pre _ _ := True
  footprint _ := []
  post := purePairSubPost

@[cil_code] private def callPurePairThenWriteAndRead : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [
    .ldarg 0,
    .ldarg 1, .ldfld Tests.WordFields.low,
    .ldarg 1, .ldfld Tests.WordFields.high,
    .call purePairSubRef {},
    .stind .i8,
    .ldarg 1, .ldfld Tests.WordFields.low,
    .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(5, .direct 1)] }

/-- A pure call whose `def`-wrapped postcondition fixes `out = e ∧ after = before` rewrites the
    active goal target (including `Prod` projection reduction) when crossing the call in a
    non-snapshot walk, so subsequent writes and rereads stay at the entry memory while `call.post`
    remains intact for `obtain ⟨rfl, rfl⟩` (#739). -/
theorem pure_pair_call_substitutes_result_and_memory_in_non_snapshot_walk
    (memory afterWrite : Memory) (outRef inRef : Reference)
    (valid : ValidCall memory [pairView inRef] [pairView outRef])
    (apart : Apart inRef 16 (outRef, 8))
    (wrote : write memory outRef
      (numberBytes ((pairView inRef).word memory 0 - (pairView inRef).word memory 8).toNat 8) 1 =
      .ok afterWrite)
    (hSub : purePairSubContract.Holds [callPurePairThenWriteAndRead, stubCallee] 1) :
    WP (Execution (fun fuel => run [callPurePairThenWriteAndRead, stubCallee] fuel 0 0
      [.reference (.address outRef), .reference (.address inRef)]
      ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.1 = afterWrite ∧
        result.2 = [.scalar (.i64 ((pairView inRef).word memory 0))]) := by
  have _ := valid
  have writeStep := step_stind_i8_of_write wrote
  have confinedW : Confined [(outRef, 8)] memory afterWrite :=
    Confined.write wrote (by simp [numberBytes])
  have reread := confinedW.read_apart valid.wellFormed
    (valid.input_snapshot (pairView inRef) (by simp)) (by
      intro entry member
      simp only [List.mem_singleton] at member
      subst member
      exact apart)
  have formedAfter := write_preserves_wellFormed _ _ _ _ _ valid.wellFormed wrote
  have validAfter := valid.after_write wrote
  have wordRead :
      ∀ (body : CIL.Method) (operand : CIL.Extraction.FieldRef),
        body.fieldShape operand = .value 0 8 false →
        ∀ (pc : Nat) (args : List Value) (frame : Frame) (rest : List Value),
          step body (.ldfld operand) pc args frame
            (.reference (.address inRef) :: rest) afterWrite =
          .ok (.next (pc + 1)
            (.scalar (.i64 ((pairView inRef).word memory 0)) :: rest) frame afterWrite) := by
    intro body operand shape pc args frame rest
    have len : ((pairView inRef).bytes memory).length = (pairView inRef).width := by
      simp [ArgumentView.bytes]
    rw [← len] at reread
    rw [ArgumentView.word_eq]
    exact step_ldfld_unsigned_home (field := { offset := 0, width := 8 }) formedAfter reread
      (by simp [len]) (show ScalarWidth 8 by decide) body operand shape pc args frame rest
  cil_contract_steps [hSub, writeStep, validAfter.input_formed (pairView inRef) (by simp), wordRead]
  obtain ⟨rfl, rfl⟩ := call.post
  exact ⟨rfl, rfl⟩

#print axioms pure_pair_call_substitutes_result_and_memory_in_non_snapshot_walk

@[cil_code] private def callPurePairDirectRet : CIL.Method := {
  code := [.ldarg 0, .ldarg 1, .call purePairSubRef {}, .ret]
  locals := [], returnsValue := true
  links := [(2, .direct 1)] }

/-- When `cil_contract_steps` uses `with`, pure-call postcondition equalities stay unrewritten in
    the goal target so callers and generated outlines can destructure `call.post` directly. -/
theorem pure_pair_call_with_clause_keeps_output_unrewritten
    (memory : Memory) (x y : CIL.W64)
    (hSub : purePairSubContract.Holds [callPurePairDirectRet, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [callPurePairDirectRet, stubCallee] fuel 0
      [.scalar (.i64 x), .scalar (.i64 y)] memory))
      (fun result => ∃ w : CIL.W64, result.2 = [.scalar (.i64 w)] ∧ w = x - y) := by
  cil_contract_steps [hSub, leaveFrame] with called1 output1 call1
  have post1 := call1.post
  dsimp only [purePairSubContract, purePairSubPost] at post1
  obtain ⟨outEq, memEq⟩ := post1
  subst called1
  refine ⟨output1.1, rfl, ?_⟩
  exact congrArg Prod.fst outEq

#print axioms pure_pair_call_with_clause_keeps_output_unrewritten

/-- `def`-wrapped postcondition asserting `after = before` alone (without fixing the output). -/
private def pureMemOnlyPost (_ : CIL.W64) (before after : Memory) (_ : CIL.W64) : Prop :=
  after = before

private def pureMemOnlyContract : MethodContract CIL.W64 CIL.W64 where
  args x := [.scalar (.i64 x)]
  results out := [.scalar (.i64 out)]
  pre _ _ := True
  footprint _ := []
  post := pureMemOnlyPost

@[cil_code] private def callMemOnlyThenPurePairSnapshot : CIL.Method := {
  code := [
    .ldarg 0, .call pureAddOneRef {},
    .ldarg 1, .call purePairSubRef {},
    .stloc 0, .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(1, .direct 1), (3, .direct 2)] }

/-- In snapshot mode, both a `def`-wrapped `after = before` call and a `def`-wrapped
    `out = e ∧ after = before` tuple call keep the entry memory across the calls and substitute
    the tuple projection before `stloc`, closing without manual `call.post` rewrites (#739). -/
theorem pure_memory_only_and_pair_calls_in_snapshot_walk
    (caller entered : Memory) (h0 : Reference) (x y : CIL.W64)
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (formed : entered.WellFormed)
    (hMemOnly : pureMemOnlyContract.Holds
      [callMemOnlyThenPurePairSnapshot, stubCallee, stubCallee] 1)
    (hPair : purePairSubContract.Holds
      [callMemOnlyThenPurePairSnapshot, stubCallee, stubCallee] 2) :
    WP (Execution (fun fuel => run
      [callMemOnlyThenPurePairSnapshot, stubCallee, stubCallee] fuel 0 0
      [.scalar (.i64 x), .scalar (.i64 y)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => ∃ w, result.2 = [.scalar (.i64 (w - y))]) := by
  have _ := homes
  have _ := formed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hMemOnly, hPair]
  have _ : MemoryBelow caller.nextIdentity entered storedLocal := walkBelow
  have _ : CallResult purePairSubContract
      [callMemOnlyThenPurePairSnapshot, stubCallee, stubCallee] 2 (output, y) entered called_1
      output_1 := lastCall
  exact ⟨output, rfl⟩

#print axioms pure_memory_only_and_pair_calls_in_snapshot_walk

private def pureReadRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Lookup" .classType
  name := name!"GetPtr"
  hasThis := false
  genericArity := 0
  parameters := []
  returnType := .byref (.primitive .uint64) }

private def pureReadContract (ptr : Reference) (word : CIL.W64) :
    MethodContract Unit Reference where
  args _ := []
  results r := [.reference (.address r)]
  pre _ _ := True
  footprint _ := []
  post _ before after out :=
    after = before ∧ out = ptr ∧ read after out 8 1 = .ok (numberBytes word.toNat 8)

@[cil_code] private def callPureReadThenLoad : CIL.Method := {
  code := [.call pureReadRef {}, .ldind .i8, .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(0, .direct 1)] }

/-- A pure call whose postcondition states `after = before ∧ out = ptr ∧ read after out 8 1 = .ok _`
    lifts the unpacked `read` fact across both `after = before` and `out = ptr`, allowing a
    subsequent `ldind_u8` to step automatically at `before` (#739). -/
theorem pure_call_with_extra_read_fact_unpacks_at_before_memory
    (memory : Memory) (ptr : Reference) (word : CIL.W64) (formed : memory.WellFormed)
    (hRead : (pureReadContract ptr word).Holds [callPureReadThenLoad, stubCallee] 1) :
    WP (Execution (fun fuel => run [callPureReadThenLoad, stubCallee] fuel 0 0
      [] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.1 = memory ∧ result.2 = [.scalar (.i64 word)]) := by
  have _ := formed
  cil_contract_steps [hRead]
  exact ⟨rfl, rfl⟩

#print axioms pure_call_with_extra_read_fact_unpacks_at_before_memory

private def unchangedMemory (before after : Memory) : Prop :=
  after = before

private def pureReadUnchangedContract (ptr : Reference) (word : CIL.W64) :
    MethodContract Unit Reference where
  args _ := []
  results r := [.reference (.address r)]
  pre _ _ := True
  footprint _ := []
  post _ before after out :=
    unchangedMemory before after ∧ out = ptr ∧ read after out 8 1 = .ok (numberBytes word.toNat 8)

/-- A pure call whose `after = before` conjunct is hidden behind a `def` still reduces the
    conjunct, rewrites the goal target to `before`, and unpacks the `read` fact (#739). -/
theorem pure_call_with_def_unchanged_conjunct_unpacks_at_before_memory
    (memory : Memory) (ptr : Reference) (word : CIL.W64) (formed : memory.WellFormed)
    (hRead : (pureReadUnchangedContract ptr word).Holds [callPureReadThenLoad, stubCallee] 1) :
    WP (Execution (fun fuel => run [callPureReadThenLoad, stubCallee] fuel 0 0
      [] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.1 = memory ∧ result.2 = [.scalar (.i64 word)]) := by
  have _ := formed
  cil_contract_steps [hRead]
  exact ⟨rfl, rfl⟩

#print axioms pure_call_with_def_unchanged_conjunct_unpacks_at_before_memory

private def pureReadIdMemoryContract (ptr : Reference) (word : CIL.W64) :
    MethodContract Unit Reference where
  args _ := []
  results r := [.reference (.address r)]
  pre _ _ := True
  footprint _ := []
  post _ before after out :=
    after = id before ∧ out = ptr ∧ read after out 8 1 = .ok (numberBytes word.toNat 8)

/-- A pure call whose memory equality has a reducible operand (`after = id before`) passes the
    pre-filter, rewrites the goal target to `before`, and unpacks the `read` fact (#739). -/
theorem pure_call_with_reducible_memory_eq_unpacks_at_before_memory
    (memory : Memory) (ptr : Reference) (word : CIL.W64) (formed : memory.WellFormed)
    (hRead : (pureReadIdMemoryContract ptr word).Holds [callPureReadThenLoad, stubCallee] 1) :
    WP (Execution (fun fuel => run [callPureReadThenLoad, stubCallee] fuel 0 0
      [] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.1 = memory ∧ result.2 = [.scalar (.i64 word)]) := by
  have _ := formed
  cil_contract_steps [hRead]
  exact ⟨rfl, rfl⟩

#print axioms pure_call_with_reducible_memory_eq_unpacks_at_before_memory

/-- Consumer entry bundle exposing an earlier `enterFrame` field before `setup` and `homes` (with
    no `EntryMemory` field). -/
private structure SetupOnlyEntry (body : CIL.Method) (args : List Value) (frame : Frame)
    (previous caller entered : Memory) (kinds : List CIL.LocalKind) (slots : List LocalSlot) :
    Prop where
  previousSetup : enterFrame stubCallee [] previous = .ok (⟨0, [], [], 0, []⟩, caller)
  setup : enterFrame body args caller = .ok (frame, entered)
  homes : CompleteWritableHomes entered caller.nextIdentity kinds slots

private theorem SetupOnlyEntry.writableHomes {body : CIL.Method} {args : List Value} {frame : Frame}
    {previous caller entered : Memory} {kinds : List CIL.LocalKind} {slots : List LocalSlot}
    (entry : SetupOnlyEntry body args frame previous caller entered kinds slots) :
    WritableHomes entered caller.nextIdentity kinds slots :=
  entry.homes.writable

#print axioms SetupOnlyEntry.writableHomes

private def refCalleeRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Helper" .classType
  name := name!"ReadPair"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64)]
  returnType := .primitive .uint64 }

private def refCalleeContract : MethodContract Reference CIL.W64 where
  args r := [.reference (.address r)]
  results w := [.scalar (.i64 w)]
  pre r m := ValidCall m [pairView r] []
  footprint _ := []
  post r before after w := after = before ∧ w = (pairView r).word before 0

@[cil_code] private def callRefAfterEnterMethod : CIL.Method := {
  code := [.ldarg 0, .call refCalleeRef {}, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(1, .direct 1)] }

/-- Starting directly at the call instruction (`pc = 1`) with the reference already on the stack,
    `cil_contract_call` derives `form entered inRef = .ok inRef` from caller `ValidCall` and a bare
    `enterFrame` equation without relying on a preceding `ldarg` or `Memory.WellFormed.form_below`
    (#740). -/
theorem cil_contract_call_after_wp_enter_derives_validCall_form
    (caller entered : Memory) (inRef h0 : Reference)
    (valid : ValidCall caller [pairView inRef] [])
    (setup : enterFrame callRefAfterEnterMethod [.reference (.address inRef)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (hCallee : refCalleeContract.Holds [callRefAfterEnterMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [callRefAfterEnterMethod, stubCallee] fuel 0 1
      [.reference (.address inRef)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩
      [.reference (.address inRef)] entered))
      (fun result => result.2 = [.scalar (.i64 ((pairView inRef).word caller 0))]) := by
  have _ := valid
  have _ := setup
  cil_contract_call hCallee inRef []
  intro after out calledRes
  obtain ⟨rfl, rfl⟩ := calledRes.post
  cil_contract_steps []
  rfl

#print axioms cil_contract_call_after_wp_enter_derives_validCall_form

set_option linter.unusedVariables false in
/-- After `WP.enter`, a `.setup`-only entry bundle with an outer `previousSetup` before `setup`
    still carries caller `ValidCall` formation and word reads across entry and local stores in
    snapshot mode, and a call-free walk after `clear` does not publish a pre-walk `CallResult` as
    `lastCall` (#740, #741). -/
theorem setup_only_entry_bundle_carries_validCall_in_snapshot_walk
    (previous caller entered : Memory) (inRef h0 : Reference) (unused : Nat)
    (prior : MethodContract Unit Unit)
    (priorResult : CallResult prior [] 0 () caller caller ())
    (valid : ValidCall caller [pairView inRef] [])
    (enter : SetupOnlyEntry storeThenRereadCallerRef [.reference (.address inRef)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ previous caller entered
      [.word64] [.bytes .word64 h0])
    (formed : entered.WellFormed) :
    WP (Execution (fun fuel => invoke [storeThenRereadCallerRef] fuel 0
      [.reference (.address inRef)] caller))
      (fun result => result.2 = [.scalar (.i64
        ((pairView inRef).word caller 8 + (pairView inRef).word caller 0))]) := by
  have _ := valid
  have _ := formed
  apply WP.enter rfl
    (ValidCall.checked_args (by
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      exact valid.checked_input (input := pairView inRef) (by simp))) enter.setup
  have found : ([storeThenRereadCallerRef] : CIL.Program)[0]? = some storeThenRereadCallerRef := rfl
  have previousCall := priorResult
  clear unused
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found]
  fail_if_success have stale : CallResult prior [] 0 () caller caller () := lastCall
  have _ : MemoryBelow caller.nextIdentity caller storedLocal := walkBelow
  rfl

#print axioms setup_only_entry_bundle_carries_validCall_in_snapshot_walk

@[cil_code] private def twoCallsAndStoresMethod : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [
    .ldarg 0, .ldfld Tests.WordFields.low, .stloc 0,
    .ldloc 0, .call pureAddOneRef {}, .stloc 1,
    .ldloc 1, .call pureAddOneRef {}, .ret]
  locals := [.i64 0, .i64 0], localKinds := [.word64, .word64], returnsValue := true
  links := [(4, .direct 1), (7, .direct 1)] }

/-- A multi-call snapshot walk exposes stable accessible `lastCall` (the newest `CallResult`) and
    `walkBelow` (the cumulative `MemoryBelow caller.nextIdentity caller final` chain) without any
    user-created `MemoryBelow` variable, and supports `with` naming for the earliest call (#741). -/
theorem multi_call_snapshot_walk_exposes_lastCall_and_walkBelow
    (caller entered : Memory) (inRef h0 h1 : Reference)
    (valid : ValidCall caller [pairView inRef] [])
    (enter : EntryChecked twoCallsAndStoresMethod [.reference (.address inRef)]
      ⟨0, [.bytes .word64 h0, .bytes .word64 h1], [h0.allocation, h1.allocation], 0, []⟩
      caller entered [.word64, .word64] [.bytes .word64 h0, .bytes .word64 h1])
    (hPure : pureAddOneContract.Holds [twoCallsAndStoresMethod, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [twoCallsAndStoresMethod, stubCallee] fuel 0
      [.reference (.address inRef)] caller))
      (fun result => result.2 = [.scalar (.i64 ((pairView inRef).word caller 0 + 1 + 1))]) := by
  have _ := valid
  have found : ([twoCallsAndStoresMethod, stubCallee] : CIL.Program)[0]? =
      some twoCallsAndStoresMethod := rfl
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup, hPure]
    with firstMem firstVal firstCall
  have _ : CallResult pureAddOneContract [twoCallsAndStoresMethod, stubCallee] 1
      ((pairView inRef).word caller 0) storedLocal firstMem firstVal := firstCall
  have _ : CallResult pureAddOneContract [twoCallsAndStoresMethod, stubCallee] 1
      firstVal storedLocal_1 called_1 output_1 := lastCall
  have _ : MemoryBelow caller.nextIdentity caller called_1 := walkBelow
  obtain rfl := firstCall.post
  obtain rfl := lastCall.post
  rfl

#print axioms multi_call_snapshot_walk_exposes_lastCall_and_walkBelow

/-- Consecutive snapshot walks refresh `lastCall` and `walkBelow` to the newest walk's tail
    without shadowing a user's own non-`let` hypothesis (#741). -/
theorem consecutive_walks_refresh_walk_tail_names
    (caller entered : Memory) (inRef h0 h1 : Reference) (lastCall : Nat)
    (valid : ValidCall caller [pairView inRef] [])
    (enter : EntryChecked twoCallsAndStoresMethod [.reference (.address inRef)]
      ⟨0, [.bytes .word64 h0, .bytes .word64 h1], [h0.allocation, h1.allocation], 0, []⟩
      caller entered [.word64, .word64] [.bytes .word64 h0, .bytes .word64 h1])
    (hPure : pureAddOneContract.Holds [twoCallsAndStoresMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [twoCallsAndStoresMethod, stubCallee] fuel 0 0
      [.reference (.address inRef)]
      ⟨0, [.bytes .word64 h0, .bytes .word64 h1], [h0.allocation, h1.allocation], 0, []⟩
      [] entered))
      (fun result => result.2 = [.scalar (.i64 ((pairView inRef).word caller 0 + 1 + 1))] ∧
        lastCall = lastCall) := by
  have _ := valid
  have _ := enter
  have initSnap := LocalSnapshots.empty entered [.bytes .word64 h0, .bytes .word64 h1]
  cil_contract_steps (snapshots := initSnap) 5 [hPure]
  have _ : MemoryBelow caller.nextIdentity caller called := walkBelow
  have _ : Nat := lastCall
  cil_contract_steps (snapshots := initSnap) [hPure]
  have _ : MemoryBelow caller.nextIdentity caller called_1 := walkBelow
  have _ : Nat := lastCall
  obtain rfl := call.post
  obtain rfl := call_1.post
  exact ⟨rfl, trivial⟩

#print axioms consecutive_walks_refresh_walk_tail_names

/-! ## Caller 32-byte/vector loads, `lastCallBelow`/`walkHomes`, 8-byte stores, output rewrites,
    and post-entry `cil_contract_construct` -/

/-- 8-byte single-word argument view helper. -/
private abbrev wordView (r : Reference) : ArgumentView := ⟨r, 8⟩

private def vector128UInt64 : CIL.Extraction.TypeExpr :=
  .apply (.constructor CIL.Extraction.intrinsicsScope "System.Runtime.Intrinsics.Vector128`1")
    (.primitive .uint64)

private def wordsTypeExpr : CIL.Extraction.TypeExpr :=
  .aggregate "T::Words" 0

private def vector128LoadUnsafeRef : CIL.Extraction.MethodRef := {
  owner := .atom CIL.Extraction.intrinsicsScope "System.Runtime.Intrinsics.Vector128" .classType
  name := name!"LoadUnsafe"
  hasThis := false
  genericArity := 1
  methodArguments := [.primitive .uint64]
  parameters := [.byref (.primitive .uint64)]
  returnType := vector128UInt64 }

private def vector128LoadUnsafeOffsetRef : CIL.Extraction.MethodRef := {
  owner := .atom CIL.Extraction.intrinsicsScope "System.Runtime.Intrinsics.Vector128" .classType
  name := name!"LoadUnsafe"
  hasThis := false
  genericArity := 1
  methodArguments := [.primitive .uint64]
  parameters := [.byref (.primitive .uint64), .primitive .uintPtr]
  returnType := vector128UInt64 }

private def vector256LoadUnsafeRef : CIL.Extraction.MethodRef := {
  owner := .atom CIL.Extraction.intrinsicsScope "System.Runtime.Intrinsics.Vector256" .classType
  name := name!"LoadUnsafe"
  hasThis := false
  genericArity := 1
  methodArguments := [.primitive .uint64]
  parameters := [.byref (.primitive .uint64)]
  returnType := vector256UInt64 }

private def unsafeReadUnalignedVec128Ref : CIL.Extraction.MethodRef := {
  owner := CIL.Extraction.unsafeOwner
  name := name!"ReadUnaligned"
  hasThis := false
  genericArity := 1
  methodArguments := [vector128UInt64]
  parameters := [.byref (.primitive .byte)]
  returnType := vector128UInt64 }

@[cil_code] private def loadAggregate32AfterEntry : CIL.Method := {
  environment := Tests.WordFields.wordsEnvironment
  code := [.ldarg 0, .ldobj wordsTypeExpr, .stloc 0, .ldloc 0, .ret]
  locals := [.aggregate (List.replicate 32 0)], localKinds := [.aggregate 32]
  returnsValue := true }

/-- A walk discharges a 32-byte aggregate `.ldobj` of a caller operand after frame entry directly
    from caller `ValidCall`, with no manual `kept.read` or `valid.input_snapshot` restatement. -/
theorem caller_aggregate_32_load_discharged_after_entry
    (caller entered : Memory) (inRef h0 : Reference)
    (valid : ValidCall caller [wideView inRef] [])
    (enter : EntryChecked loadAggregate32AfterEntry [.reference (.address inRef)]
      ⟨0, [.bytes (.aggregate 32) h0], [h0.allocation], 0, []⟩ caller entered
      [.aggregate 32] [.bytes (.aggregate 32) h0]) :
    WP (Execution (fun fuel => invoke [loadAggregate32AfterEntry] fuel 0
      [.reference (.address inRef)] caller))
      (fun result => result.2 = [.scalar (.aggregate ((wideView inRef).bytes caller))]) := by
  have _ := valid
  have found : ([loadAggregate32AfterEntry] : CIL.Program)[0]? =
      some loadAggregate32AfterEntry := rfl
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup]
  rfl

#print axioms caller_aggregate_32_load_discharged_after_entry

@[cil_code] private def loadVectorsAfterHandEnter : CIL.Method := {
  environment := Tests.WordFields.wordsEnvironment
  code := [
    .ldarg 0, .call vector128LoadUnsafeRef {}, .stloc 0,
    .ldarg 0, .ldc_i8 2, .call vector128LoadUnsafeOffsetRef {}, .stloc 1,
    .ldarg 0, .call vector256LoadUnsafeRef {}, .stloc 2,
    .ldarg 0, .call unsafeReadUnalignedVec128Ref {}, .pop,
    .ldloc 2, .ret]
  locals := [.v128 0, .v128 0, .v256 0]
  localKinds := [.vector128, .vector128, .vector256]
  returnsValue := true }

/-- After a hand `WP.enter`, `Vector128.LoadUnsafe` (with and without element offset),
    `Vector256.LoadUnsafe`, and `Unsafe.ReadUnaligned` discharge from caller `ValidCall` alone
    without restating an entered `ValidCall` or `input_snapshot`. -/
theorem vector_loads_discharged_across_hand_wp_enter
    (caller entered : Memory) (inRef h0 h1 h2 : Reference)
    (valid : ValidCall caller [wideView inRef] [])
    (setup : enterFrame loadVectorsAfterHandEnter [.reference (.address inRef)] caller =
      .ok (⟨0, [.bytes .vector128 h0, .bytes .vector128 h1, .bytes .vector256 h2],
        [h0.allocation, h1.allocation, h2.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity
      [.vector128, .vector128, .vector256]
      [.bytes .vector128 h0, .bytes .vector128 h1, .bytes .vector256 h2]) :
    WP (Execution (fun fuel => invoke [loadVectorsAfterHandEnter] fuel 0
      [.reference (.address inRef)] caller))
      (fun result => result.2 =
        [.scalar (.v256 (BitVec.ofNat 256 (byteNumber ((wideView inRef).bytes caller))))]) := by
  have _ := valid
  have _ := homes
  apply WP.enter rfl
    (ValidCall.checked_args (by
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      exact valid.checked_input (input := wideView inRef) (by simp))) setup
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  rfl

#print axioms vector_loads_discharged_across_hand_wp_enter

@[cil_code] private def readExplicitCallerBytesAfterHandEnter : CIL.Method := {
  environment := Tests.WordFields.wordsEnvironment
  code := [.ldarg 0, .call vector256LoadUnsafeRef {}, .ret]
  locals := [], localKinds := [], returnsValue := true }

/-- An explicit caller `read` hypothesis carries across a hand `WP.enter` without manual
    `enterFrame_preserves_caller_memory` restatement. -/
theorem caller_read_carried_across_hand_wp_enter
    (caller entered : Memory) (inRef : Reference) (bytes : List (BitVec 8))
    (formed : caller.WellFormed)
    (validArg : checkedValue caller (.reference (.address inRef)) =
      .ok (.reference (.address inRef)))
    (callerRead : read caller inRef 32 1 = .ok bytes)
    (setup : enterFrame readExplicitCallerBytesAfterHandEnter [.reference (.address inRef)] caller =
      .ok (⟨0, [], [], 0, []⟩, entered)) :
    WP (Execution (fun fuel => invoke [readExplicitCallerBytesAfterHandEnter] fuel 0
      [.reference (.address inRef)] caller))
      (fun result => result.2 = [.scalar (.v256 (BitVec.ofNat 256 (byteNumber bytes)))]) := by
  have _ := formed
  have _ := callerRead
  apply WP.enter rfl (by simp [validArg, Pure.pure, Except.pure]) setup
  cil_contract_steps []
  rfl

#print axioms caller_read_carried_across_hand_wp_enter

@[cil_code] private def directStoreProductMethod : CIL.Method := {
  code := [.ldarg 0, .ldarg 1, .ldarg 1, .call storeProductRef {}, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := false
  links := [(3, .direct 1)] }

bind_entry kernelEntry (outRef : Reference) (x : CIL.W64) (caller : Memory)
    (valid : ValidCall caller [] [wideView outRef]) :=
  kernelWithPureCallThenStoreProduct
  with [.reference (.address outRef), .scalar (.i64 x)] from caller
  allocating valid.wellFormed

/-- From `bind_entry ... allocating` (with no `have homes := enter.completeHomes`, `enteredFormed`,
    or `entryMemory`), a walk ending in a caller-writing call carries `CompleteWritableHomes`,
    exposes `lastCall`, `lastCallBelow`, and `walkHomes`, and closes the contract tail directly. -/
theorem bind_entry_caller_writing_walk_exposes_lastCallBelow_and_walkHomes
    (caller : Memory) (outRef : Reference) (x : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef])
    (hPure : pureAddOneContract.Holds
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] 1)
    (hStore : storeProductContract.Holds
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] 2) :
    WP (Execution (fun fuel => invoke
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] fuel 0
      [.reference (.address outRef), .scalar (.i64 x)] caller))
      (fun result => result.2 = [] ∧
        read result.1 outRef 8 1 = .ok (numberBytes x.toNat 8)) := by
  have found :
      ([kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] : CIL.Program)[0]? =
        some kernelWithPureCallThenStoreProduct := rfl
  obtain ⟨h0, h1, entered, enter⟩ := kernelEntry.checked outRef x caller valid
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup, hPure, hStore]
  have _ : MemoryBelow caller.nextIdentity caller storedLocal_1 := lastCallBelow
  have _ : CompleteWritableHomes called_1 caller.nextIdentity
      [.word64, .word64] [.bytes .word64 h0, .bytes .word64 h1] := walkHomes
  have _ : CompleteWritableHomes storedLocal_1 caller.nextIdentity
      [.word64, .word64] [.bytes .word64 h0, .bytes .word64 h1] := lastCallHomes
  have h0Fresh := walkHomes.writable.home_bound 0 .word64 h0 rfl
  have h1Fresh := walkHomes.writable.home_bound 1 .word64 h1 rfl
  have outOld : outRef.allocation < caller.nextIdentity :=
    valid.wellFormed.access_bound (valid.writable (wideView outRef) (by simp))
  have leftBelow := leaveFrame_preserves_memory_below (kernelEntry.frame caller h0 h1)
      called_1 caller.nextIdentity (by
    intro id mem
    simp only [kernelEntry.frame, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> assumption)
  exact ⟨rfl, (leftBelow.read outRef outOld 8 1).trans lastCall.post⟩

#print axioms bind_entry_caller_writing_walk_exposes_lastCallBelow_and_walkHomes

/-- Even with zero local stores before a caller-writing call, `lastCallBelow` synthesizes
    `MemoryBelow caller.nextIdentity caller entered` and never shadows a user `lastCallBelow` or
    `walkHomes` hypothesis. -/
theorem zero_store_caller_writing_walk_synthesizes_lastCallBelow_without_shadowing
    (caller entered : Memory) (outRef h0 : Reference) (x : CIL.W64)
    (lastCallBelow : Nat) (walkHomes : Nat)
    (valid : ValidCall caller [] [wideView outRef])
    (setup : enterFrame directStoreProductMethod
      [.reference (.address outRef), .scalar (.i64 x)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (hStore : storeProductContract.Holds [directStoreProductMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [directStoreProductMethod, stubCallee] fuel 0 0
      [.reference (.address outRef), .scalar (.i64 x)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [] ∧ lastCallBelow = lastCallBelow ∧ walkHomes = walkHomes) := by
  have _ := valid
  have _ := setup
  have _ := homes
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hStore]
  have _ : Nat := lastCallBelow
  have _ : Nat := walkHomes
  exact ⟨rfl, trivial, trivial⟩

#print axioms zero_store_caller_writing_walk_synthesizes_lastCallBelow_without_shadowing

/-- Zero-store caller-writing walk without conflicting names exposes `lastCallBelow` synthesized
    from `enterFrame` and `walkHomes` at the post-call memory. -/
theorem zero_store_caller_writing_walk_exposes_synthesized_lastCallBelow
    (caller entered : Memory) (outRef h0 : Reference) (x : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef])
    (setup : enterFrame directStoreProductMethod
      [.reference (.address outRef), .scalar (.i64 x)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (hStore : storeProductContract.Holds [directStoreProductMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [directStoreProductMethod, stubCallee] fuel 0 0
      [.reference (.address outRef), .scalar (.i64 x)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = []) := by
  have _ := valid
  have _ := setup
  have _ := homes
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hStore]
  have _ : MemoryBelow caller.nextIdentity caller entered := lastCallBelow
  have _ : CompleteWritableHomes called caller.nextIdentity [.word64] [.bytes .word64 h0] :=
    walkHomes
  rfl

#print axioms zero_store_caller_writing_walk_exposes_synthesized_lastCallBelow

@[cil_code] private def storeWord8AfterEntryMethod : CIL.Method := {
  code := [.ldarg 0, .ldind .i8, .stloc 0, .ldarg 1, .ldloc 0, .stind .i8, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := false }

bind_entry storeWord8Entry (inRef outRef : Reference) (caller : Memory)
    (valid : ValidCall caller [wordView inRef] [wordView outRef]) :=
  storeWord8AfterEntryMethod
  with [.reference (.address inRef), .reference (.address outRef)] from caller
  allocating valid.wellFormed

/-- Post-entry 8-byte `stind.i8` to a non-UInt256 `out ulong` reference steps and introduces
    `written` without manual `valid.after_enterFrame enter.setup` or `frame.wellFormed`. -/
theorem post_entry_eight_byte_output_store_steps_without_manual_transport
    (caller : Memory) (inRef outRef : Reference)
    (valid : ValidCall caller [wordView inRef] [wordView outRef]) :
    WP (Execution (fun fuel => invoke [storeWord8AfterEntryMethod] fuel 0
      [.reference (.address inRef), .reference (.address outRef)] caller))
      (fun result => result.2 = [] ∧
        read result.1 outRef 8 1 = .ok (numberBytes ((wordView inRef).word caller 0).toNat 8)) := by
  have found : ([storeWord8AfterEntryMethod] : CIL.Program)[0]? =
      some storeWord8AfterEntryMethod := rfl
  obtain ⟨h0, entered, enter⟩ := storeWord8Entry.checked inRef outRef caller valid
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup]
  have h0Fresh := walkHomes.writable.home_bound 0 .word64 h0 rfl
  have outOld : outRef.allocation < caller.nextIdentity :=
    valid.wellFormed.access_bound (valid.writable (wordView outRef) (by simp))
  have leftBelow := leaveFrame_preserves_memory_below (storeWord8Entry.frame caller h0)
      stored caller.nextIdentity (by
    intro id mem
    simp only [storeWord8Entry.frame, List.mem_singleton] at mem
    subst mem
    exact h0Fresh)
  have rb : read stored outRef 8 1 =
      .ok (numberBytes ((wordView inRef).word caller 0).toNat 8) := by
    simpa [ArgumentView.word_eq, List.take_of_length_le] using readback
  exact ⟨rfl, (leftBelow.read outRef outOld 8 1).trans rb⟩

#print axioms post_entry_eight_byte_output_store_steps_without_manual_transport

private def addCarryRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Scalar" .classType
  name := name!"AddCarry"
  hasThis := false
  genericArity := 0
  parameters := [.primitive .uint64, .primitive .uint64, .byref (.primitive .uint64)]
  returnType := .primitive .uint64 }

/-- Memory-writing helper contract (mirroring `addCarry` / `multiply64`) that writes an 8-byte
    output buffer (`after ≠ before`) and also fixes a tuple output in `post`. -/
private def addCarryContract :
    MethodContract (CIL.W64 × CIL.W64 × Reference) (CIL.W64 × CIL.W64) where
  args input := [.scalar (.i64 input.1), .scalar (.i64 input.2.1), .reference (.address input.2.2)]
  results out := [.scalar (.i64 out.1)]
  pre input m := ValidCall m [] [wordView input.2.2]
  footprint input := [(input.2.2, 8)]
  post input _ after out :=
    read after input.2.2 8 1 = .ok (numberBytes (input.1 + input.2.1).toNat 8) ∧
    out = (input.1 ^^^ input.2.1, input.1 + input.2.1)

@[cil_code] private def callAddCarryThenUseOutput : CIL.Method := {
  code := [
    .ldarg 0, .ldarg 1, .ldarg 2, .call addCarryRef {},
    .stloc 0, .ldloc 0, .ldc_i8 1, .add, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(3, .direct 1)] }

/-- A memory-writing call (`after ≠ before`) whose postcondition also fixes `output = e`
    substitutes `output` in the goal target while keeping `called`, `output`, and `call` intact
    for post-walk memory proofs; `with` leaves `output` unrewritten. -/
theorem memory_writing_call_substitutes_output_and_keeps_call_facts
    (caller entered : Memory) (outRef h0 : Reference) (x y : CIL.W64)
    (valid : ValidCall caller [] [wordView outRef])
    (setup : enterFrame callAddCarryThenUseOutput
      [.scalar (.i64 x), .scalar (.i64 y), .reference (.address outRef)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (hAddCarry : addCarryContract.Holds [callAddCarryThenUseOutput, stubCallee] 1) :
    WP (Execution (fun fuel => run [callAddCarryThenUseOutput, stubCallee] fuel 0 0
      [.scalar (.i64 x), .scalar (.i64 y), .reference (.address outRef)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result =>
        result.2 = [.scalar (.i64 ((x ^^^ y) + 1#64))] ∧
        read result.1 outRef 8 1 = .ok (numberBytes (x + y).toNat 8)) := by
  have _ := valid
  have _ := setup
  have _ := homes
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hAddCarry]
  have outOld : outRef.allocation < caller.nextIdentity :=
    valid.wellFormed.access_bound (valid.writable (wordView outRef) (by simp))
  have h0Fresh := walkHomes.writable.home_bound 0 .word64 h0 rfl
  have keptAfter : MemoryBelow caller.nextIdentity called storedLocal :=
    localBelow
  have leftBelow := leaveFrame_preserves_memory_below
    ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ storedLocal caller.nextIdentity (by
      intro id mem
      simp only [List.mem_singleton] at mem
      subst mem
      exact h0Fresh)
  exact ⟨rfl, ((leftBelow.read outRef outOld 8 1).trans
    (keptAfter.read outRef outOld 8 1)).trans lastCall.post.1⟩

#print axioms memory_writing_call_substitutes_output_and_keeps_call_facts

/-- Passing `with` on a memory-writing call with an output equality keeps `output` unrewritten. -/
theorem memory_writing_call_with_clause_keeps_output_unrewritten
    (memory : Memory) (outRef : Reference) (x y : CIL.W64)
    (valid : ValidCall memory [] [wordView outRef])
    (hAddCarry : addCarryContract.Holds
      [{ code := [.ldarg 0, .ldarg 1, .ldarg 2, .call addCarryRef {}, .ret]
         locals := [], returnsValue := true, links := [(3, .direct 1)] }, stubCallee] 1) :
    WP (Execution (fun fuel => run
      [{ code := [.ldarg 0, .ldarg 1, .ldarg 2, .call addCarryRef {}, .ret]
         locals := [], returnsValue := true, links := [(3, .direct 1)] }, stubCallee] fuel 0 0
      [.scalar (.i64 x), .scalar (.i64 y), .reference (.address outRef)]
      ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => ∃ w, result.2 = [.scalar (.i64 w)] ∧ w = x ^^^ y) := by
  have _ := valid
  cil_contract_steps [hAddCarry] with called1 out1 call1
  refine ⟨out1.1, rfl, congrArg Prod.fst call1.post.2⟩

#print axioms memory_writing_call_with_clause_keeps_output_unrewritten

private def ctorPairRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Pair" .valueType
  name := name!".ctor"
  hasThis := true
  genericArity := 0
  parameters := [.primitive .uint64]
  returnType := .void }

private def ctorPairBytes (w : CIL.W64) : List (BitVec 8) :=
  numberBytes w.toNat 8 ++ numberBytes (w + 1#64).toNat 8

private def ctorPairContract : MethodContract (Reference × CIL.W64) Unit where
  args input := [.reference (.address input.1), .scalar (.i64 input.2)]
  results _ := []
  pre input m := m.WellFormed ∧ access m input.1 16 1 true = .ok ()
  footprint input := [(input.1, 16)]
  post input _ final _ := read final input.1 16 1 = .ok (ctorPairBytes input.2)

private theorem ctorPair_constructs :
    ctorPairContract.Constructs 16 Prod.fst (fun input _ => ctorPairBytes input.2) :=
  ⟨fun _ => rfl, fun _ _ _ _ readback => readback⟩

#print axioms ctorPair_constructs

@[cil_code] private def constructThenStlocMethod : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .newobj (.arity 1), .ldfld Tests.WordFields.low, .stloc 0, .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(1, .aggregate 1 16)] }

/-- Plain `cil_contract_construct` after a hand `enterFrame` closes `wellFormed` automatically from
    caller `ValidCall`, and a subsequent `cil_contract_steps (snapshots := initSnap)` automatically
    transports `initSnap` across `ConstructStorage` + `CallResult`, discovers `LoopFrame.homes` and
    `kept.formed`, and steps through `stloc 0` without manual restatements. -/
theorem plain_construct_after_hand_enter_and_snapshot_stloc
    (caller entered : Memory) (inRef h0 : Reference) (w : CIL.W64)
    (valid : ValidCall caller [wordView inRef] [])
    (setup : enterFrame constructThenStlocMethod [.scalar (.i64 w)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (frame : LoopFrame [] caller entered [.word64] [.bytes .word64 h0] (fun _ => none))
    (hCtor : ctorPairContract.Holds [constructThenStlocMethod, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [constructThenStlocMethod, stubCallee] fuel 0
      [.scalar (.i64 w)] caller))
      (fun result => result.2 = [.scalar (.i64 w)]) := by
  have _ := valid
  have _ := frame
  have hLen : (ctorPairBytes w).length = 16 := by simp [ctorPairBytes, numberBytes_length]
  have hLow : (ctorPairBytes w).take 8 = numberBytes w.toNat 8 := by
    simp [ctorPairBytes, numberBytes_length]
  apply WP.enter rfl rfl setup
  have initSnap := LocalSnapshots.empty entered [.bytes .word64 h0]
  cil_contract_steps (snapshots := initSnap) 1 []
  cil_contract_construct hCtor ctorPair_constructs (fun this => (this, w)) []
  intro _ _ _ _ _ _ _
  cil_contract_steps (snapshots := initSnap) [hLen, hLow, decode_word64]
  rfl

#print axioms plain_construct_after_hand_enter_and_snapshot_stloc

/-- `cil_contract_construct (snapshots := ...)` after a hand `enterFrame` with `LoopFrame` and
    caller `ValidCall` closes `wellFormed` and carries `LocalSnapshots` and `LoopFrame.homes`
    across `newobj` so `stloc 0` steps directly in one follow-up walk. -/
theorem snapshot_construct_after_hand_enter_carries_loopFrame_homes
    (caller entered : Memory) (inRef h0 : Reference) (w : CIL.W64)
    (valid : ValidCall caller [wordView inRef] [])
    (setup : enterFrame constructThenStlocMethod [.scalar (.i64 w)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (frame : LoopFrame [] caller entered [.word64] [.bytes .word64 h0] (fun _ => none))
    (hCtor : ctorPairContract.Holds [constructThenStlocMethod, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [constructThenStlocMethod, stubCallee] fuel 0
      [.scalar (.i64 w)] caller))
      (fun result => result.2 = [.scalar (.i64 w)]) := by
  have _ := valid
  have _ := frame
  have hLen : (ctorPairBytes w).length = 16 := by simp [ctorPairBytes, numberBytes_length]
  have hLow : (ctorPairBytes w).take 8 = numberBytes w.toNat 8 := by
    simp [ctorPairBytes, numberBytes_length]
  apply WP.enter rfl rfl setup
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) 1 []
  cil_contract_construct (snapshots := LocalSnapshots.empty _ _)
    hCtor ctorPair_constructs (fun this => (this, w)) []
  cil_contract_steps (snapshots := localSnapshots) [hLen, hLow, decode_word64]
  rfl

#print axioms snapshot_construct_after_hand_enter_carries_loopFrame_homes

/-- Constructs a pair from its argument and returns the low word. -/
@[cil_code] private def constructThenLoadMethod : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .newobj (.arity 1), .ldfld Tests.WordFields.low, .ret]
  locals := [], returnsValue := true
  links := [(1, .aggregate 1 16)] }

/-- When the context does not bound the frame's activation, the snapshot form leaves the bound as
    the `issued` goal beside the continuation. -/
theorem snapshot_construct_leaves_issued (memory : Memory) (w : CIL.W64) (activation : Nat)
    (formed : memory.WellFormed) (late : True → activation ≤ memory.nextIdentity)
    (hCtor : ctorPairContract.Holds [constructThenLoadMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [constructThenLoadMethod, stubCallee] fuel 0 1
      [.scalar (.i64 w)] ⟨activation, [], [], 0, []⟩ [.scalar (.i64 w)] memory))
      (fun result => result.2 = [.scalar (.i64 w)]) := by
  have hLen : (ctorPairBytes w).length = 16 := by simp [ctorPairBytes, numberBytes_length]
  have hLow : (ctorPairBytes w).take 8 = numberBytes w.toNat 8 := by
    simp [ctorPairBytes, numberBytes_length]
  cil_contract_construct (snapshots := LocalSnapshots.empty _ _)
    hCtor ctorPair_constructs (fun this => (this, w)) []
  case issued => exact late trivial
  cil_contract_steps (snapshots := localSnapshots) [hLen, hLow, decode_word64]
  rfl

#print axioms snapshot_construct_leaves_issued

private def memoryMarshalReadUInt64Ref : CIL.Extraction.MethodRef := {
  owner := .atom CIL.Extraction.runtimeScope
    "System.Runtime.InteropServices.MemoryMarshal" .classType
  name := name!"Read"
  hasThis := false
  genericArity := 1
  parameters := [.apply (.constructor CIL.Extraction.runtimeScope "System.ReadOnlySpan`1")
    (.primitive .byte)]
  returnType := .primitive .uint64
  methodArguments := [.primitive .uint64] }

@[cil_code] private def marshalReadUInt64Method : CIL.Method := {
  code := [.call memoryMarshalReadUInt64Ref {}, .ret]
  locals := [], localKinds := [], returnsValue := true }

/-- Unlinked `MemoryMarshal.Read<UInt64>` at PC 0 consuming `.bufferSpan ⟨.address r, 8, 1, false⟩`
    steps from the span validation and eight-byte read facts and returns the decoded scalar. -/
theorem memoryMarshal_read_uint64_from_bufferSpan
    (memory : Memory) (r : Reference) (bytes : List (BitVec 8))
    (spanValid : (⟨.address r, 8, 1, false⟩ : SpanView).validate memory = .ok ())
    (rd : read memory r 8 1 = .ok bytes) :
    WP (Execution (fun fuel => run [marshalReadUInt64Method] fuel 0 0 []
      ⟨0, [], [], 0, []⟩ [.bufferSpan ⟨.address r, 8, 1, false⟩] memory))
      (fun result => result.2 = [.scalar (.i64 (BitVec.ofNat 64 (byteNumber bytes)))]) := by
  cil_contract_steps [spanValid, rd]
  rfl

#print axioms memoryMarshal_read_uint64_from_bufferSpan

@[cil_code] private def rawStoreAfterWriteMethod : CIL.Method := {
  code := [.stind .i8, .ret]
  locals := [], localKinds := [], returnsValue := false }

/-- Starting a walk at `stind .i8` in `after` with only caller `valid`, frame `setup`, and raw
    `wrote : write entered otherRef bytes align = .ok after` derives `ValidCall.after_write`
    and steps the output store directly to its readback. -/
theorem post_entry_output_store_after_raw_write
    (caller entered after : Memory) (outRef otherRef : Reference) (val : CIL.W64)
    (bytes : List (BitVec 8)) (align : Nat)
    (valid : ValidCall caller [] [wordView outRef])
    (setup : enterFrame rawStoreAfterWriteMethod [] caller = .ok (⟨0, [], [], 0, []⟩, entered))
    (wrote : write entered otherRef bytes align = .ok after) :
    WP (Execution (fun fuel => run [rawStoreAfterWriteMethod] fuel 0 0 []
      ⟨0, [], [], 0, []⟩ [.scalar (.i64 val), .reference (.address outRef)] after))
      (fun result => result.2 = [] ∧
        read result.1 outRef 8 1 = .ok (numberBytes val.toNat 8)) := by
  have _ := valid
  have _ := setup
  have _ := wrote
  cil_contract_steps []
  exact ⟨rfl, readback⟩

#print axioms post_entry_output_store_after_raw_write

/-- Variant of `addCarryContract` fixing the pair output via component equalities
    `out.1 = a ∧ out.2 = b`. -/
private def addCarryProjContract :
    MethodContract (CIL.W64 × CIL.W64 × Reference) (CIL.W64 × CIL.W64) where
  args input := [.scalar (.i64 input.1), .scalar (.i64 input.2.1), .reference (.address input.2.2)]
  results out := [.scalar (.i64 out.1)]
  pre input m := ValidCall m [] [wordView input.2.2]
  footprint input := [(input.2.2, 8)]
  post input _ after out :=
    read after input.2.2 8 1 = .ok (numberBytes (input.1 + input.2.1).toNat 8) ∧
    out.1 = (input.1 ^^^ input.2.1) ∧ out.2 = (input.1 + input.2.1)

/-- A memory-writing call whose postcondition fixes a pair output through `out.1 = a ∧ out.2 = b`
    synthesizes `out = (a, b)` via `Prod.ext`, substitutes the output, and keeps `lastCall.post.1`
    for the write fact. -/
theorem memory_writing_call_pair_projection_post_substitutes_output
    (caller entered : Memory) (outRef h0 : Reference) (x y : CIL.W64)
    (valid : ValidCall caller [] [wordView outRef])
    (setup : enterFrame callAddCarryThenUseOutput
      [.scalar (.i64 x), .scalar (.i64 y), .reference (.address outRef)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (hAddCarry : addCarryProjContract.Holds [callAddCarryThenUseOutput, stubCallee] 1) :
    WP (Execution (fun fuel => run [callAddCarryThenUseOutput, stubCallee] fuel 0 0
      [.scalar (.i64 x), .scalar (.i64 y), .reference (.address outRef)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result =>
        result.2 = [.scalar (.i64 ((x ^^^ y) + 1#64))] ∧
        read result.1 outRef 8 1 = .ok (numberBytes (x + y).toNat 8)) := by
  have _ := valid
  have _ := setup
  have _ := homes
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hAddCarry]
  have outOld : outRef.allocation < caller.nextIdentity :=
    valid.wellFormed.access_bound (valid.writable (wordView outRef) (by simp))
  have h0Fresh := walkHomes.writable.home_bound 0 .word64 h0 rfl
  have keptAfter : MemoryBelow caller.nextIdentity called storedLocal :=
    localBelow
  have leftBelow := leaveFrame_preserves_memory_below
    ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ storedLocal caller.nextIdentity (by
      intro id mem
      simp only [List.mem_singleton] at mem
      subst mem
      exact h0Fresh)
  exact ⟨rfl, ((leftBelow.read outRef outOld 8 1).trans
    (keptAfter.read outRef outOld 8 1)).trans lastCall.post.1⟩

#print axioms memory_writing_call_pair_projection_post_substitutes_output

/-- Variant of `addCarryContract` fixing the output through a transparent wrapper `id out = e`. -/
private def addCarryWrappedContract :
    MethodContract (CIL.W64 × CIL.W64 × Reference) (CIL.W64 × CIL.W64) where
  args input := [.scalar (.i64 input.1), .scalar (.i64 input.2.1), .reference (.address input.2.2)]
  results out := [.scalar (.i64 out.1)]
  pre input m := ValidCall m [] [wordView input.2.2]
  footprint input := [(input.2.2, 8)]
  post input _ after out :=
    read after input.2.2 8 1 = .ok (numberBytes (input.1 + input.2.1).toNat 8) ∧
    id out = (input.1 ^^^ input.2.1, input.1 + input.2.1)

/-- A memory-writing call whose postcondition wraps the output equality in a transparent
    wrapper (`id out = e`) still substitutes `output` and keeps `lastCall.post.1`. -/
theorem memory_writing_call_wrapped_output_eq_substitutes_output
    (caller entered : Memory) (outRef h0 : Reference) (x y : CIL.W64)
    (valid : ValidCall caller [] [wordView outRef])
    (setup : enterFrame callAddCarryThenUseOutput
      [.scalar (.i64 x), .scalar (.i64 y), .reference (.address outRef)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (hAddCarry : addCarryWrappedContract.Holds [callAddCarryThenUseOutput, stubCallee] 1) :
    WP (Execution (fun fuel => run [callAddCarryThenUseOutput, stubCallee] fuel 0 0
      [.scalar (.i64 x), .scalar (.i64 y), .reference (.address outRef)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result =>
        result.2 = [.scalar (.i64 ((x ^^^ y) + 1#64))] ∧
        read result.1 outRef 8 1 = .ok (numberBytes (x + y).toNat 8)) := by
  have _ := valid
  have _ := setup
  have _ := homes
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hAddCarry]
  have outOld : outRef.allocation < caller.nextIdentity :=
    valid.wellFormed.access_bound (valid.writable (wordView outRef) (by simp))
  have h0Fresh := walkHomes.writable.home_bound 0 .word64 h0 rfl
  have keptAfter : MemoryBelow caller.nextIdentity called storedLocal :=
    localBelow
  have leftBelow := leaveFrame_preserves_memory_below
    ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ storedLocal caller.nextIdentity (by
      intro id mem
      simp only [List.mem_singleton] at mem
      subst mem
      exact h0Fresh)
  exact ⟨rfl, ((leftBelow.read outRef outOld 8 1).trans
    (keptAfter.read outRef outOld 8 1)).trans lastCall.post.1⟩

#print axioms memory_writing_call_wrapped_output_eq_substitutes_output

/-- A weaker local `MemoryBelow 0 caller entered` does not shadow the full caller-watermark proof
    synthesized from `enterFrame` when exposing `lastCallBelow`. -/
theorem zero_store_caller_writing_walk_prefers_entry_watermark_over_weaker_local
    (caller entered : Memory) (outRef h0 : Reference) (x : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef])
    (setup : enterFrame directStoreProductMethod
      [.reference (.address outRef), .scalar (.i64 x)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (hStore : storeProductContract.Holds [directStoreProductMethod, stubCallee] 1) :
    WP (Execution (fun fuel => run [directStoreProductMethod, stubCallee] fuel 0 0
      [.reference (.address outRef), .scalar (.i64 x)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = []) := by
  have _ := valid
  have _ := setup
  have _ := homes
  have weaker : MemoryBelow 0 caller entered :=
    (enterFrame_preserves_caller_memory _ _ _ _ _ setup).weaken (Nat.zero_le _)
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hStore]
  have _ : MemoryBelow caller.nextIdentity caller entered := lastCallBelow
  have _ : CompleteWritableHomes called caller.nextIdentity [.word64] [.bytes .word64 h0] :=
    walkHomes
  rfl

#print axioms zero_store_caller_writing_walk_prefers_entry_watermark_over_weaker_local

/-! ## Unsigned offsets, folded frames, input transport, aggregate stobj, and walk aliases -/

/-- Synthetic `Unsafe.Add<Vector256<ulong>>(ref, nuint)` call reference (unsigned native offset). -/
private def unsafeAddVec256UnsignedRef : CIL.Extraction.MethodRef := {
  owner := CIL.Extraction.unsafeOwner
  name := name!"Add"
  hasThis := false
  genericArity := 1
  methodArguments := [vector256UInt64]
  parameters := [.byref vector256UInt64, .primitive .uintPtr]
  returnType := .byref vector256UInt64 }

/-- Unsigned twin of `table_row_add`, stated in the `BitVec.ofInt` form produced by
    `step_memory_add_unsigned_i64_eq` for `(nuint)idx`. -/
private theorem table_row_add_unsigned {m : Memory} {r : Reference} {idx : BitVec 32}
    (formed : m.WellFormed) (loaded : read m r 512 1 = .ok cascadeTable512)
    (bound : idx.toNat < 16) :
    add m r 32 (BitVec.ofInt 64 ((BitVec.setWidth 64 idx).toNat : Int)) =
      .ok { r with offset := r.offset + 32 * idx.toNat } := by
  have hToNat : (BitVec.setWidth 64 idx).toNat = idx.toNat := by
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : idx.toNat < 2 ^ 64)]
  have hCast :
      BitVec.ofInt 64 ((BitVec.setWidth 64 idx).toNat : Int) = BitVec.ofNat 64 idx.toNat := by
    rw [hToNat]
    rfl
  rw [hCast]
  simpa using add_slice_of_read formed loaded 32 idx.toNat (by decide) (by omega)

#print axioms table_row_add_unsigned

@[cil_code] private def getterThenUnsignedTableLoad : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [
    .call getBroadcastLookupRef {},
    .call byteGetRef {},
    .ldarg 1,
    .conv_u,
    .call unsafeAddVec256UnsignedRef {},
    .ldobj vector256UInt64,
    .stloc 0,
    .ldloc 0,
    .ret]
  locals := [.v256 0], localKinds := [.vector256], returnsValue := true
  links := [(0, .direct 1)] }

/-- Symbolic unsigned `Unsafe.Add(ref, (nuint)i)` keeps the `BitVec.ofInt` offset unrewritten so
    lookup lemmas in `ofInt` form match in one walk while literal offsets reduce via
    `Int.reduceNatCast'`. -/
theorem lookup_getter_then_unsigned_unsafeAdd_ldobj_in_one_walk
    (caller entered : Memory) (inRef h0 : Reference) (idx : BitVec 32)
    (bound : idx.toNat < 16)
    (cond : CallingCond [rva512Descriptor] caller [wideView inRef] [])
    (checked : EntryChecked getterThenUnsignedTableLoad
      [.reference (.address inRef), .scalar (.i32 idx)]
      ⟨0, [.bytes .vector256 h0], [h0.allocation], 0, []⟩ caller entered
      [.vector256] [.bytes .vector256 h0])
    (hLookup : (lookup512Contract [rva512Descriptor]).Holds
      [getterThenUnsignedTableLoad, rva512SpanGetter] 1) :
    WP (Execution (fun fuel => run [getterThenUnsignedTableLoad, rva512SpanGetter] fuel 0 0
      [.reference (.address inRef), .scalar (.i32 idx)]
      ⟨0, [.bytes .vector256 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.v256 (BitVec.ofNat 256
        (byteNumber ((cascadeTable512.drop (32 * idx.toNat)).take 32))))]) := by
  have _ := cond
  have _ := checked
  have hRowAdd : ∀ {m : Memory} {r : Reference}, m.WellFormed →
      read m r 512 1 = .ok cascadeTable512 →
      add m r 32 (BitVec.ofInt 64 ((BitVec.setWidth 64 idx).toNat : Int)) =
        .ok { r with offset := r.offset + 32 * idx.toNat } :=
    fun formed loaded => table_row_add_unsigned formed loaded bound
  have hRowLoad : ∀ {m : Memory} {r : Reference}, m.WellFormed →
      read m r 512 1 = .ok cascadeTable512 →
      loadValue m (.address { r with offset := r.offset + 32 * idx.toNat }) 32 false =
        .ok (.v256 (BitVec.ofNat 256
          (byteNumber ((cascadeTable512.drop (32 * idx.toNat)).take 32)))) :=
    fun formed loaded => table_row_load formed loaded bound
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hLookup, hRowAdd, hRowLoad]
  rfl

#print axioms lookup_getter_then_unsigned_unsafeAdd_ldobj_in_one_walk

/-- Operator-style method that passes scalar args and a local address to a helper call, then loads
    the written local after `cil_contract_call` and `intro`. -/
@[cil_code] private def opCallThenLdlocMethod : CIL.Method := {
  code := [.ldarg 0, .ldarg 1, .ldloca 1, .call storeProductRef {}, .ldloc 1, .ret]
  locals := [.i64 0, .i64 0], localKinds := [.word64, .word64], returnsValue := true
  links := [(3, .direct 1)] }

private def writeLocalContract : MethodContract (CIL.W64 × CIL.W64 × Reference) Unit where
  args input :=
    [.scalar (.i64 input.1), .scalar (.i64 input.2.1), .reference (.address input.2.2)]
  results _ := []
  pre input m := m.WellFormed ∧ access m input.2.2 8 1 true = .ok ()
  footprint input := [(input.2.2, 8)]
  post input _ final _ := read final input.2.2 8 1 = .ok (numberBytes (input.1 + input.2.1).toNat 8)

bind_entry opCallEntry (x y : CIL.W64) (caller : Memory) (formed : caller.WellFormed) :=
  opCallThenLdlocMethod with [.scalar (.i64 x), .scalar (.i64 y)] from caller allocating formed

/-- After `bind_entry`, a pre-call walk (with folded `opCallEntry.frame`), `cil_contract_call`,
    and `intro`, plain `cil_contract_steps [h1Load]` steps `.ldloc 1` directly without passing
    `opCallEntry.frame` and keeps the frame folded through `.ret`. -/
theorem post_call_ldloc_steps_without_unfolding_bind_entry_frame
    (caller : Memory) (x y : CIL.W64) (formed : caller.WellFormed)
    (hWrite : writeLocalContract.Holds [opCallThenLdlocMethod, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [opCallThenLdlocMethod, stubCallee] fuel 0
      [.scalar (.i64 x), .scalar (.i64 y)] caller))
      (fun result => result.2 = [.scalar (.i64 (x + y))]) := by
  have found :
      ([opCallThenLdlocMethod, stubCallee] : CIL.Program)[0]? = some opCallThenLdlocMethod := rfl
  obtain ⟨h0, h1, entered, opEnter⟩ := opCallEntry.checked x y caller formed
  apply WP.enter rfl rfl opEnter.setup
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) 3 [found, opCallEntry.frame]
  cil_contract_call hWrite (x, y, h1) [found]
  intro called _ wrote
  have h1Load : loadLocal called (.bytes .word64 h1) = .ok (.scalar (.i64 (x + y))) :=
    load_local_word64_of_read wrote.post
  cil_contract_steps [found, h1Load]
  rfl

#print axioms post_call_ldloc_steps_without_unfolding_bind_entry_frame

/-- Consumer-style input wrapper over `ArgumentView.word` with a registered `@[cil_input_below]`
    transport lemma. -/
private def sampleInputVal (r : Reference) (m : Memory) : CIL.W64 :=
  (wordView r).word m 0

@[cil_input_below]
private theorem sampleInputVal_below {watermark : Nat} {before after : Memory}
    (preserved : MemoryBelow watermark before after) (r : Reference)
    (old : r.allocation < watermark) :
    sampleInputVal r after = sampleInputVal r before :=
  (wordView r).word_below preserved old 0

#print axioms sampleInputVal_below

private def readInputCalleeRef : CIL.Extraction.MethodRef := {
  owner := .atom "Test" "Ops" .classType
  name := name!"ReadInput"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64)]
  returnType := .primitive .uint64 }

private def readInputContract : MethodContract Reference CIL.W64 where
  args r := [.reference (.address r)]
  results out := [.scalar (.i64 out)]
  pre r m := ValidCall m [wordView r] []
  footprint _ := []
  post r initial final out := final = initial ∧ out = sampleInputVal r initial + 1#64

@[cil_code] private def callReadInputMethod : CIL.Method := {
  code := [.ldarg 0, .call readInputCalleeRef {}, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(1, .direct 1)] }

/-- Callee postconditions stated at `entered` memory automatically transport `@[cil_input_below]`
    input terms (and `ArgumentView.word`/`bytes`) back to `caller` memory during stepping. -/
theorem callee_postcondition_inputs_transported_to_caller_memory
    (caller entered : Memory) (inRef h0 : Reference)
    (valid : ValidCall caller [wordView inRef] [])
    (setup : enterFrame callReadInputMethod [.reference (.address inRef)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (hCallee : readInputContract.Holds [callReadInputMethod, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [callReadInputMethod, stubCallee] fuel 0
      [.reference (.address inRef)] caller))
      (fun result => result.2 = [.scalar (.i64 (sampleInputVal inRef caller + 1#64))]) := by
  have _ := valid
  have _ := homes
  have found :
      ([callReadInputMethod, stubCallee] : CIL.Program)[0]? = some callReadInputMethod := rfl
  apply WP.enter rfl
    (ValidCall.checked_args (by
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      exact valid.checked_input (input := wordView inRef) (by simp))) setup
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, hCallee]
  rfl

#print axioms callee_postcondition_inputs_transported_to_caller_memory

/-- A caller with no local homes that passes its input directly to a reader. -/
@[cil_code] private def forwardInput : CIL.Method := {
  code := [.ldarg 0, .call readInputCalleeRef {}, .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(1, .direct 1)] }

/-- A reader may create private storage while returning a word from its caller. -/
private def readOperand : MethodContract Reference CIL.W64 where
  args reference := [.reference (.address reference)]
  results value := [.scalar (.i64 value)]
  pre reference memory := ValidCall memory [wordView reference] []
  footprint _ := []
  post reference memory _ value := value = sampleInputVal reference memory + 1#64

/-- The forwarder can state the reader's result at its own caller memory. -/
theorem forward_input_from_activation (caller : Memory) (input : Reference)
    (valid : ValidCall caller [wordView input] [])
    (callee : readOperand.Holds [forwardInput, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [forwardInput, stubCallee] fuel 0
      [.reference (.address input)] caller))
      (fun result => Confined [] caller result.1 ∧
        result.2 = [.scalar (.i64 (sampleInputVal input caller + 1#64))]) := by
  have _ := valid
  cil_contract_steps [callee]
  cil_contract_returns
#print axioms forward_input_from_activation

/-- Two frame identities preserve the same registered read under the caller's bound. -/
theorem nested_activation_input (caller : Memory) (input : Reference)
    (valid : ValidCall caller [wordView input] []) :
    sampleInputVal input caller.enterActivation.enterActivation = sampleInputVal input caller := by
  have _ := valid
  cil_transport_inputs
  rfl
#print axioms nested_activation_input

/-- Method that returns a 32-byte aggregate from a callee and stores it via `stobj` into a valid
    caller output reference. -/
private def wideAggType : CIL.Extraction.TypeExpr :=
  .aggregate "T::Words" 0

cil_value_shape Tests.WordFields.wordsEnvironment wideAggType

private def produceWideAggRef : CIL.Extraction.MethodRef := {
  owner := .atom "Test" "Ops" .classType
  name := name!"ProduceWide"
  hasThis := false
  genericArity := 0
  parameters := [.primitive .uint64]
  returnType := wideAggType }

private def produceWideAggContract : MethodContract CIL.W64 CIL.W64 where
  args x := [.scalar (.i64 x)]
  results out := [.scalar (.aggregate (numberBytes out.toNat 32))]
  pre _ _ := True
  footprint _ := []
  post x initial final out := final = initial ∧ out = x + 1#64

@[cil_code] private def stobjWide32Method : CIL.Method := {
  environment := Tests.WordFields.wordsEnvironment
  code := [.ldarg 0, .ldarg 1, .call produceWideAggRef {}, .stobj wideAggType, .ret]
  locals := [], localKinds := [], returnsValue := false
  links := [(2, .direct 1)] }

/-- A 32-byte `.aggregate (numberBytes ... 32)` `stobj` into a valid caller output steps
    automatically in one walk without a manual `store_output` lemma. -/
theorem aggregate_32_stobj_into_valid_output_steps_automatically
    (caller : Memory) (outRef : Reference) (x : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef])
    (hProduce : produceWideAggContract.Holds [stobjWide32Method, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [stobjWide32Method, stubCallee] fuel 0
      [.reference (.address outRef), .scalar (.i64 x)] caller))
      (fun result => result.2 = [] ∧
        read result.1 outRef 32 1 = .ok (numberBytes (x + 1#64).toNat 32)) := by
  have _ := valid
  have found :
      ([stobjWide32Method, stubCallee] : CIL.Program)[0]? = some stobjWide32Method := rfl
  have hForm : form caller outRef = .ok outRef :=
    valid.output_formed (wideView outRef) (by simp)
  cil_contract_steps [found, hForm, hProduce]
  exact ⟨rfl, readback⟩

#print axioms aggregate_32_stobj_into_valid_output_steps_automatically

/-- Two scalar helper calls and an aggregate producer precede a write to caller storage. -/
@[cil_code] private def helpersThenStore : CIL.Method := {
  environment := Tests.WordFields.wordsEnvironment
  code := [.ldarg 0, .ldarg 1, .call pureAddOneRef {}, .call pureAddOneRef {},
    .call produceWideAggRef {}, .stobj wideAggType, .ret]
  locals := [], localKinds := [], returnsValue := false
  links := [(2, .direct 1), (3, .direct 1), (4, .direct 2)] }

/-- The output stays writable through successive helpers, even when their memories change. -/
theorem activation_keeps_output_across_calls (caller : Memory) (output : Reference)
    (word : CIL.W64) (valid : ValidCall caller [] [wideView output])
    (increment : pureAddOneContract.Holds [helpersThenStore, stubCallee, stubCallee] 1)
    (produce : produceWideAggContract.Holds [helpersThenStore, stubCallee, stubCallee] 2) :
    WP (Execution (fun fuel => invoke [helpersThenStore, stubCallee, stubCallee] fuel 0
      [.reference (.address output), .scalar (.i64 word)] caller))
      (fun result => result.2 = [] ∧
        read result.1 output 32 1 = .ok (numberBytes (word + 1 + 1 + 1#64).toNat 32)) := by
  have _ := valid
  cil_contract_steps [increment, produce]
  have _ : ValidCall caller.enterActivation [] [wideView output] := by assumption
  exact ⟨rfl, readback⟩
#print axioms activation_keeps_output_across_calls

/-- After `cil_contract_construct (snapshots := ...)` and a follow-up snapshot walk executing
    `stloc`, `lastLocalMemory` and `lastLocalWrite` expose stable aliases for the stored-local
    memory and its write fact without naming autogenerated suffixes. -/
theorem snapshot_construct_walk_exposes_lastLocalMemory_and_lastLocalWrite
    (caller entered : Memory) (inRef h0 : Reference) (w : CIL.W64)
    (valid : ValidCall caller [wordView inRef] [])
    (setup : enterFrame constructThenStlocMethod [.scalar (.i64 w)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (frame : LoopFrame [] caller entered [.word64] [.bytes .word64 h0] (fun _ => none))
    (hCtor : ctorPairContract.Holds [constructThenStlocMethod, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [constructThenStlocMethod, stubCallee] fuel 0
      [.scalar (.i64 w)] caller))
      (fun result => result.2 = [.scalar (.i64 w)]) := by
  have _ := valid
  have _ := frame
  have hLen : (ctorPairBytes w).length = 16 := by simp [ctorPairBytes, numberBytes_length]
  have hLow : (ctorPairBytes w).take 8 = numberBytes w.toNat 8 := by
    simp [ctorPairBytes, numberBytes_length]
  apply WP.enter rfl rfl setup
  have initSnap := LocalSnapshots.empty entered [.bytes .word64 h0]
  cil_contract_steps (snapshots := initSnap) 1 []
  cil_contract_construct (snapshots := initSnap) hCtor ctorPair_constructs
    (fun this => (this, w)) []
  cil_contract_steps (snapshots := localSnapshots) [hLen, hLow, decode_word64]
  have _ : write constructed h0 (numberBytes w.toNat 8) 1 = .ok lastLocalMemory := lastLocalWrite
  rfl

#print axioms snapshot_construct_walk_exposes_lastLocalMemory_and_lastLocalWrite

/-- A caller-writing walk exposes `lastCallHomes` and `lastCallGrown`, and
    `CompleteWritableHomes.lower_le_nextIdentity` / `WritableHomes.lower_le_nextIdentity` recover
    `caller.nextIdentity ≤ final.nextIdentity` from non-empty local homes. -/
theorem caller_writing_walk_exposes_lastCallHomes_and_lastCallGrown
    (caller : Memory) (outRef : Reference) (x : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef])
    (hPure : pureAddOneContract.Holds
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] 1)
    (hStore : storeProductContract.Holds
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] 2) :
    WP (Execution (fun fuel => invoke
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] fuel 0
      [.reference (.address outRef), .scalar (.i64 x)] caller))
      (fun result => result.2 = [] ∧
        read result.1 outRef 8 1 = .ok (numberBytes x.toNat 8)) := by
  have found :
      ([kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] : CIL.Program)[0]? =
        some kernelWithPureCallThenStoreProduct := rfl
  obtain ⟨h0, h1, entered, enter⟩ := kernelEntry.checked outRef x caller valid
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup, hPure, hStore]
  have _ : CompleteWritableHomes storedLocal_1 caller.nextIdentity
      [.word64, .word64] [.bytes .word64 h0, .bytes .word64 h1] := lastCallHomes
  have _ : caller.nextIdentity ≤ storedLocal_1.nextIdentity := lastCallGrown
  have wfCalled : called_1.WellFormed := lastCall.wellFormed (by assumption)
  have _ : caller.nextIdentity ≤ called_1.nextIdentity :=
    walkHomes.lower_le_nextIdentity wfCalled
  have _ : caller.nextIdentity ≤ called_1.nextIdentity :=
    walkHomes.writable.lower_le_nextIdentity wfCalled 0 .word64 h0 rfl rfl
  have h0Fresh := walkHomes.writable.home_bound 0 .word64 h0 rfl
  have h1Fresh := walkHomes.writable.home_bound 1 .word64 h1 rfl
  have outOld : outRef.allocation < caller.nextIdentity :=
    valid.wellFormed.access_bound (valid.writable (wideView outRef) (by simp))
  have leftBelow := leaveFrame_preserves_memory_below (kernelEntry.frame caller h0 h1)
      called_1 caller.nextIdentity (by
    intro id mem
    simp only [kernelEntry.frame, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> assumption)
  exact ⟨rfl, (leftBelow.read outRef outOld 8 1).trans lastCall.post⟩

#print axioms caller_writing_walk_exposes_lastCallHomes_and_lastCallGrown

/-! ## Slice-load caller preference, fast DAG transport, `with` + `generalize`,
    `cil_contract_call` alias refresh, and normalized empty frames -/

@[cil_code] private def storeLocalThenLoadCallerMethod : CIL.Method := {
  code := [.ldarg 1, .stloc 0, .ldarg 0, .ldind .i8, .ldloc 0, .add, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

/-- After a snapshot `stloc` introduces `localValid : ValidCall storedLocal ...`, a subsequent
    caller `ldind` still prefers the caller's original `ValidCall` transported across
    `MemoryBelow` (`(wordView inRef).word caller 0`), avoiding post-entry `storedLocal` terms. -/
theorem slice_load_prefers_caller_valid_over_localValid
    (caller entered : Memory) (inRef h0 : Reference) (x : CIL.W64)
    (valid : ValidCall caller [wordView inRef] [])
    (setup : enterFrame storeLocalThenLoadCallerMethod
      [.reference (.address inRef), .scalar (.i64 x)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0]) :
    WP (Execution (fun fuel => invoke [storeLocalThenLoadCallerMethod] fuel 0
      [.reference (.address inRef), .scalar (.i64 x)] caller))
      (fun result => result.2 =
        [.scalar (.i64 (BitVec.ofNat 64 (byteNumber ((wordView inRef).bytes caller)) + x))]) := by
  have _ := valid
  have _ := homes
  have found :
      ([storeLocalThenLoadCallerMethod] : CIL.Program)[0]? =
        some storeLocalThenLoadCallerMethod := rfl
  apply WP.enter rfl
    (ValidCall.checked_args (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact valid.checked_input (input := wordView inRef) (by simp)
      · exact rfl)) setup
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found]
  rfl

#print axioms slice_load_prefers_caller_valid_over_localValid

/-- `cil_transport_inputs` transports repeated `@[cil_input_below]` leaves across multiple
    post-entry memories in one DAG-memoized pass, including inside `ite` branch conditions. -/
theorem cil_transport_inputs_rewrites_ite_and_shared_dag_fast
    (caller entered stored : Memory) (r1 r2 : Reference)
    (valid : ValidCall caller [wordView r1, wordView r2] [])
    (h1 : MemoryBelow caller.nextIdentity caller entered)
    (h2 : MemoryBelow caller.nextIdentity entered stored) :
    (let a := sampleInputVal r1 stored + sampleInputVal r2 entered
     let b := a + a
     if sampleInputVal r1 entered = 0#64 then b + sampleInputVal r2 stored else b + 1#64) =
    (let a := sampleInputVal r1 caller + sampleInputVal r2 caller
     let b := a + a
     if sampleInputVal r1 caller = 0#64 then b + sampleInputVal r2 caller else b + 1#64) := by
  have _ := valid
  have _ := h1
  have _ := h2
  cil_transport_inputs
  rfl

#print axioms cil_transport_inputs_rewrites_ite_and_shared_dag_fast

private def writeInputToHomeRef : CIL.Extraction.MethodRef := {
  owner := .atom "Test" "Ops" .classType
  name := name!"WriteInputToHome"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64), .byref (.primitive .uint64)]
  returnType := .void }

private def writeInputToHomeContract : MethodContract (Reference × Reference) Unit where
  args pair := [.reference (.address pair.1), .reference (.address pair.2)]
  results _ := []
  pre pair m := ValidCall m [wordView pair.1] [wordView pair.2]
  footprint pair := [(pair.2, 8)]
  post pair initial final _ :=
    read final pair.2 8 1 = .ok (numberBytes (sampleInputVal pair.1 initial + 1#64).toNat 8)

@[cil_code] private def callWriteInputToHomeMethod : CIL.Method := {
  code := [.ldarg 0, .ldloca 0, .call writeInputToHomeRef {}, .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(2, .direct 1)] }

/-- Private-home helper readbacks mentioning `@[cil_input_below]` terms at entered memory are
    transported to caller memory before recording into `LocalSnapshots`, so subsequent `ldloc`
    and `ret` close directly with `rfl`. -/
theorem private_home_helper_readback_transported_into_snapshot
    (caller entered : Memory) (inRef h0 : Reference)
    (valid : ValidCall caller [wordView inRef] [])
    (setup : enterFrame callWriteInputToHomeMethod [.reference (.address inRef)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (hHelper : writeInputToHomeContract.Holds [callWriteInputToHomeMethod, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [callWriteInputToHomeMethod, stubCallee] fuel 0
      [.reference (.address inRef)] caller))
      (fun result => result.2 = [.scalar (.i64 (sampleInputVal inRef caller + 1#64))]) := by
  have _ := valid
  have _ := homes
  have found :
      ([callWriteInputToHomeMethod, stubCallee] : CIL.Program)[0]? =
        some callWriteInputToHomeMethod := rfl
  apply WP.enter rfl
    (ValidCall.checked_args (by
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      exact valid.checked_input (input := wordView inRef) (by simp))) setup
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, hHelper]
  rfl

#print axioms private_home_helper_readback_transported_into_snapshot

/-- A `with` walk transports registered input terms in both the goal and `lastCallPost`, and
    exposes `lastCallPost` as a `have` so `generalize ... at *` succeeds without reverting proof
    terms or timing out. -/
theorem with_walk_transports_goal_and_allows_generalize_at_star
    (caller entered : Memory) (inRef h0 : Reference)
    (valid : ValidCall caller [wordView inRef] [])
    (setup : enterFrame callReadInputMethod [.reference (.address inRef)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (hCallee : readInputContract.Holds [callReadInputMethod, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [callReadInputMethod, stubCallee] fuel 0
      [.reference (.address inRef)] caller))
      (fun result => result.2 = [.scalar (.i64 (sampleInputVal inRef caller + 1#64))]) := by
  have _ := valid
  have _ := homes
  have found :
      ([callReadInputMethod, stubCallee] : CIL.Program)[0]? = some callReadInputMethod := rfl
  apply WP.enter rfl
    (ValidCall.checked_args (by
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      exact valid.checked_input (input := wordView inRef) (by simp))) setup
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, hCallee]
    with called out call
  have hPost : called = entered ∧ out = sampleInputVal inRef caller + 1#64 := lastCallPost
  generalize sampleInputVal inRef caller = v at *
  exact congrArg (fun x => [Value.scalar (.i64 x)]) hPost.2

#print axioms with_walk_transports_goal_and_allows_generalize_at_star

/-- After a first walk composes call 1, `cil_contract_call ... with` immediately updates
    `lastCall`, `lastCallBelow`, `lastCallHomes`, and `lastCallGrown` to call 2; and plain
    `cil_contract_call` clears stale call-1 aliases and refreshes them on the follow-up walk. -/
theorem cil_contract_call_refreshes_lastCall_aliases
    (caller : Memory) (outRef : Reference) (x : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef])
    (hPure : pureAddOneContract.Holds
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] 1)
    (hStore : storeProductContract.Holds
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] 2) :
    WP (Execution (fun fuel => invoke
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] fuel 0
      [.reference (.address outRef), .scalar (.i64 x)] caller))
      (fun result => result.2 = [] ∧
        read result.1 outRef 8 1 = .ok (numberBytes x.toNat 8)) := by
  have found :
      ([kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] : CIL.Program)[0]? =
        some kernelWithPureCallThenStoreProduct := rfl
  obtain ⟨h0, h1, entered, enter⟩ := kernelEntry.checked outRef x caller valid
  -- Walk up to the second call (`hStore` omitted so the walk stops right at `storeProductRef`).
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup, hPure]
  -- `cil_contract_call ... with` refreshes `lastCall*` immediately to the second call without
  -- clearing a caller's own `let` binding that happens to share an alias name.
  let lastCallPost : Nat := 37
  cil_contract_call hStore (outRef, x, x + 1#64) [found] with called2 out2 call2
  have _ : lastCallPost = 37 := rfl
  have _ : CallResult storeProductContract
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] 2
      (outRef, x, x + 1#64) storedLocal_1 called2 out2 := lastCall
  have _ : CompleteWritableHomes storedLocal_1 caller.nextIdentity
      [.word64, .word64] [.bytes .word64 h0, .bytes .word64 h1] := lastCallHomes
  have _ : caller.nextIdentity ≤ storedLocal_1.nextIdentity := lastCallGrown
  cil_contract_steps [found]
  have outOld : outRef.allocation < caller.nextIdentity :=
    valid.wellFormed.access_bound (valid.writable (wideView outRef) (by simp))
  exact ⟨rfl, (frameLeaveBelow.read outRef outOld 8 1).trans call2.post⟩

#print axioms cil_contract_call_refreshes_lastCall_aliases

@[cil_code] private def emptyFrameHelperMethod : CIL.Method := {
  code := [.ldarg 0, .ldarg 1, .add, .ret]
  locals := [], localKinds := [], returnsValue := true }

/-- Entering a non-allocating method normalizes `Frame.locals` to `[]` (never
    `List.map Prod.snd []`), allowing direct syntactic `rw` against lemmas stated with
    `locals := []`. -/
theorem non_allocating_entry_normalizes_empty_frame_locals
    (caller : Memory) (x y : CIL.W64)
    (hStep : ∀ fuel,
      run [emptyFrameHelperMethod] fuel 0 1 [.scalar (.i64 x), .scalar (.i64 y)]
        ⟨caller.nextIdentity, [], [], 0, []⟩ [.scalar (.i64 x)] caller.enterActivation =
      run [emptyFrameHelperMethod] fuel 0 1 [.scalar (.i64 x), .scalar (.i64 y)]
        ⟨caller.nextIdentity, [], [], 0, []⟩ [.scalar (.i64 x)] caller.enterActivation) :
    WP (Execution (fun fuel => invoke [emptyFrameHelperMethod] fuel 0
      [.scalar (.i64 x), .scalar (.i64 y)] caller))
      (fun result => result.2 = [.scalar (.i64 (x + y))]) := by
  have found : ([emptyFrameHelperMethod] : CIL.Program)[0]? = some emptyFrameHelperMethod := rfl
  cil_contract_steps 1 [found]
  -- Syntactic `rw` succeeds ONLY because `locals` is `[]`, not `List.map Prod.snd []`.
  rw [show (∃ fuel result returned,
        run [emptyFrameHelperMethod] fuel 0 1 [.scalar (.i64 x), .scalar (.i64 y)]
          ⟨caller.nextIdentity, [], [], 0, []⟩ [.scalar (.i64 x)] caller.enterActivation =
            .ok (result, returned) ∧
          returned = [.scalar (.i64 (x + y))]) ↔
      (∃ fuel result returned,
        run [emptyFrameHelperMethod] fuel 0 1 [.scalar (.i64 x), .scalar (.i64 y)]
          ⟨caller.nextIdentity, [], [], 0, []⟩ [.scalar (.i64 x)] caller.enterActivation =
            .ok (result, returned) ∧
          returned = [.scalar (.i64 (x + y))]) by
    exact Iff.rfl]
  have _ := hStep
  cil_contract_steps [found]
  rfl

#print axioms non_allocating_entry_normalizes_empty_frame_locals

/-- `cil_normalize_frame` preserves a symbolic `xs ++ []` local list without introducing a
    non-definitional rewrite. -/
theorem cil_normalize_frame_preserves_symbolic_append_nil
    (xs : List LocalSlot) (P : Frame → Prop)
    (h : P ⟨0, xs ++ [], [], 0, []⟩) :
    P ⟨0, xs ++ [], [], 0, []⟩ := by
  cil_normalize_frame
  exact h

#print axioms cil_normalize_frame_preserves_symbolic_append_nil

/-- `cil_transport_inputs` reaches `collectMemoryContext` when preservation is given via
    `Confined []` or inside an `And` conjunction, even when the goal mentions only `entered`. -/
theorem cil_transport_inputs_unpacks_confined_and_conjunction
    (caller entered : Memory) (v : ArgumentView)
    (old : v.reference.allocation < caller.nextIdentity)
    (keepConfined : Confined [] caller entered)
    (keepConj : MemoryBelow caller.nextIdentity caller entered ∧ True)
    (P : CIL.W64 → Prop) (hp : P (v.word caller 0)) :
    (let _ := keepConfined; P (v.word entered 0)) ∧
    (let _ := keepConj; P (v.word entered 0)) := by
  constructor
  · clear keepConj
    have _ := old
    cil_transport_inputs
    exact hp
  · clear keepConfined
    have _ := old
    cil_transport_inputs
    exact hp

#print axioms cil_transport_inputs_unpacks_confined_and_conjunction

/-- `cil_transport_inputs` traverses arguments of outer `@[cil_input_below]` applications in
    reverse postorder so enclosing reads precede any shared inner read (even when the inner read
    also appears standalone in a later conjunct). -/
theorem cil_transport_inputs_rewrites_nested_argument_reads
    (caller entered : Memory) (v : ArgumentView)
    (old : v.reference.allocation < caller.nextIdentity)
    (keep : MemoryBelow caller.nextIdentity caller entered) :
    v.word caller (v.word entered 0).toNat = v.word caller (v.word caller 0).toNat ∧
    v.word entered (v.word entered 0).toNat = v.word caller (v.word caller 0).toNat ∧
    v.word entered 0 = v.word caller 0 := by
  have _ := old
  have _ := keep
  cil_transport_inputs
  exact ⟨rfl, rfl, rfl⟩

#print axioms cil_transport_inputs_rewrites_nested_argument_reads

/-- `cil_transport_inputs` transports `@[cil_input_below]` terms referencing bound variables under
    lambdas, universal quantifiers, and dependent quantifier domains (abstracting the closed reader
    throughout the quantifier so dependent body types stay well-typed). -/
theorem cil_transport_inputs_rewrites_under_lambda_and_forall
    (caller entered : Memory) (v : ArgumentView)
    (old : v.reference.allocation < caller.nextIdentity)
    (keep : MemoryBelow caller.nextIdentity caller entered)
    (bound : (Nat → CIL.W64) → Nat)
    (P : CIL.W64 → Prop) (Q : Nat → Prop)
    (hAll : ∀ i : Nat, P (v.word caller i))
    (hDep : ∀ x : Fin (bound (fun i => v.word caller i)), Q x.val) :
    (fun i : Nat => v.word entered i) = (fun i : Nat => v.word caller i) ∧
    (∀ i : Nat, P (v.word entered i)) ∧
    (∀ x : Fin (bound (fun i => v.word entered i)), Q x.val) := by
  have _ := old
  have _ := keep
  cil_transport_inputs
  exact ⟨rfl, hAll, hDep⟩

#print axioms cil_transport_inputs_rewrites_under_lambda_and_forall

end Tests.ContractDischarge

/-- One-field `CIL.Safety` structure carrying `entryMemory` (non-private so its root namespace is
    `CIL`, exercising the `CIL`-namespace entry-bundle pre-check). -/
structure CIL.Safety.EntryBundleTest (caller entered : CIL.Safety.Memory) : Prop where
  entryMemory : CIL.Safety.EntryMemory caller entered

namespace Tests.ContractDischarge
open CIL.Safety

/-- `cil_transport_inputs` allows `CIL`-namespace entry bundles with an `entryMemory` or `setup`
    field to reach `collectMemoryContext`. -/
theorem cil_transport_inputs_unpacks_cil_entry_bundle
    (caller entered : Memory) (v : ArgumentView)
    (old : v.reference.allocation < caller.nextIdentity)
    (bundle : CIL.Safety.EntryBundleTest caller entered)
    (P : CIL.W64 → Prop) (hp : P (v.word caller 0)) :
    P (v.word entered 0) := by
  have _ := old
  have _ := bundle
  cil_transport_inputs
  exact hp

#print axioms cil_transport_inputs_unpacks_cil_entry_bundle

/-- Elaborates to a depth-22 DAG-shared `Nat.add` expression (23 distinct nodes, 2^22 tree leaves)
    to guard against unmemoized `Expr` traversals in `cil_transport_inputs`. -/
local elab "deepSharedOffset " x:ident : term => open Lean Elab Term in do
  let mut expr ← elabTerm x (some (mkConst ``Nat))
  for _ in [:22] do
    expr ← Meta.mkAppM ``Nat.add #[expr, expr]
  return expr

/-- `cil_transport_inputs` memoizes free-variable occurrence counts per distinct `Expr` node so
    transporting a read with a depth-22 DAG-shared offset completes within default heartbeats. -/
theorem cil_transport_inputs_shared_deep_offset_fast
    (caller entered : Memory) (v : ArgumentView) (n : Nat)
    (old : v.reference.allocation < caller.nextIdentity)
    (keep : MemoryBelow caller.nextIdentity caller entered) :
    v.word entered (deepSharedOffset n) = v.word caller (deepSharedOffset n) := by
  have _ := old
  have _ := keep
  cil_transport_inputs
  rfl

#print axioms cil_transport_inputs_shared_deep_offset_fast

/-! ## Local-store input transport, unified frame-exit shapes, folded return frames, and SIMD -/

/-- Method that stores two `.word64` locals before calling `readInputContract`, exercising
    `lastCallPost` and goal transport from memories reached by local stores (`storedLocal_1`). -/
@[cil_code] private def storeLocalsThenCallReadInput : CIL.Method := {
  code := [
    .ldarg 1, .stloc 0,
    .ldarg 1, .stloc 1,
    .ldarg 0, .call readInputCalleeRef {},
    .ldloc 0, .add, .ret]
  locals := [.i64 0, .i64 0], localKinds := [.word64, .word64], returnsValue := true
  links := [(5, .direct 1)] }

/-- Storing into `.word64` locals before a contract call still exposes `lastCallPost` (with
    `@[cil_input_below]` inputs transported from `storedLocal_1` back to `caller`) and transports
    remaining goal inputs automatically. -/
theorem stloc_before_call_exposes_lastCallPost_and_transports_goal
    (caller entered : Memory) (inRef h0 h1 : Reference) (x : CIL.W64)
    (valid : ValidCall caller [wordView inRef] [])
    (enter : EntryChecked storeLocalsThenCallReadInput
      [.reference (.address inRef), .scalar (.i64 x)]
      ⟨0, [.bytes .word64 h0, .bytes .word64 h1], [h0.allocation, h1.allocation], 0, []⟩
      caller entered [.word64, .word64] [.bytes .word64 h0, .bytes .word64 h1])
    (hCallee : readInputContract.Holds [storeLocalsThenCallReadInput, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [storeLocalsThenCallReadInput, stubCallee] fuel 0
      [.reference (.address inRef), .scalar (.i64 x)] caller))
      (fun result => result.2 = [.scalar (.i64 (sampleInputVal inRef caller + 1#64 + x))]) := by
  have _ := valid
  have found :
      ([storeLocalsThenCallReadInput, stubCallee] : CIL.Program)[0]? =
        some storeLocalsThenCallReadInput := rfl
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup, hCallee]
  have _ : called = storedLocal_1 ∧ output = sampleInputVal inRef caller + 1#64 := lastCallPost
  rfl

#print axioms stloc_before_call_exposes_lastCallPost_and_transports_goal

/-- `cil_transport_inputs` rewrites multiple `@[cil_input_below]` leaves inside a large 256-bit
    multiply-style `numberBytes` postcondition over a local-store memory without `whnf` blowup. -/
theorem cil_transport_inputs_fast_on_large_mul_post
    (caller entered final : Memory) (xRef yRef outRef h0 : Reference)
    (oldX : xRef.allocation < caller.nextIdentity)
    (oldY : yRef.allocation < caller.nextIdentity)
    (keepEntry : MemoryBelow caller.nextIdentity caller entered)
    (hFresh : caller.nextIdentity ≤ h0.allocation)
    (hStore : ∃ storedLocal : Memory,
      write entered h0 (numberBytes 7 8) 1 = .ok storedLocal ∧
      MemoryBelow caller.nextIdentity entered storedLocal ∧
      read final outRef 32 1 = .ok (numberBytes
        (((sampleInputVal xRef storedLocal).toNat * (sampleInputVal yRef storedLocal).toNat +
          (sampleInputVal xRef storedLocal).toNat * (sampleInputVal yRef storedLocal).toNat *
            2 ^ 64 +
          (sampleInputVal xRef storedLocal).toNat * (sampleInputVal yRef storedLocal).toNat *
            2 ^ 128 +
          (sampleInputVal xRef storedLocal).toNat * (sampleInputVal yRef storedLocal).toNat *
            2 ^ 192) % 2 ^ 256) 32)) :
    read final outRef 32 1 = .ok (numberBytes
      (((sampleInputVal xRef caller).toNat * (sampleInputVal yRef caller).toNat +
        (sampleInputVal xRef caller).toNat * (sampleInputVal yRef caller).toNat * 2 ^ 64 +
        (sampleInputVal xRef caller).toNat * (sampleInputVal yRef caller).toNat * 2 ^ 128 +
        (sampleInputVal xRef caller).toNat * (sampleInputVal yRef caller).toNat * 2 ^ 192) %
          2 ^ 256) 32) := by
  obtain ⟨storedLocal, _, keepStore, hRead⟩ := hStore
  have _ := oldX; have _ := oldY; have _ := keepEntry; have _ := hFresh; have _ := keepStore
  revert hRead
  cil_transport_inputs
  exact id

#print axioms cil_transport_inputs_fast_on_large_mul_post

/-- Returning directly after a caller-output `CallResult` exposes `frameLeaveBelow`,
    `frameConfined`, and `frameReadback` without hand framing or `leaveFrame.read` plumbing. -/
theorem call_result_final_memory_exposes_frameConfined_and_frameReadback
    (caller : Memory) (outRef : Reference) (x : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef])
    (hPure : pureAddOneContract.Holds
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] 1)
    (hStore : storeProductContract.Holds
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] 2) :
    WP (Execution (fun fuel => invoke
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] fuel 0
      [.reference (.address outRef), .scalar (.i64 x)] caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 outRef 8 1 = .ok (numberBytes x.toNat 8)) := by
  have found :
      ([kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] : CIL.Program)[0]? =
        some kernelWithPureCallThenStoreProduct := rfl
  obtain ⟨h0, h1, entered, enter⟩ := kernelEntry.checked outRef x caller valid
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup, hPure, hStore]
  exact ⟨frameConfined, rfl, frameReadback⟩

#print axioms call_result_final_memory_exposes_frameConfined_and_frameReadback

/-- Writing a 32-byte caller output in two 16-byte half stores exposes `frameConfined` for the
    whole 32-byte footprint and combined 32-byte `frameReadback`. -/
theorem two_half_stores_expose_frameConfined_and_32byte_frameReadback
    (caller entered m1 m2 : Memory) (outRef h0 : Reference) (lo hi : BitVec 128)
    (valid : ValidCall caller [] [wideView outRef])
    (setup : enterFrame stubCallee [] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (wLow : write entered outRef (numberBytes lo.toNat 16) 1 = .ok m1)
    (wHigh : write m1 { outRef with offset := outRef.offset + 16 }
      (numberBytes hi.toNat 16) 1 = .ok m2) :
    Confined [(outRef, 32)] caller
        (leaveFrame ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ m2) ∧
      read (leaveFrame ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ m2) outRef 32 1 =
        .ok (numberBytes lo.toNat 16 ++ numberBytes hi.toNat 16) := by
  have _ := valid; have _ := setup; have _ := wLow; have _ := wHigh
  run_tac exposeWalkTailNames 0 none none
  exact ⟨frameConfined, frameReadback⟩

#print axioms two_half_stores_expose_frameConfined_and_32byte_frameReadback

/-- An upper-16-byte repair write after an earlier 32-byte output call exposes both 32-byte
    `frameConfined` and tiled 32-byte `frameReadback` via `read_slice_bytes_zero`. -/
theorem upper_half_repair_after_call_exposes_frameConfined_and_frameReadback
    (caller entered m1 m2 : Memory) (outRef h0 : Reference)
    (initialBytes : List (BitVec 8)) (repairHi : BitVec 128)
    (valid : ValidCall caller [] [wideView outRef])
    (setup : enterFrame stubCallee [] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (cWide : Confined [(outRef, 32)] entered m1)
    (rWide : read m1 outRef 32 1 = .ok initialBytes)
    (wf1 : m1.WellFormed)
    (wRepair : write m1 { outRef with offset := outRef.offset + 16 }
      (numberBytes repairHi.toNat 16) 1 = .ok m2) :
    Confined [(outRef, 32)] caller
        (leaveFrame ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ m2) ∧
      read (leaveFrame ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ m2) outRef 32 1 =
        .ok (initialBytes.take 16 ++ numberBytes repairHi.toNat 16) := by
  have _ := valid; have _ := setup; have _ := cWide; have _ := rWide
  have _ := wf1; have _ := wRepair
  run_tac exposeWalkTailNames 0 none none
  exact ⟨frameConfined, frameReadback⟩

#print axioms upper_half_repair_after_call_exposes_frameConfined_and_frameReadback

/-- Method that writes a caller output via `storeProductContract` and then performs a trailing
    local store before returning. -/
@[cil_code] private def storeOutputThenTrailingLocalMethod : CIL.Method := {
  code := [
    .ldarg 0, .ldarg 1, .ldarg 1, .call storeProductRef {},
    .ldarg 1, .stloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := false
  links := [(3, .direct 1)] }

/-- A local store following a caller-output write still exposes `frameConfined` and
    `frameReadback` at return. -/
theorem local_store_after_output_write_exposes_frameConfined_and_frameReadback
    (caller entered : Memory) (outRef h0 : Reference) (x : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef])
    (enter : EntryChecked storeOutputThenTrailingLocalMethod
      [.reference (.address outRef), .scalar (.i64 x)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩
      caller entered [.word64] [.bytes .word64 h0])
    (hStore : storeProductContract.Holds [storeOutputThenTrailingLocalMethod, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [storeOutputThenTrailingLocalMethod, stubCallee] fuel 0
      [.reference (.address outRef), .scalar (.i64 x)] caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 outRef 8 1 = .ok (numberBytes x.toNat 8)) := by
  have _ := valid
  have found :
      ([storeOutputThenTrailingLocalMethod, stubCallee] : CIL.Program)[0]? =
        some storeOutputThenTrailingLocalMethod := rfl
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup, hStore]
  exact ⟨frameConfined, rfl, frameReadback⟩

#print axioms local_store_after_output_write_exposes_frameConfined_and_frameReadback

/-- Plain (non-snapshot) walks entering an allocating frame also expose `frameLeaveBelow`,
    `frameConfined`, and `frameReadback` on return. -/
theorem plain_walk_exposes_frameLeaveBelow_frameConfined_and_frameReadback
    (caller entered : Memory) (outRef h0 : Reference) (x : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef])
    (enter : EntryChecked directStoreProductMethod
      [.reference (.address outRef), .scalar (.i64 x)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩
      caller entered [.word64] [.bytes .word64 h0])
    (hStore : storeProductContract.Holds [directStoreProductMethod, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [directStoreProductMethod, stubCallee] fuel 0
      [.reference (.address outRef), .scalar (.i64 x)] caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 outRef 8 1 = .ok (numberBytes x.toNat 8)) := by
  have _ := valid
  have found :
      ([directStoreProductMethod, stubCallee] : CIL.Program)[0]? =
        some directStoreProductMethod := rfl
  cil_contract_steps [found, enter.setup, hStore]
  exact ⟨frameConfined, rfl, frameReadback⟩

#print axioms plain_walk_exposes_frameLeaveBelow_frameConfined_and_frameReadback

/-- Method with a `.root` local and a `.word64` local: storing the `.root` local expands the
    `bind_entry` frame during stepping before calling `storeProductContract` and returning. -/
@[cil_code] private def rootStoreThenCallStoreMethod : CIL.Method := {
  code := [
    .ldarg 0, .stloc 0,
    .ldloc 0, .ldarg 1, .ldarg 1, .call storeProductRef {},
    .ret]
  locals := [.nullRef, .i64 0], localKinds := [.reference, .word64], returnsValue := false
  links := [(5, .direct 1)] }

bind_entry rootStoreEntry (outRef : Reference) (x : CIL.W64) (caller : Memory)
    (valid : ValidCall caller [] [wideView outRef]) :=
  rootStoreThenCallStoreMethod
  with [.reference (.address outRef), .scalar (.i64 x)] from caller
  allocating valid.wellFormed

private def rootStoreContract : MethodContract (Reference × CIL.W64) Unit where
  args p := [.reference (.address p.1), .scalar (.i64 p.2)]
  results _ := []
  pre p m := ValidCall m [] [wideView p.1]
  footprint p := [(p.1, 32)]
  post p _ final _ := read final p.1 8 1 = .ok (numberBytes p.2.toNat 8)

/-- At `.ret`, an expanded `Frame.mk` whose `owned` matches a folded `bind_entry` frame refolds
    back to the entry frame, and `cil_contract_returns` applies `MethodContract.Holds.returns`
    and unfolds `MethodContract.post` (closing directly from `frameReadback`). -/
theorem ret_refolds_bind_entry_frame_and_contract_returns_closes
    (hStore : storeProductContract.Holds [rootStoreThenCallStoreMethod, stubCallee] 1) :
    rootStoreContract.Holds [rootStoreThenCallStoreMethod, stubCallee] 0 := by
  intro ⟨outRef, x⟩ caller valid
  have found :
      ([rootStoreThenCallStoreMethod, stubCallee] : CIL.Program)[0]? =
        some rootStoreThenCallStoreMethod := rfl
  obtain ⟨h1, entered, enter⟩ := rootStoreEntry.checked outRef x caller valid
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup, hStore]
  -- Confirm the returned `leaveFrame` refolded to `rootStoreEntry.frame`.
  have _ : MemoryBelow caller.nextIdentity called
      (leaveFrame (rootStoreEntry.frame caller h1) called) := frameLeaveBelow
  cil_contract_returns

#print axioms ret_refolds_bind_entry_frame_and_contract_returns_closes

/-- `cil_contract_returns` also unfolds `MethodContract.post` when further rewriting is needed,
    so `rw [frameReadback]` matches `read (leaveFrame (entry.frame ...) ...)` syntactically. -/
theorem cil_contract_returns_unfolds_post_for_rw
    (hStore : storeProductContract.Holds [rootStoreThenCallStoreMethod, stubCallee] 1) :
    (MethodContract.mk (Input := Reference × CIL.W64) (Output := Unit)
      (fun p => [.reference (.address p.1), .scalar (.i64 p.2)])
      (fun _ => [])
      (fun p m => ValidCall m [] [wideView p.1])
      (fun p => [(p.1, 32)])
      (fun p _ final _ =>
        read final p.1 8 1 = .ok (numberBytes (p.2 + 0#64).toNat 8))).Holds
      [rootStoreThenCallStoreMethod, stubCallee] 0 := by
  intro ⟨outRef, x⟩ caller valid
  have found :
      ([rootStoreThenCallStoreMethod, stubCallee] : CIL.Program)[0]? =
        some rootStoreThenCallStoreMethod := rfl
  obtain ⟨h1, entered, enter⟩ := rootStoreEntry.checked outRef x caller valid
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup, hStore]
  cil_contract_returns
  rw [frameReadback]
  simp

#print axioms cil_contract_returns_unfolds_post_for_rw

private def vector128AddRef : CIL.Extraction.MethodRef := {
  owner := vector128UInt64
  name := name!"op_Addition"
  hasThis := false
  genericArity := 0
  parameters := [vector128UInt64, vector128UInt64]
  returnType := vector128UInt64 }

private def vector128SubRef : CIL.Extraction.MethodRef := {
  owner := vector128UInt64
  name := name!"op_Subtraction"
  hasThis := false
  genericArity := 0
  parameters := [vector128UInt64, vector128UInt64]
  returnType := vector128UInt64 }

private def vector128LessThanRef : CIL.Extraction.MethodRef := {
  owner := .atom CIL.Extraction.intrinsicsScope "System.Runtime.Intrinsics.Vector128" .classType
  name := name!"LessThan"
  hasThis := false
  genericArity := 1
  methodArguments := [.primitive .uint64]
  parameters := [vector128UInt64, vector128UInt64]
  returnType := vector128UInt64 }

private def sse2ShiftLeftBytesRef : CIL.Extraction.MethodRef := {
  owner := .atom CIL.Extraction.intrinsicsScope "System.Runtime.Intrinsics.X86.Sse2" .classType
  name := name!"ShiftLeftLogical128BitLane"
  hasThis := false
  genericArity := 0
  parameters := [vector128UInt64, .primitive .byte]
  returnType := vector128UInt64 }

private def unsafeAddUInt64Ref : CIL.Extraction.MethodRef := {
  owner := CIL.Extraction.unsafeOwner
  name := name!"Add"
  hasThis := false
  genericArity := 1
  methodArguments := [.primitive .uint64]
  parameters := [.byref (.primitive .uint64), .primitive .int32]
  returnType := .byref (.primitive .uint64) }

/-- Realistic Vector128 256-bit add-with-carry kernel loading two 16-byte halves per operand,
    combining nested `zip128` + `sseShiftLeftBytes` carry chains across `.vector128` local stores,
    and storing both 16-byte halves into the 32-byte caller output via `stobj`. -/
@[cil_code] private def vector128Add256Kernel : CIL.Method := {
  profile := { sse2 := true }
  environment := Tests.WordFields.wordsEnvironment
  code := [
    -- Load low halves (0..15) and add with intra-vector carry propagation.
    .ldarg 0, .call vector128LoadUnsafeRef {}, .stloc 0,
    .ldarg 1, .call vector128LoadUnsafeRef {}, .stloc 1,
    .ldloc 0, .ldloc 1, .call vector128AddRef {}, .stloc 2,
    .ldloc 2, .ldloc 0, .call vector128LessThanRef {}, .stloc 3,
    .ldloc 2, .ldloc 3, .ldc_i4 8, .call sse2ShiftLeftBytesRef {},
      .call vector128SubRef {}, .stloc 2,
    -- Store low 16 bytes to `out`.
    .ldarg 2, .ldloc 2, .stobj vector128UInt64,
    -- Load high halves (16..31), combine with carry, and store high 16 bytes to `out + 16`.
    .ldarg 0, .ldc_i8 2, .call vector128LoadUnsafeOffsetRef {}, .stloc 0,
    .ldarg 1, .ldc_i8 2, .call vector128LoadUnsafeOffsetRef {}, .stloc 1,
    .ldloc 0, .ldloc 1, .call vector128AddRef {}, .stloc 4,
    .ldloc 4, .ldloc 0, .call vector128LessThanRef {}, .stloc 3,
    .ldloc 4, .ldloc 3, .ldc_i4 8, .call sse2ShiftLeftBytesRef {},
      .call vector128SubRef {}, .stloc 4,
    .ldarg 2, .ldc_i4 2, .call unsafeAddUInt64Ref {}, .ldloc 4, .stobj vector128UInt64,
    .ret]
  locals := [.v128 0, .v128 0, .v128 0, .v128 0, .v128 0]
  localKinds := [.vector128, .vector128, .vector128, .vector128, .vector128]
  returnsValue := false }

/-- Stepping a full Vector128 256-bit carry-propagating kernel with 5 `.vector128` local homes,
    nested `zip128` / `sseShiftLeftBytes` expressions, and two 16-byte `stobj` output stores
    completes within default 200,000 heartbeats and exposes 32-byte `frameConfined` and
    `frameReadback`. -/
theorem vector128_256bit_carry_kernel_steps_within_default_heartbeats
    (caller entered : Memory) (xRef yRef outRef h0 h1 h2 h3 h4 : Reference)
    (valid : ValidCall caller [wideView xRef, wideView yRef] [wideView outRef])
    (enter : EntryChecked vector128Add256Kernel
      [.reference (.address xRef), .reference (.address yRef), .reference (.address outRef)]
      ⟨0, [.bytes .vector128 h0, .bytes .vector128 h1, .bytes .vector128 h2,
           .bytes .vector128 h3, .bytes .vector128 h4],
       [h0.allocation, h1.allocation, h2.allocation, h3.allocation, h4.allocation], 0, []⟩
      caller entered
      [.vector128, .vector128, .vector128, .vector128, .vector128]
      [.bytes .vector128 h0, .bytes .vector128 h1, .bytes .vector128 h2,
       .bytes .vector128 h3, .bytes .vector128 h4]) :
    WP (Execution (fun fuel => invoke [vector128Add256Kernel] fuel 0
      [.reference (.address xRef), .reference (.address yRef), .reference (.address outRef)]
      caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        ∃ bs, read result.1 outRef 32 1 = .ok bs) := by
  have _ := valid
  have found : ([vector128Add256Kernel] : CIL.Program)[0]? = some vector128Add256Kernel := rfl
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup]
  exact ⟨frameConfined, rfl, _, frameReadback⟩

#print axioms vector128_256bit_carry_kernel_steps_within_default_heartbeats

/-- Mutual `MemoryBelow` preservation in both directions breaks rewrite cycles before traversal
    and transports both reads to one memory so `cil_transport_inputs; rfl` closes. -/
theorem cil_transport_inputs_breaks_mutual_memory_cycle
    (a b : Memory) (v : ArgumentView)
    (boundA : v.reference.allocation < a.nextIdentity)
    (boundB : v.reference.allocation < b.nextIdentity)
    (ab : MemoryBelow a.nextIdentity a b)
    (ba : MemoryBelow b.nextIdentity b a) :
    v.word a 0 = v.word b 0 := by
  have _ := boundA; have _ := boundB; have _ := ab; have _ := ba
  cil_transport_inputs
  rfl

#print axioms cil_transport_inputs_breaks_mutual_memory_cycle

/-- Rewriting the consequent of a non-dependent implication binds `q` outside the implication
    premise (`True → P (v.word entered 0)`). -/
theorem cil_transport_inputs_rewrites_arrow_consequent
    (caller entered : Memory) (v : ArgumentView) (P : CIL.W64 → Prop)
    (bound : v.reference.allocation < caller.nextIdentity)
    (kept : MemoryBelow caller.nextIdentity caller entered)
    (h : True → P (v.word caller 0)) :
    True → P (v.word entered 0) := by
  have _ := bound; have _ := kept
  cil_transport_inputs
  exact h

#print axioms cil_transport_inputs_rewrites_arrow_consequent

/-- Rewriting both sides of a non-dependent implication transports both premise and consequent. -/
theorem cil_transport_inputs_rewrites_arrow_both_sides
    (caller entered : Memory) (v : ArgumentView) (P Q : CIL.W64 → Prop)
    (bound : v.reference.allocation < caller.nextIdentity)
    (kept : MemoryBelow caller.nextIdentity caller entered)
    (h : Q (v.word caller 0) → P (v.word caller 0)) :
    Q (v.word entered 0) → P (v.word entered 0) := by
  have _ := bound; have _ := kept
  cil_transport_inputs
  exact h

#print axioms cil_transport_inputs_rewrites_arrow_both_sides

/-- Rewriting a closed read appearing in a dependent quantifier domain (`Fin (v.word ...).toNat`)
    abstracts the read across the entire quantifier via `congrArg`. -/
theorem cil_transport_inputs_rewrites_dependent_fin_quantifier
    (caller entered : Memory) (v : ArgumentView) (P : Nat → Prop)
    (bound : v.reference.allocation < caller.nextIdentity)
    (kept : MemoryBelow caller.nextIdentity caller entered)
    (h : ∀ i : Fin (v.word caller 0).toNat, P i.val) :
    ∀ i : Fin (v.word entered 0).toNat, P i.val := by
  have _ := bound; have _ := kept
  cil_transport_inputs
  exact h

#print axioms cil_transport_inputs_rewrites_dependent_fin_quantifier

/-- Mutual `MemoryBelow` preservation breaks cycles deterministically by declaration order so
    swapped goals and repeated `cil_transport_inputs` calls both converge to the earlier memory. -/
theorem cil_transport_inputs_mutual_cycle_prefers_earlier_decl
    (a b : Memory) (v : ArgumentView) (P : CIL.W64 → CIL.W64 → Prop)
    (boundA : v.reference.allocation < a.nextIdentity)
    (boundB : v.reference.allocation < b.nextIdentity)
    (ab : MemoryBelow a.nextIdentity a b)
    (ba : MemoryBelow b.nextIdentity b a)
    (h : P (v.word a 0) (v.word a 0)) :
    P (v.word a 0) (v.word b 0) ∧ P (v.word b 0) (v.word a 0) := by
  have _ := boundA; have _ := boundB; have _ := ab; have _ := ba
  refine ⟨?_, ?_⟩
  · cil_transport_inputs
    cil_transport_inputs
    exact h
  · cil_transport_inputs
    cil_transport_inputs
    exact h

#print axioms cil_transport_inputs_mutual_cycle_prefers_earlier_decl

/-- Rewriting a read in a dependent application (`P : (n : Nat) → Fin (n + 1) → Prop`) abstracts
    the read across the full expression when structural child rewriting leaves it behind. -/
theorem cil_transport_inputs_rewrites_dependent_app_index
    (a b : Memory) (v : ArgumentView)
    (P : (n : Nat) → Fin (n + 1) → Prop)
    (bound : v.reference.allocation < a.nextIdentity)
    (kept : MemoryBelow a.nextIdentity a b)
    (h : P (v.word a 0).toNat 0) :
    P (v.word b 0).toNat 0 := by
  have _ := bound; have _ := kept
  cil_transport_inputs
  exact h

#print axioms cil_transport_inputs_rewrites_dependent_app_index

/-- `cil_unfold_contracts` leaves `MethodContract.pre` hypotheses folded when `invoke` appears
    only in a `run` goal's postcondition, and unfolds them when `invoke` is the active execution. -/
theorem cil_unfold_contracts_checks_active_execution_for_pre_hyps
    (caller : Memory) (outRef : Reference) (x : CIL.W64)
    (hPre : rootStoreContract.pre (outRef, x) caller)
    (hRun : WP (Execution (fun fuel => run [rootStoreThenCallStoreMethod, stubCallee] fuel 0 0
      [.reference (.address outRef), .scalar (.i64 x)] ⟨0, [], [], 0, []⟩ [] caller))
      (fun _ => WP (Execution (fun fuel => invoke [rootStoreThenCallStoreMethod, stubCallee] fuel 0
        [.reference (.address outRef), .scalar (.i64 x)] caller)) (fun _ => True)))
    (hInvoke : WP (Execution (fun fuel => invoke [rootStoreThenCallStoreMethod, stubCallee] fuel 0
      [.reference (.address outRef), .scalar (.i64 x)] caller)) (fun _ => True)) :
    WP (Execution (fun fuel => run [rootStoreThenCallStoreMethod, stubCallee] fuel 0 0
      [.reference (.address outRef), .scalar (.i64 x)] ⟨0, [], [], 0, []⟩ [] caller))
      (fun _ => WP (Execution (fun fuel => invoke [rootStoreThenCallStoreMethod, stubCallee] fuel 0
        [.reference (.address outRef), .scalar (.i64 x)] caller)) (fun _ => True)) ∧
    WP (Execution (fun fuel => invoke [rootStoreThenCallStoreMethod, stubCallee] fuel 0
      [.reference (.address outRef), .scalar (.i64 x)] caller)) (fun _ => True) := by
  refine ⟨?_, ?_⟩
  · cil_unfold_contracts
    run_tac Lean.Elab.Tactic.withMainContext do
      let some d := (← Lean.getLCtx).findFromUserName? `hPre
        | throwError "missing hPre"
      let ty := (← Lean.instantiateMVars d.type).consumeMData
      unless ty.isAppOf `CIL.Safety.MethodContract.pre do
        throwError "expected hPre to stay folded on a run goal, got {ty}"
    exact hRun
  · cil_unfold_contracts
    run_tac Lean.Elab.Tactic.withMainContext do
      let some d := (← Lean.getLCtx).findFromUserName? `hPre
        | throwError "missing hPre"
      let ty := (← Lean.instantiateMVars d.type).consumeMData
      unless ty.isAppOf `CIL.Safety.ValidCall do
        throwError "expected hPre to unfold to ValidCall on an invoke goal, got {ty}"
    have _ := hPre
    exact hInvoke

#print axioms cil_unfold_contracts_checks_active_execution_for_pre_hyps

open Lean Elab Tactic Meta in
/-- Scanning a shared arithmetic expression completes within the regression time budget. -/
theorem exposeWalkTailNames_scans_shared_dag_linearly
    (P : Nat → Prop) (n : Nat) (h : P n) : P n := by
  run_tac
    let mut term ← getFVarFromUserName `n
    for _ in [:23] do
      term := mkApp2 (mkConst ``Nat.add) term term
    let goal ← mkFreshExprSyntheticOpaqueMVar (mkApp (← getFVarFromUserName `P) term)
    let firstLocal := (← getLCtx).numIndices
    let start ← IO.monoMsNow
    let _ ← Tactic.run goal.mvarId! (exposeWalkTailNames firstLocal none none)
    let elapsed := (← IO.monoMsNow) - start
    if elapsed > 2000 then throwError "shared DAG scan took {elapsed} ms"
  exact h

#print axioms exposeWalkTailNames_scans_shared_dag_linearly

/-- `cil_cheap_assumption` keeps `step` and `modelStep` eligible for definitional unification in
    both orientations on a Vector128 `stobj`. -/
theorem cil_cheap_assumption_unifies_step_and_modelStep_vector128
    (memory after : Memory) (target : Reference) (bits : BitVec 128)
    (frame : Frame) (pc : Nat) (args : List Value)
    (hModel : modelStep (some (.memory .store128)) vector128Add256Kernel pc frame
      [.scalar (.v128 bits), .reference (.address target)] memory =
      .ok (.next (pc + 1) [] frame after)) :
    step vector128Add256Kernel (.stobj vector128UInt64) pc args frame
      [.scalar (.v128 bits), .reference (.address target)] memory =
      .ok (.next (pc + 1) [] frame after) := by
  have _ := hModel
  cil_cheap_assumption

#print axioms cil_cheap_assumption_unifies_step_and_modelStep_vector128

/-- `cil_contract_returns` focuses on the current goal and leaves sibling `PUnit.{2}` goals
    untouched. -/
def cil_contract_returns_focuses_without_assigning_sibling_punit
    (hStore : storeProductContract.Holds [rootStoreThenCallStoreMethod, stubCallee] 1)
    (outRef : Reference) (x : CIL.W64) (caller : Memory)
    (valid : ValidCall caller [] [wideView outRef]) :
    PProd
      (WP (Execution (fun fuel => invoke [rootStoreThenCallStoreMethod, stubCallee] fuel 0
        [.reference (.address outRef), .scalar (.i64 x)] caller))
        (fun result =>
          Confined [(outRef, 32)] caller result.1 ∧
          rootStoreContract.Returns (outRef, x) caller result.1 result.2))
      PUnit.{2} := by
  refine ⟨?_, ?_⟩
  have found :
      ([rootStoreThenCallStoreMethod, stubCallee] : CIL.Program)[0]? =
        some rootStoreThenCallStoreMethod := rfl
  obtain ⟨h1, entered, enter⟩ := rootStoreEntry.checked outRef x caller valid
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup, hStore]
  cil_contract_returns
  exact PUnit.unit

#print axioms cil_contract_returns_focuses_without_assigning_sibling_punit

/-- Five adjacent one-byte reads (four splits) assemble into a five-byte `frameReadback` alongside
    `frameConfined`. -/
theorem five_adjacent_byte_reads_expose_frameConfined_and_frameReadback
    (caller entered finalMem : Memory) (outRef h0 : Reference)
    (b0 b1 b2 b3 b4 : BitVec 8)
    (valid : ValidCall caller [] [⟨outRef, 5⟩])
    (setup : enterFrame stubCallee [] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (confined : Confined [(outRef, 5)] entered finalMem)
    (wf : finalMem.WellFormed)
    (r0 : read finalMem outRef 1 1 = .ok [b0])
    (r1 : read finalMem { outRef with offset := outRef.offset + 1 } 1 1 = .ok [b1])
    (r2 : read finalMem { outRef with offset := outRef.offset + 2 } 1 1 = .ok [b2])
    (r3 : read finalMem { outRef with offset := outRef.offset + 3 } 1 1 = .ok [b3])
    (r4 : read finalMem { outRef with offset := outRef.offset + 4 } 1 1 = .ok [b4]) :
    Confined [(outRef, 5)] caller
        (leaveFrame ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ finalMem) ∧
      read (leaveFrame ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ finalMem) outRef 5 1 =
        .ok ([b0] ++ ([b1] ++ ([b2] ++ ([b3] ++ [b4])))) := by
  have _ := valid; have _ := setup; have _ := confined; have _ := wf
  have _ := r0; have _ := r1; have _ := r2; have _ := r3; have _ := r4
  run_tac exposeWalkTailNames 0 none none
  exact ⟨frameConfined, frameReadback⟩

#print axioms five_adjacent_byte_reads_expose_frameConfined_and_frameReadback

/-- Without a confinement path from `caller`, the fallback `frameReadback` still splits five
    adjacent one-byte reads into a five-byte readback. -/
theorem five_adjacent_byte_reads_fallback_exposes_frameReadback
    (caller entered finalMem : Memory) (outRef h0 : Reference)
    (b0 b1 b2 b3 b4 : BitVec 8)
    (valid : ValidCall caller [] [⟨outRef, 5⟩])
    (setup : enterFrame stubCallee [] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (wf : finalMem.WellFormed)
    (r0 : read finalMem outRef 1 1 = .ok [b0])
    (r1 : read finalMem { outRef with offset := outRef.offset + 1 } 1 1 = .ok [b1])
    (r2 : read finalMem { outRef with offset := outRef.offset + 2 } 1 1 = .ok [b2])
    (r3 : read finalMem { outRef with offset := outRef.offset + 3 } 1 1 = .ok [b3])
    (r4 : read finalMem { outRef with offset := outRef.offset + 4 } 1 1 = .ok [b4]) :
    False ∨
      read (leaveFrame ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ finalMem) outRef 5 1 =
        .ok ([b0] ++ ([b1] ++ ([b2] ++ ([b3] ++ [b4])))) := by
  have _ := valid; have _ := setup; have _ := wf
  have _ := r0; have _ := r1; have _ := r2; have _ := r3; have _ := r4
  run_tac exposeWalkTailNames 0 none none
  exact Or.inr frameReadback

#print axioms five_adjacent_byte_reads_fallback_exposes_frameReadback

/-- Method with a local store followed by 32-byte `initobj` on caller output. -/
@[cil_code] private def storeLocalThenInitobj32Method : CIL.Method := {
  environment := Tests.WordFields.wordsEnvironment
  code := [
    .ldarg 1, .stloc 0,
    .ldarg 0, .initobj (.aggregate "T::Words" 0),
    .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := false }

/-- `initobj` writing `List.replicate 32 0` after snapshot local stores exposes `frameConfined`
    and concrete-width-32 `frameReadback`, closing directly via `cil_contract_returns`. -/
theorem initobj_after_snapshot_store_exposes_frameConfined_and_frameReadback
    (caller entered : Memory) (outRef h0 : Reference) (x : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef])
    (enter : EntryChecked storeLocalThenInitobj32Method
      [.reference (.address outRef), .scalar (.i64 x)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ caller entered
      [.word64] [.bytes .word64 h0]) :
    WP (Execution (fun fuel => invoke [storeLocalThenInitobj32Method] fuel 0
      [.reference (.address outRef), .scalar (.i64 x)] caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 outRef 32 1 = .ok (List.replicate 32 0#8)) := by
  have _ := valid
  have found : ([storeLocalThenInitobj32Method] : CIL.Program)[0]? =
      some storeLocalThenInitobj32Method := rfl
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup]
  cil_contract_returns

#print axioms initobj_after_snapshot_store_exposes_frameConfined_and_frameReadback

/-- Frameless forwarding wrapper calling `storeProductContract` directly with no local frame. -/
@[cil_code] private def framelessForwardStoreMethod : CIL.Method := {
  code := [.ldarg 0, .ldarg 1, .ldarg 2, .call storeProductRef {}, .ret]
  locals := [], localKinds := [], returnsValue := false
  links := [(3, .direct 1)] }

/-- A frameless method forwarding to a helper contract exposes `frameConfined` and
    `frameReadback` without any `leaveFrame`, closing directly via `cil_contract_returns`. -/
theorem frameless_call_forwarding_exposes_frameConfined_and_frameReadback
    (caller : Memory) (outRef : Reference) (x y : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef])
    (hStore : storeProductContract.Holds [framelessForwardStoreMethod, stubCallee] 1) :
    WP (Execution (fun fuel => invoke [framelessForwardStoreMethod, stubCallee] fuel 0
      [.reference (.address outRef), .scalar (.i64 x), .scalar (.i64 y)] caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 outRef 8 1 = .ok (numberBytes x.toNat 8)) := by
  have _ := valid
  cil_contract_steps [hStore]
  cil_contract_returns

#print axioms frameless_call_forwarding_exposes_frameConfined_and_frameReadback

/-- A frameless symbolic lane write at offset `index * 8` (for `index < 4`) exposes
    `frameConfined` over the enclosing 32-byte range via `Confined.write_element`. -/
theorem frameless_symbolic_lane_write_exposes_frameConfined
    (caller after : Memory) (outRef : Reference) (index : Nat) (word : CIL.W64)
    (within : index < 4)
    (written : write caller { outRef with offset := outRef.offset + index * 8 }
      (numberBytes word.toNat 8) 1 = .ok after) :
    Confined [(outRef, 32)] caller after ∧ True := by
  have _ := within; have _ := written
  run_tac do
    let callerE ← Lean.Meta.getFVarFromUserName `caller
    let afterE ← Lean.Meta.getFVarFromUserName `after
    exposeWalkTailNames 0 (some callerE) (some afterE)
  exact ⟨frameConfined, trivial⟩

#print axioms frameless_symbolic_lane_write_exposes_frameConfined

/-- A frameless `Reference.element` write at symbolic lane `index < count` exposes `frameConfined`
    over `[(outRef, 8 * count)]` via `Confined.write_element`. -/
theorem frameless_reference_element_write_exposes_frameConfined
    (caller after : Memory) (outRef : Reference) (index count : Nat) (word : CIL.W64)
    (within : index < count)
    (written : write caller (outRef.element 8 index) (numberBytes word.toNat 8) 1 = .ok after) :
    Confined [(outRef, 8 * count)] caller after ∧ True := by
  have _ := within; have _ := written
  run_tac do
    let callerE ← Lean.Meta.getFVarFromUserName `caller
    let afterE ← Lean.Meta.getFVarFromUserName `after
    exposeWalkTailNames 0 (some callerE) (some afterE)
  exact ⟨frameConfined, trivial⟩

#print axioms frameless_reference_element_write_exposes_frameConfined

/-- Method writing two distinct 8-byte caller outputs via `stind .i8`. -/
@[cil_code] private def twoOutputStoreMethod : CIL.Method := {
  code := [
    .ldarg 0, .ldarg 2, .stind .i8,
    .ldarg 1, .ldarg 3, .stind .i8,
    .ret]
  locals := [], localKinds := [], returnsValue := false }

/-- Multi-output contracts with `List.Pairwise (· ≠ ·)` distinctness expose numbered
    `frameReadback` / `frameReadback_1` aliases in footprint order (even when postcondition read
    conjuncts appear in reverse order) and close in one `cil_contract_returns`. -/
theorem multi_output_pairwise_exposes_numbered_frameReadbacks_and_closes
    (caller : Memory) (out0 out1 : Reference) (x y : CIL.W64)
    (valid : ValidCall caller [] [wordView out0, wordView out1])
    (distinct : List.Pairwise (· ≠ ·) [out0.allocation, out1.allocation]) :
    WP (Execution (fun fuel => invoke [twoOutputStoreMethod] fuel 0
      [.reference (.address out0), .reference (.address out1),
       .scalar (.i64 x), .scalar (.i64 y)] caller))
      (fun result =>
        Confined [(out0, 8), (out1, 8)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 out1 8 1 = .ok (numberBytes y.toNat 8) ∧
        read result.1 out0 8 1 = .ok (numberBytes x.toNat 8)) := by
  have _ := valid; have _ := distinct
  cil_contract_steps []
  have _ : read _ out0 8 1 = .ok (numberBytes x.toNat 8) := frameReadback
  have _ : read _ out1 8 1 = .ok (numberBytes y.toNat 8) := frameReadback_1
  cil_contract_returns

#print axioms multi_output_pairwise_exposes_numbered_frameReadbacks_and_closes

/-- Allocating method writing two distinct 8-byte caller outputs via a local slot. -/
@[cil_code] private def framedTwoOutputStoreMethod : CIL.Method := {
  code := [
    .ldarg 2, .stloc 0,
    .ldarg 0, .ldloc 0, .stind .i8,
    .ldarg 1, .ldarg 3, .stind .i8,
    .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := false }

/-- Framed multi-output walks (`leaveFrame`) also number `frameReadback` and `frameReadback_1` in
    footprint order even when the postcondition lists reads in reverse order. -/
theorem framed_multi_output_numbers_frameReadbacks_in_footprint_order
    (caller entered : Memory) (out0 out1 h0 : Reference) (x y : CIL.W64)
    (valid : ValidCall caller [] [wordView out0, wordView out1])
    (distinct : List.Pairwise (· ≠ ·) [out0.allocation, out1.allocation])
    (enter : EntryChecked framedTwoOutputStoreMethod
      [.reference (.address out0), .reference (.address out1),
       .scalar (.i64 x), .scalar (.i64 y)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩
      caller entered [.word64] [.bytes .word64 h0]) :
    WP (Execution (fun fuel => invoke [framedTwoOutputStoreMethod] fuel 0
      [.reference (.address out0), .reference (.address out1),
       .scalar (.i64 x), .scalar (.i64 y)] caller))
      (fun result =>
        Confined [(out0, 8), (out1, 8)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 out1 8 1 = .ok (numberBytes y.toNat 8) ∧
        read result.1 out0 8 1 = .ok (numberBytes x.toNat 8)) := by
  have _ := valid; have _ := distinct
  have found : ([framedTwoOutputStoreMethod] : CIL.Program)[0]? =
      some framedTwoOutputStoreMethod := rfl
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup]
  have _ := frameLeaveBelow
  have _ : read _ out0 8 1 = .ok (numberBytes x.toNat 8) := frameReadback
  have _ : read _ out1 8 1 = .ok (numberBytes y.toNat 8) := frameReadback_1
  cil_contract_returns

#print axioms framed_multi_output_numbers_frameReadbacks_in_footprint_order

/-- Consumer-style by-value aggregate encoding wrapper. -/
private def consumerValueEncoding (v : BitVec 256) : CIL.Value :=
  .aggregate (numberBytes v.toNat 32)

/-- Allocating method taking a by-value aggregate argument and returning it unchanged. -/
@[cil_code] private def byValueIdentityMethod : CIL.Method := {
  code := [.ldarg 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

/-- By-value aggregate wrappers (`consumerValueEncoding`) enter an allocating frame directly via
    `cil_contract_steps (snapshots := ..)` without hand `WP.enter`, and `cil_contract_returns`
    closes reflexive value postconditions automatically. -/
theorem snapshot_walk_enters_by_value_aggregate_and_closes_reflexive_post
    (caller : Memory) (v : BitVec 256)
    (formed : caller.WellFormed) :
    WP (Execution (fun fuel => invoke [byValueIdentityMethod] fuel 0
      [.scalar (consumerValueEncoding v)] caller))
      (fun result =>
        Confined [] caller result.1 ∧
        result.2 = [.scalar (consumerValueEncoding v)]) := by
  have _ := formed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  cil_contract_returns

#print axioms snapshot_walk_enters_by_value_aggregate_and_closes_reflexive_post

/-- Literal 26-local `k44`-shaped multiply/accumulate body with repeated `ldloc`/`stloc`,
    `ldloca`, and `addCarryRef` helper calls writing private homes followed by `storeProductRef`. -/
@[cil_code] private def k44ShapedMethod : CIL.Method := {
  code := [
    .ldarg 1, .ldc_i8 0, .add, .stloc 0,   .ldarg 1, .ldc_i8 1, .add, .stloc 1,
    .ldarg 1, .ldc_i8 2, .add, .stloc 2,   .ldarg 1, .ldc_i8 3, .add, .stloc 3,
    .ldarg 1, .ldc_i8 4, .add, .stloc 4,   .ldarg 1, .ldc_i8 5, .add, .stloc 5,
    .ldarg 1, .ldc_i8 6, .add, .stloc 6,   .ldarg 1, .ldc_i8 7, .add, .stloc 7,
    .ldarg 1, .ldc_i8 8, .add, .stloc 8,   .ldarg 1, .ldc_i8 9, .add, .stloc 9,
    .ldarg 1, .ldc_i8 10, .add, .stloc 10, .ldarg 1, .ldc_i8 11, .add, .stloc 11,
    .ldarg 1, .ldc_i8 12, .add, .stloc 12, .ldarg 1, .ldc_i8 13, .add, .stloc 13,
    .ldarg 1, .ldc_i8 14, .add, .stloc 14, .ldarg 1, .ldc_i8 15, .add, .stloc 15,
    .ldarg 1, .ldc_i8 16, .add, .stloc 16, .ldarg 1, .ldc_i8 17, .add, .stloc 17,
    .ldarg 1, .ldc_i8 18, .add, .stloc 18, .ldarg 1, .ldc_i8 19, .add, .stloc 19,
    .ldarg 1, .ldc_i8 20, .add, .stloc 20, .ldarg 1, .ldc_i8 21, .add, .stloc 21,
    .ldarg 1, .ldc_i8 22, .add, .stloc 22, .ldarg 1, .ldc_i8 23, .add, .stloc 23,
    .ldarg 1, .ldc_i8 24, .add, .stloc 24, .ldarg 1, .ldc_i8 25, .add, .stloc 25,
    .ldloc 0, .ldloc 1, .ldloca 12, .call addCarryRef {}, .stloc 2,
    .ldloc 1, .ldloc 2, .ldloca 13, .call addCarryRef {}, .stloc 3,
    .ldloc 2, .ldloc 3, .ldloca 14, .call addCarryRef {}, .stloc 4,
    .ldloc 3, .ldloc 4, .ldloca 15, .call addCarryRef {}, .stloc 5,
    .ldloc 4, .ldloc 5, .ldloca 16, .call addCarryRef {}, .stloc 6,
    .ldloc 5, .ldloc 6, .ldloca 17, .call addCarryRef {}, .stloc 7,
    .ldloc 6, .ldloc 7, .ldloca 18, .call addCarryRef {}, .stloc 8,
    .ldloc 7, .ldloc 8, .ldloca 19, .call addCarryRef {}, .stloc 9,
    .ldloc 8, .ldloc 9, .ldloca 20, .call addCarryRef {}, .stloc 10,
    .ldloc 9, .ldloc 10, .ldloca 21, .call addCarryRef {}, .stloc 11,
    .ldloc 10, .ldloc 11, .ldloca 22, .call addCarryRef {}, .stloc 12,
    .ldloc 11, .ldloc 12, .ldloca 23, .call addCarryRef {}, .stloc 13,
    .ldarg 0, .ldloc 0, .ldloc 13, .call storeProductRef {}, .ret]
  locals := List.replicate 26 (.i64 0)
  localKinds := List.replicate 26 .word64
  links := [
    (107, .direct 1), (112, .direct 1), (117, .direct 1), (122, .direct 1),
    (127, .direct 1), (132, .direct 1), (137, .direct 1), (142, .direct 1),
    (147, .direct 1), (152, .direct 1), (157, .direct 1), (162, .direct 1),
    (167, .direct 2)]
  returnsValue := false }

private abbrev k44Slots (h : Fin 26 → Reference) : List LocalSlot :=
  [.bytes .word64 (h 0), .bytes .word64 (h 1), .bytes .word64 (h 2), .bytes .word64 (h 3),
   .bytes .word64 (h 4), .bytes .word64 (h 5), .bytes .word64 (h 6), .bytes .word64 (h 7),
   .bytes .word64 (h 8), .bytes .word64 (h 9), .bytes .word64 (h 10), .bytes .word64 (h 11),
   .bytes .word64 (h 12), .bytes .word64 (h 13), .bytes .word64 (h 14), .bytes .word64 (h 15),
   .bytes .word64 (h 16), .bytes .word64 (h 17), .bytes .word64 (h 18), .bytes .word64 (h 19),
   .bytes .word64 (h 20), .bytes .word64 (h 21), .bytes .word64 (h 22), .bytes .word64 (h 23),
   .bytes .word64 (h 24), .bytes .word64 (h 25)]

private abbrev k44Owned (h : Fin 26 → Reference) : List Nat :=
  [(h 0).allocation, (h 1).allocation, (h 2).allocation, (h 3).allocation,
   (h 4).allocation, (h 5).allocation, (h 6).allocation, (h 7).allocation,
   (h 8).allocation, (h 9).allocation, (h 10).allocation, (h 11).allocation,
   (h 12).allocation, (h 13).allocation, (h 14).allocation, (h 15).allocation,
   (h 16).allocation, (h 17).allocation, (h 18).allocation, (h 19).allocation,
   (h 20).allocation, (h 21).allocation, (h 22).allocation, (h 23).allocation,
   (h 24).allocation, (h 25).allocation]

/-- The entry index has the same transparency as a `bind_method` definition. -/
@[cil_code] private def k44WalkIndex : Nat := 0

set_option maxHeartbeats 200000 in
/-- A 26-local walk at a named index with 12 `ref`-local helper calls and a final caller output
    call completes within the default heartbeat limit with linear context size. -/
theorem k44_shaped_26_local_multiply_walk_within_default_heartbeats
    (caller entered : Memory) (outRef : Reference) (h : Fin 26 → Reference) (x : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef])
    (enter : EntryChecked k44ShapedMethod
      [.reference (.address outRef), .scalar (.i64 x)]
      ⟨0, k44Slots h, k44Owned h, 0, []⟩ caller entered
      (List.replicate 26 .word64) (k44Slots h))
    (hAddCarry : addCarryContract.Holds [k44ShapedMethod, stubCallee, stubCallee] 1)
    (hStore : storeProductContract.Holds [k44ShapedMethod, stubCallee, stubCallee] 2) :
    WP (Execution (fun fuel => invoke [k44ShapedMethod, stubCallee, stubCallee] fuel k44WalkIndex
      [.reference (.address outRef), .scalar (.i64 x)] caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 outRef 8 1 = .ok (numberBytes (x + 0#64).toNat 8)) := by
  have _ := valid
  have found : ([k44ShapedMethod, stubCallee, stubCallee] : CIL.Program)[k44WalkIndex]? =
      some k44ShapedMethod := rfl
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _)
    [found, enter.setup, hAddCarry, hStore]
  run_tac do
    let lctx ← Lean.getLCtx
    if lctx.numIndices > 450 then
      throwError "expected O(N) context size on 26-local walk, got {lctx.numIndices} declarations"
  cil_contract_returns

#print axioms k44_shaped_26_local_multiply_walk_within_default_heartbeats

private def vector128AllBitsSetRef : CIL.Extraction.MethodRef := {
  owner := vector128UInt64
  name := name!"get_AllBitsSet"
  hasThis := false
  genericArity := 0
  parameters := []
  returnType := vector128UInt64 }

/-- ARM-style Vector128 add kernel using `Vector128.AllBitsSet` (`intrinsic_ones128`),
    `Vector128.Add`, and two 16-byte half-stores into a 32-byte caller output. -/
@[cil_code] private def armVector128AddMethod : CIL.Method := {
  profile := { advSimd := true }
  environment := Tests.WordFields.wordsEnvironment
  code := [
    .ldarg 0, .call vector128LoadUnsafeRef {}, .stloc 0,
    .ldarg 1, .call vector128LoadUnsafeRef {}, .stloc 1,
    .call vector128AllBitsSetRef {}, .stloc 2,
    .ldloc 0, .ldloc 1, .call vector128AddRef {}, .ldloc 2, .call vector128AddRef {}, .stloc 3,
    .ldarg 2, .ldloc 3, .stobj vector128UInt64,
    .ldarg 0, .ldc_i8 2, .call vector128LoadUnsafeOffsetRef {}, .stloc 0,
    .ldarg 1, .ldc_i8 2, .call vector128LoadUnsafeOffsetRef {}, .stloc 1,
    .ldloc 0, .ldloc 1, .call vector128AddRef {}, .stloc 3,
    .ldarg 2, .ldc_i4 2, .call unsafeAddUInt64Ref {}, .ldloc 3, .stobj vector128UInt64,
    .ret]
  locals := List.replicate 4 (.v128 0)
  localKinds := List.replicate 4 .vector128
  returnsValue := false }

set_option maxHeartbeats 150000 in
/-- ARM Vector128 kernel using `Vector128.AllBitsSet` (`intrinsic_ones128`) and half-stores
    steps cleanly under 150,000 heartbeats and exposes 32-byte `frameConfined`/`frameReadback`. -/
theorem arm_vector128_allBitsSet_add_walk_within_budget
    (caller entered : Memory) (xRef yRef outRef h0 h1 h2 h3 : Reference)
    (valid : ValidCall caller [wideView xRef, wideView yRef] [wideView outRef])
    (enter : EntryChecked armVector128AddMethod
      [.reference (.address xRef), .reference (.address yRef), .reference (.address outRef)]
      ⟨0, [.bytes .vector128 h0, .bytes .vector128 h1, .bytes .vector128 h2,
           .bytes .vector128 h3],
       [h0.allocation, h1.allocation, h2.allocation, h3.allocation], 0, []⟩
      caller entered
      [.vector128, .vector128, .vector128, .vector128]
      [.bytes .vector128 h0, .bytes .vector128 h1, .bytes .vector128 h2,
       .bytes .vector128 h3]) :
    WP (Execution (fun fuel => invoke [armVector128AddMethod] fuel 0
      [.reference (.address xRef), .reference (.address yRef), .reference (.address outRef)]
      caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        ∃ bs, read result.1 outRef 32 1 = .ok bs) := by
  have _ := valid
  have found : ([armVector128AddMethod] : CIL.Program)[0]? = some armVector128AddMethod := rfl
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup]
  exact ⟨frameConfined, rfl, _, frameReadback⟩

#print axioms arm_vector128_allBitsSet_add_walk_within_budget

/-- Contract with an extra explicit precondition that can be intentionally omitted to verify
    open-precondition goal handling in multi-call snapshot walks. -/
private def guardedStoreContract : MethodContract (Reference × CIL.W64 × CIL.W64) Unit where
  args input := [.reference (.address input.1), .scalar (.i64 input.2.1), .scalar (.i64 input.2.2)]
  results _ := []
  pre input m := ValidCall m [] [wideView input.1] ∧ input.2.1 = input.2.1 ∧ True ∧ input.2.2 ≠ 0#64
  footprint input := [(input.1, 32)]
  post input _ after _ :=
    read after input.1 8 1 = .ok (numberBytes input.2.1.toNat 8)

/-- Leaving a call precondition unproved in a multi-call snapshot walk does not crash with an
    unknown free variable; it leaves a clean open `precondition` goal that the proof closes. -/
theorem snapshot_walk_unproved_call_precondition_stays_clean
    (caller entered : Memory) (outRef h0 h1 : Reference) (x : CIL.W64) (hNz : x + 1#64 ≠ 0#64)
    (valid : ValidCall caller [] [wideView outRef])
    (enter : EntryChecked kernelWithPureCallThenStoreProduct
      [.reference (.address outRef), .scalar (.i64 x)]
      ⟨0, [.bytes .word64 h0, .bytes .word64 h1], [h0.allocation, h1.allocation], 0, []⟩
      caller entered [.word64, .word64] [.bytes .word64 h0, .bytes .word64 h1])
    (hPure : pureAddOneContract.Holds
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] 1)
    (hGuarded : guardedStoreContract.Holds
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] 2) :
    WP (Execution (fun fuel => invoke
      [kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] fuel 0
      [.reference (.address outRef), .scalar (.i64 x)] caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 outRef 8 1 = .ok (numberBytes x.toNat 8)) := by
  have _ := valid
  have found : ([kernelWithPureCallThenStoreProduct, stubCallee, stubCallee] : CIL.Program)[0]? =
      some kernelWithPureCallThenStoreProduct := rfl
  -- Hide `hNz` behind `True → _` so `cil_contract_steps` leaves an open `precondition` subgoal
  -- when `exposeWalkTailNames` runs at the end of the walk.
  have hBox : True → x + 1#64 ≠ 0#64 := fun _ => hNz
  clear hNz
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _)
    [found, enter.setup, hPure, hGuarded]
  · cil_contract_returns
  · exact ⟨by assumption, rfl, trivial, hBox trivial⟩

#print axioms snapshot_walk_unproved_call_precondition_stays_clean

/-- Consumer-style `Prop` definition (not a `structure`) combining `ValidCall` and
    `StaticWorldValid`, matching consumer `CallingConditions` wrappers. -/
private def ConsumerCallingConditions (descriptors : List CIL.StaticDescriptor)
    (memory : Memory) (inputs outputs : List ArgumentView) : Prop :=
  ValidCall memory inputs outputs ∧ StaticWorldValid descriptors memory

/-- Method reading a 16-byte slice via `Vector128.LoadUnsafe` from a `List.map` input view and
    storing into a `List.map` output view under a `Prop`-`def` `ConsumerCallingConditions`. -/
@[cil_code] private def mapViewCopyHalfMethod : CIL.Method := {
  profile := { sse2 := true }
  environment := Tests.WordFields.wordsEnvironment
  code := [
    .ldarg 0, .call vector128LoadUnsafeRef {}, .stloc 0,
    .ldarg 1, .ldloc 0, .stobj vector128UInt64,
    .ldarg 0, .ldc_i8 2, .call vector128LoadUnsafeOffsetRef {}, .stloc 0,
    .ldarg 1, .ldc_i4 2, .call unsafeAddUInt64Ref {}, .ldloc 0, .stobj vector128UInt64,
    .ret]
  locals := [.v128 0], localKinds := [.vector128], returnsValue := false }

/-- Both `List.map wideView [...]` views in `ValidCall` and a `Prop`-`def`
    `ConsumerCallingConditions` hypothesis unpack and step end-to-end without manual `obtain` or
    `List.map` rewriting. -/
theorem calling_conditions_prop_def_and_list_map_views_step_directly
    (descriptors : List CIL.StaticDescriptor) (caller entered : Memory)
    (inRef outRef h0 : Reference)
    (call : ConsumerCallingConditions descriptors caller
      (List.map wideView [inRef]) (List.map wideView [outRef]))
    (enter : EntryChecked mapViewCopyHalfMethod
      [.reference (.address inRef), .reference (.address outRef)]
      ⟨0, [.bytes .vector128 h0], [h0.allocation], 0, []⟩
      caller entered [.vector128] [.bytes .vector128 h0]) :
    WP (Execution (fun fuel => invoke [mapViewCopyHalfMethod] fuel 0
      [.reference (.address inRef), .reference (.address outRef)] caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        ∃ bs, read result.1 outRef 32 1 = .ok bs) := by
  have _ := call
  have found : ([mapViewCopyHalfMethod] : CIL.Program)[0]? = some mapViewCopyHalfMethod := rfl
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup, call]
  exact ⟨frameConfined, rfl, _, frameReadback⟩

#print axioms calling_conditions_prop_def_and_list_map_views_step_directly

/-- Higher-order `Prop` wrapper taking both conjuncts as parameters. -/
private def PropBundle (p q : Prop) : Prop := p ∧ q

/-- Wrapper definitions whose parameters carry `ValidCall` and `StaticWorldValid` beta-reduce their
    arguments during prefiltering so `cil_contract_steps` steps and closes directly. -/
theorem calling_conditions_bundled_prop_wrapper_steps_directly
    (descriptors : List CIL.StaticDescriptor) (caller entered : Memory)
    (inRef outRef h0 : Reference)
    (call : PropBundle
      (ValidCall caller (List.map wideView [inRef]) (List.map wideView [outRef]))
      (StaticWorldValid descriptors caller))
    (enter : EntryChecked mapViewCopyHalfMethod
      [.reference (.address inRef), .reference (.address outRef)]
      ⟨0, [.bytes .vector128 h0], [h0.allocation], 0, []⟩
      caller entered [.vector128] [.bytes .vector128 h0]) :
    WP (Execution (fun fuel => invoke [mapViewCopyHalfMethod] fuel 0
      [.reference (.address inRef), .reference (.address outRef)] caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        ∃ bs, read result.1 outRef 32 1 = .ok bs) := by
  have _ := call
  have found : ([mapViewCopyHalfMethod] : CIL.Program)[0]? = some mapViewCopyHalfMethod := rfl
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup, call]
  exact ⟨frameConfined, rfl, _, frameReadback⟩

#print axioms calling_conditions_bundled_prop_wrapper_steps_directly

set_option maxHeartbeats 20000 in
/-- `propTypeMayHaveHead` scans shared `And` DAGs (both identical conjuncts and shared children
    under distinct parents) at depth 30 in linear time when the target head is absent. -/
theorem propTypeMayHaveHead_scans_shared_and_dag_linearly : True := by
  run_tac do
    let env ← Lean.getEnv
    let andConst := Lean.mkConst ``And
    let mut identical := Lean.mkConst ``True
    let mut left := Lean.mkConst ``True
    let mut right := Lean.mkConst ``False
    for _ in [:30] do
      identical := Lean.mkApp2 andConst identical identical
      let nextL := Lean.mkApp2 andConst left right
      let nextR := Lean.mkApp2 andConst right left
      left := nextL
      right := nextR
    let diamond := Lean.mkApp2 andConst left right
    if CIL.Safety.propTypeMayHaveHead env identical #[``Memory.WellFormed] then
      throwError "expected absent head on depth-30 identical And DAG"
    if CIL.Safety.propTypeMayHaveHead env diamond #[``Memory.WellFormed] then
      throwError "expected absent head on depth-30 diamond And DAG"
  trivial

#print axioms propTypeMayHaveHead_scans_shared_and_dag_linearly

set_option maxHeartbeats 20000 in
/-- `extractByHeadFromProof` visits each shared proposition once on diamond `And` DAGs, returning
    a single proof at depths 8, 12, 15, and 30 instead of exponentially many. -/
theorem extractByHeadFromProof_visits_shared_diamond_once (m : Memory)
    (wf : m.WellFormed) : True := by
  have _ := wf
  run_tac do
    let lctx ← Lean.getLCtx
    let some wfDecl := lctx.findFromUserName? `wf
      | throwError "expected wf in local context"
    let andConst := Lean.mkConst ``And
    let introConst := Lean.mkConst ``And.intro
    for depth in [8, 12, 15, 30] do
      let mut leftTy := wfDecl.type
      let mut leftPrf := wfDecl.toExpr
      let mut rightTy := Lean.mkConst ``True
      let mut rightPrf := Lean.mkConst ``True.intro
      for _ in [:depth] do
        let nextLTy := Lean.mkApp2 andConst leftTy rightTy
        let nextLPrf := Lean.mkApp4 introConst leftTy rightTy leftPrf rightPrf
        let nextRTy := Lean.mkApp2 andConst rightTy leftTy
        let nextRPrf := Lean.mkApp4 introConst rightTy leftTy rightPrf leftPrf
        leftTy := nextLTy
        leftPrf := nextLPrf
        rightTy := nextRTy
        rightPrf := nextRPrf
      let diamondTy := Lean.mkApp2 andConst leftTy rightTy
      let diamondPrf := Lean.mkApp4 introConst leftTy rightTy leftPrf rightPrf
      let found ← CIL.Safety.extractByHeadFromProof diamondPrf diamondTy #[``Memory.WellFormed]
      if found.size != 1 then
        throwError "expected 1 proof at depth {depth}, got {found.size}"
  trivial

#print axioms extractByHeadFromProof_visits_shared_diamond_once

/-- Ordinary definition that ignores its second argument. -/
private def blockBytes (x : Nat) (_tag : Bool) : List (BitVec 8) :=
  numberBytes x 8

/-- `cil_contract_rfl` checks definitional equality before reporting an argument mismatch,
    closing ignored-argument wrappers and basic definitional reductions (`x + 0`, `[] ++ xs`). -/
theorem cil_contract_rfl_ignores_unused_arg_and_reduces_defeq (x : Nat) (xs : List Nat) :
    blockBytes x true = blockBytes x false ∧ x + 0 = x ∧ [] ++ xs = xs := by
  refine ⟨?_, ?_, ?_⟩ <;> cil_contract_rfl

#print axioms cil_contract_rfl_ignores_unused_arg_and_reduces_defeq

/-- Slowly reducing closed recursive function for bounded closed-term mismatch tests. -/
private def zeroSeq : Nat → Nat
  | 0 => 0
  | n + 1 => zeroSeq n

set_option maxHeartbeats 2000 in
/--
error: cil_contract_rfl: contract postcondition mismatch
  actual:   numberBytes (zeroSeq 100000) 8
  expected: numberBytes 1 8
-/
#guard_msgs in
example : numberBytes (zeroSeq 100000) 8 = numberBytes 1 8 := by
  cil_contract_rfl

set_option maxHeartbeats 2000 in
/-- `cil_contract_rfl` proves zero-byte `numberBytes`/`List.replicate` equalities for any width
    without spending the definitional-equality budget. -/
theorem cil_contract_rfl_zero_buffer_eq_replicate (width : Nat) :
    numberBytes 0 64 = List.replicate 64 0 ∧
    numberBytes 0 width = List.replicate width 0 ∧
    List.replicate 64 0 = numberBytes 0 64 := by
  refine ⟨?_, ?_, ?_⟩ <;> cil_contract_rfl

#print axioms cil_contract_rfl_zero_buffer_eq_replicate

set_option maxHeartbeats 2000 in
/--
error: cil_contract_rfl: contract postcondition mismatch
  actual:   numberBytes 1 64
  expected: List.replicate 64 0
-/
#guard_msgs in
example : numberBytes 1 64 = List.replicate 64 0 := by
  cil_contract_rfl

/-- Assemble four 64-bit limbs into a 256-bit word (matching consumer `words`). -/
private def fourWords (w0 w1 w2 w3 : CIL.W64) : BitVec 256 :=
  w3 ++ w2 ++ w1 ++ w0

set_option maxHeartbeats 20000 in
/-- `cil_contract_rfl` closes ground `BitVec` normalizations within a tight heartbeat cap. -/
theorem cil_contract_rfl_closes_ground_bitvec :
    BitVec.signExtend 64 0#32 = 0#64 := by
  cil_contract_rfl

#print axioms cil_contract_rfl_closes_ground_bitvec

-- `cil_contract_rfl` fails fast with a clear mismatch message on swapped limbs, wrong cross
-- products, and wrong aliasing instead of unfolding `BitVec.append` / `numberBytes`.
set_option maxHeartbeats 20000 in
/--
error: cil_contract_rfl: contract postcondition mismatch
  actual:   w0
  expected: w1
-/
#guard_msgs in
example (w0 w1 w2 w3 : CIL.W64) :
    (Except.ok (numberBytes (fourWords w0 w1 w2 w3).toNat 32) : Checked (List (BitVec 8))) =
      Except.ok (numberBytes (fourWords w1 w0 w2 w3).toNat 32) := by
  cil_contract_rfl

set_option maxHeartbeats 20000 in
/--
error: cil_contract_rfl: contract postcondition mismatch
  actual:   w1
  expected: w2
-/
#guard_msgs in
example (w0 w1 w2 w3 : CIL.W64) :
    (Except.ok (numberBytes (fourWords (w0 * w1) w1 w2 w3).toNat 32) : Checked (List (BitVec 8))) =
      Except.ok (numberBytes (fourWords (w0 * w2) w1 w2 w3).toNat 32) := by
  cil_contract_rfl

set_option maxHeartbeats 20000 in
/--
error: cil_contract_rfl: contract postcondition mismatch
  actual:   a
  expected: b
-/
#guard_msgs in
example (a b : CIL.W64) :
    (Except.ok (numberBytes (a + a).toNat 8) : Checked (List (BitVec 8))) =
      Except.ok (numberBytes (a + b).toNat 8) := by
  cil_contract_rfl

/-! ## Consumer Prop postconditions, tiled readbacks, and `using [...]` hints -/

/-- Right-associated 256-bit word assembly from four 64-bit limbs. -/
private def fourWordsRight (w0 w1 w2 w3 : CIL.W64) : BitVec 256 :=
  w3 ++ (w2 ++ (w1 ++ w0))

/-- Arithmetic 256-bit word assembly from four 64-bit limbs. -/
private def arithWords (w0 w1 w2 w3 : CIL.W64) : Nat :=
  w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192

/-- Consumer `Prop` wrapper for a 32-byte little-endian `BitVec 256` output postcondition. -/
private def wordPost (ref : Reference) (val : BitVec 256) (final : Memory) : Prop :=
  read final ref 32 1 = .ok (numberBytes val.toNat 32)

/-- Consumer `Prop` wrapper for an arithmetic 32-byte `Nat` output postcondition. -/
private def arithWordPost (ref : Reference) (val : Nat) (final : Memory) : Prop :=
  read final ref 32 1 = .ok (numberBytes val 32)

/-- Frameless method storing four 64-bit limbs to offsets `0, 8, 16, 24` of `arg0`. -/
@[cil_code] private def fourWordWriteMethod : CIL.Method := {
  environment := Tests.WordFields.wordsEnvironment
  code := [
    .ldarg 0, .ldarg 1, .stind .i8,
    .ldarg 0, .ldc_i4 1, .call unsafeAddUInt64Ref {}, .ldarg 2, .stind .i8,
    .ldarg 0, .ldc_i4 2, .call unsafeAddUInt64Ref {}, .ldarg 3, .stind .i8,
    .ldarg 0, .ldc_i4 3, .call unsafeAddUInt64Ref {}, .ldarg 4, .stind .i8,
    .ret]
  locals := [], localKinds := [], returnsValue := false }

private def fourWordWriteContract :
    MethodContract (Reference × CIL.W64 × CIL.W64 × CIL.W64 × CIL.W64) Unit where
  args p := [
    .reference (.address p.1), .scalar (.i64 p.2.1), .scalar (.i64 p.2.2.1),
    .scalar (.i64 p.2.2.2.1), .scalar (.i64 p.2.2.2.2)]
  results _ := []
  pre p m := ValidCall m [] [wideView p.1]
  footprint p := [(p.1, 32)]
  post p _ final _ := wordPost p.1 (fourWords p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) final

/-- `cil_contract_returns` unfolds consumer `Prop` postconditions and folds four tiled 8-byte
    `numberBytes` writes into a 32-byte `fourWords` (`++`, left-associated) readback. -/
theorem cil_contract_returns_unfolds_prop_and_folds_tiled_words :
    fourWordWriteContract.Holds [fourWordWriteMethod] 0 := by
  intro ⟨outRef, w0, w1, w2, w3⟩ caller valid
  have found : ([fourWordWriteMethod] : CIL.Program)[0]? = some fourWordWriteMethod := rfl
  cil_contract_steps [found]
  cil_contract_returns

#print axioms cil_contract_returns_unfolds_prop_and_folds_tiled_words

/-- A single packed store writes the same caller output as the four scalar stores. -/
@[cil_code] private def packedWriteMethod : CIL.Method := {
  code := [.ldarg 0, .ldarg 1, .stobj vector256UInt64, .ret]
  locals := [], localKinds := [], returnsValue := false }

/-- A vector store satisfies the scalar contract's consumer-defined four-limb postcondition. -/
theorem cil_contract_returns_packed_words :
    (MethodContract.mk (Input := Reference × CIL.W64 × CIL.W64 × CIL.W64 × CIL.W64)
      (Output := Unit)
      (fun p => [.reference (.address p.1),
        .scalar (.v256 (CIL.Vector.pack256 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))])
      (fun _ => [])
      (fun p m => ValidCall m [] [wideView p.1])
      (fun p => [(p.1, 32)])
      (fun p _ final _ => wordPost p.1 (fourWords p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) final)).Holds
      [packedWriteMethod] 0 := by
  intro ⟨outRef, w0, w1, w2, w3⟩ caller valid
  have found : ([packedWriteMethod] : CIL.Program)[0]? = some packedWriteMethod := rfl
  cil_contract_steps [found]
  cil_contract_returns

#print axioms cil_contract_returns_packed_words

/-- The closed condition selects the written limbs before the payload comparison. -/
theorem cil_contract_returns_conditional_words
    (caller : Memory) (outRef : Reference) (w0 w1 w2 w3 : CIL.W64)
    (valid : ValidCall caller [] [wideView outRef]) :
    WP (Execution (fun fuel => invoke [fourWordWriteMethod] fuel 0
      [.reference (.address outRef), .scalar (.i64 w0), .scalar (.i64 w1),
        .scalar (.i64 w2), .scalar (.i64 w3)] caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 outRef 32 1 = .ok (bif fourWordWriteMethod.returnsValue then
          numberBytes (fourWords w3 w2 w1 w0).toNat 32
        else numberBytes (fourWords w0 w1 w2 w3).toNat 32)) := by
  have _ := valid
  have found : ([fourWordWriteMethod] : CIL.Program)[0]? = some fourWordWriteMethod := rfl
  cil_contract_steps [found]
  cil_contract_returns

#print axioms cil_contract_returns_conditional_words

open CIL.Vector in
/-- Lane rewrites in a two-output postcondition still see the packed vector under each lane. -/
theorem cil_contract_returns_using_lane_hints
    (caller : Memory) (low high : Reference) (w0 w1 w2 w3 : CIL.W64)
    (valid : ValidCall caller [] [wordView low, wordView high])
    (distinct : List.Pairwise (· ≠ ·) [low.allocation, high.allocation]) :
    WP (Execution (fun fuel => invoke [twoOutputStoreMethod] fuel 0
      [.reference (.address low), .reference (.address high),
        .scalar (.i64 (lane64 (pack256 w0 w1 w2 w3) 0)),
        .scalar (.i64 (lane64 (pack256 w0 w1 w2 w3) 3))] caller))
      (fun result =>
        Confined [(low, 8), (high, 8)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 low 8 1 = .ok (numberBytes w0.toNat 8) ∧
        read result.1 high 8 1 = .ok (numberBytes w3.toNat 8)) := by
  have _ := valid
  have _ := distinct
  cil_contract_steps []
  cil_contract_returns using [lane256_0, lane256_3]

#print axioms cil_contract_returns_using_lane_hints

/-- Five independent stores, as in a helper returning a sum and four carry masks. -/
@[cil_code] private def fiveOutputStores : CIL.Method := {
  code := [.ldarg 0, .ldarg 5, .stind .i8, .ldarg 1, .ldarg 6, .stind .i8,
    .ldarg 2, .ldarg 7, .stind .i8, .ldarg 3, .ldarg 8, .stind .i8,
    .ldarg 4, .ldarg 9, .stind .i8, .ret]
  locals := [], localKinds := [], returnsValue := false }

open CIL.Vector in
/-- Five lane readbacks and a unit return, as in a vector helper with only output arguments. -/
private def fiveLaneOutputs (a b c d e : Reference) (x y z w : CIL.W64) :
    MethodContract Unit Unit where
  args _ :=
    [.reference (.address a), .reference (.address b), .reference (.address c),
     .reference (.address d), .reference (.address e),
     .scalar (.i64 (lane64 (pack256 x y z w) 0)), .scalar (.i64 (lane64 (pack256 x y z w) 1)),
     .scalar (.i64 (lane64 (pack256 x y z w) 2)), .scalar (.i64 (lane64 (pack256 x y z w) 3)),
     .scalar (.i64 (lane64 (pack256 z w x y) 0))]
  results _ := []
  pre _ caller :=
    ValidCall caller [] [wordView a, wordView b, wordView c, wordView d, wordView e] ∧
    List.Pairwise (· ≠ ·) [a.allocation, b.allocation, c.allocation, d.allocation, e.allocation]
  footprint _ := [(a, 8), (b, 8), (c, 8), (d, 8), (e, 8)]
  post _ _ final _ :=
    read final a 8 1 = .ok (numberBytes x.toNat 8) ∧
    read final b 8 1 = .ok (numberBytes y.toNat 8) ∧
    read final c 8 1 = .ok (numberBytes z.toNat 8) ∧
    read final d 8 1 = .ok (numberBytes w.toNat 8) ∧
    read final e 8 1 = .ok (numberBytes z.toNat 8)

open CIL.Vector in
/-- A hand-written ending for comparison in the proof cost report. -/
theorem five_lane_outputs_manual (a b c d e : Reference) (x y z w : CIL.W64) :
    (fiveLaneOutputs a b c d e x y z w).Holds [fiveOutputStores] 0 := by
  intro _ caller ⟨valid, apart⟩
  have found : ([fiveOutputStores] : CIL.Program)[0]? = some fiveOutputStores := rfl
  cil_contract_steps [found]
  refine ⟨frameConfined, (), rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [frameReadback, frameReadback_1, frameReadback_2, frameReadback_3,
      frameReadback_4, lane256_0, lane256_1, lane256_2, lane256_3]
#print axioms five_lane_outputs_manual

open CIL.Vector in
/-- The same contract closes with lane hints and no explicit output witness. -/
theorem five_lane_outputs_hinted (a b c d e : Reference) (x y z w : CIL.W64) :
    (fiveLaneOutputs a b c d e x y z w).Holds [fiveOutputStores] 0 := by
  intro _ caller ⟨valid, apart⟩
  have found : ([fiveOutputStores] : CIL.Program)[0]? = some fiveOutputStores := rfl
  cil_contract_steps [found]
  cil_contract_returns using [lane256_0, lane256_1, lane256_2, lane256_3]
#print axioms five_lane_outputs_hinted

private def fourWordWriteRightContract :
    MethodContract (Reference × CIL.W64 × CIL.W64 × CIL.W64 × CIL.W64) Unit where
  args p := fourWordWriteContract.args p
  results _ := []
  pre p m := ValidCall m [] [wideView p.1]
  footprint p := [(p.1, 32)]
  post p _ final _ := wordPost p.1 (fourWordsRight p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) final

/-- `cil_contract_returns` also folds right-associated 4-limb `BitVec.append` postconditions. -/
theorem cil_contract_returns_folds_right_assoc_tiled_words :
    fourWordWriteRightContract.Holds [fourWordWriteMethod] 0 := by
  intro ⟨outRef, w0, w1, w2, w3⟩ caller valid
  have found : ([fourWordWriteMethod] : CIL.Program)[0]? = some fourWordWriteMethod := rfl
  cil_contract_steps [found]
  cil_contract_returns

#print axioms cil_contract_returns_folds_right_assoc_tiled_words

private def fourWordWriteArithContract :
    MethodContract (Reference × CIL.W64 × CIL.W64 × CIL.W64 × CIL.W64) Unit where
  args p := fourWordWriteContract.args p
  results _ := []
  pre p m := ValidCall m [] [wideView p.1]
  footprint p := [(p.1, 32)]
  post p _ final _ := arithWordPost p.1 (arithWords p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) final

/-- `cil_contract_returns` folds tiled `numberBytes` readbacks against arithmetic `Nat` sums. -/
theorem cil_contract_returns_folds_arith_tiled_words :
    fourWordWriteArithContract.Holds [fourWordWriteMethod] 0 := by
  intro ⟨outRef, w0, w1, w2, w3⟩ caller valid
  have found : ([fourWordWriteMethod] : CIL.Program)[0]? = some fourWordWriteMethod := rfl
  cil_contract_steps [found]
  cil_contract_returns

#print axioms cil_contract_returns_folds_arith_tiled_words

set_option maxHeartbeats 20000 in
/-- `cil_contract_rfl` closes tiled `numberBytes` equalities directly. -/
theorem cil_contract_rfl_closes_tiled_numberBytes (w0 w1 w2 w3 : CIL.W64) :
    numberBytes w0.toNat 8 ++ numberBytes w1.toNat 8 ++
      numberBytes w2.toNat 8 ++ numberBytes w3.toNat 8 =
      numberBytes (fourWords w0 w1 w2 w3).toNat 32 := by
  cil_contract_rfl

#print axioms cil_contract_rfl_closes_tiled_numberBytes

set_option maxHeartbeats 20000 in
/--
error: cil_contract_rfl: contract postcondition mismatch
  actual:   w1
  expected: w0
-/
#guard_msgs in
example (w0 w1 w2 w3 : CIL.W64) :
    numberBytes w0.toNat 8 ++ numberBytes w1.toNat 8 ++
      numberBytes w2.toNat 8 ++ numberBytes w3.toNat 8 =
      numberBytes (fourWords w1 w0 w2 w3).toNat 32 := by
  cil_contract_rfl

/-- Consumer definitions used to test `cil_contract_returns using [...]` and `ArgumentView.word`. -/
private def consumerWord (w : CIL.W64) : CIL.W64 := w + 1#64
private def consumerMask (w : CIL.W64) : CIL.W64 := w ^^^ 3#64

/-- Frameless method loading one 64-bit word from `inRef` and storing two transformed words to
    `out0` and `out1`. -/
@[cil_code] private def wordTransformTwoOutMethod : CIL.Method := {
  code := [
    .ldarg 1, .ldarg 0, .ldind .i8, .ldc_i8 1, .add, .stind .i8,
    .ldarg 2, .ldarg 0, .ldind .i8, .ldc_i8 3, .xor, .stind .i8,
    .ret]
  locals := [], localKinds := [], returnsValue := false }

private def wordTransformContract :
    MethodContract (Reference × Reference × Reference) Unit where
  args p := [.reference (.address p.1), .reference (.address p.2.1), .reference (.address p.2.2)]
  results _ := []
  pre p m :=
    ValidCall m [wordView p.1] [wordView p.2.1, wordView p.2.2] ∧
    List.Pairwise (· ≠ ·) [p.1.allocation, p.2.1.allocation, p.2.2.allocation]
  footprint p := [(p.2.1, 8), (p.2.2, 8)]
  post p before final _ :=
    read final p.2.1 8 1 = .ok (numberBytes (consumerWord ((wordView p.1).word before 0)).toNat 8) ∧
    read final p.2.2 8 1 = .ok (numberBytes (consumerMask ((wordView p.1).word before 0)).toNat 8)

/-- `cil_contract_returns using [...]` bridges `BitVec.ofNat 64 (byteNumber (view.bytes mem))`
    to `view.word mem 0` and unfolds supplied consumer definitions. -/
theorem cil_contract_returns_using_bridges_word_and_consumer_defs :
    wordTransformContract.Holds [wordTransformTwoOutMethod] 0 := by
  intro ⟨inRef, out0, out1⟩ caller pre
  have inputRead := pre.1.input_word_read_zero_after_below caller.enterActivation_setup.below
    (wordView inRef) (by simp) (Nat.le_refl 8)
  have found : ([wordTransformTwoOutMethod] : CIL.Program)[0]? =
    some wordTransformTwoOutMethod := rfl
  cil_contract_steps [found, inputRead]
  cil_contract_returns using [consumerWord, consumerMask]

#print axioms cil_contract_returns_using_bridges_word_and_consumer_defs

/-- `cil_contract_returns using [...]` closes matching conjuncts and leaves only an unclosed
    branching conjunct as the remaining goal. -/
theorem cil_contract_returns_using_leaves_branching_conjunct
    (flag : Bool) :
    (MethodContract.mk (Input := Reference × Reference × Reference) (Output := Unit)
      (fun p => [.reference (.address p.1), .reference (.address p.2.1),
        .reference (.address p.2.2)])
      (fun _ => [])
      (fun p m =>
        ValidCall m [wordView p.1] [wordView p.2.1, wordView p.2.2] ∧
        List.Pairwise (· ≠ ·) [p.1.allocation, p.2.1.allocation, p.2.2.allocation])
      (fun p => [(p.2.1, 8), (p.2.2, 8)])
      (fun p before final _ =>
        read final p.2.1 8 1 =
          .ok (numberBytes (consumerWord ((wordView p.1).word before 0)).toNat 8) ∧
        read final p.2.2 8 1 =
          .ok (numberBytes (consumerMask ((wordView p.1).word before 0)).toNat 8) ∧
        (if flag then True else True))).Holds [wordTransformTwoOutMethod] 0 := by
  intro ⟨inRef, out0, out1⟩ caller pre
  have inputRead := pre.1.input_word_read_zero_after_below caller.enterActivation_setup.below
    (wordView inRef) (by simp) (Nat.le_refl 8)
  have found : ([wordTransformTwoOutMethod] : CIL.Program)[0]? =
    some wordTransformTwoOutMethod := rfl
  cil_contract_steps [found, inputRead]
  cil_contract_returns using [consumerWord, consumerMask]
  cases flag <;> trivial

#print axioms cil_contract_returns_using_leaves_branching_conjunct

/-! ## `Math.BigMul` stepping for caller outputs and local homes -/

private def unsignedBigMulRef : CIL.Extraction.MethodRef := {
  owner := .atom CIL.Extraction.runtimeScope "System.Math" .classType
  name := name!"BigMul"
  hasThis := false
  genericArity := 0
  parameters := [.primitive .uint64, .primitive .uint64, .byref (.primitive .uint64)]
  returnType := .primitive .uint64 }

private def signedBigMulRef : CIL.Extraction.MethodRef := {
  owner := .atom CIL.Extraction.runtimeScope "System.Math" .classType
  name := name!"BigMul"
  hasThis := false
  genericArity := 0
  parameters := [.primitive .int64, .primitive .int64, .byref (.primitive .int64)]
  returnType := .primitive .int64 }

/-- Frameless method invoking unsigned `Math.BigMul` twice to write caller offsets `0` and `8`. -/
@[cil_code] private def bigMulCallerOutMethod : CIL.Method := {
  environment := Tests.WordFields.wordsEnvironment
  code := [
    .ldarg 1, .ldarg 2, .ldarg 0, .call unsignedBigMulRef {},
    .ldarg 2, .ldarg 1, .ldarg 0, .ldc_i4 1, .call unsafeAddUInt64Ref {},
      .call unsignedBigMulRef {},
    .add, .ret]
  locals := [], localKinds := [], returnsValue := true }

private def bigMulCallerOutContract :
    MethodContract (Reference × CIL.W64 × CIL.W64) CIL.W64 where
  args p := [.reference (.address p.1), .scalar (.i64 p.2.1), .scalar (.i64 p.2.2)]
  results out := [.scalar (.i64 out)]
  pre p m := ValidCall m [] [pairView p.1]
  footprint p := [(p.1, 16)]
  post p _ final out :=
    out = CIL.WideMultiply.high64 p.2.1 p.2.2 + CIL.WideMultiply.high64 p.2.2 p.2.1 ∧
    read final p.1 16 1 =
      .ok (numberBytes (p.2.1 * p.2.2).toNat 8 ++ numberBytes (p.2.2 * p.2.1).toNat 8)

/-- Unsigned `Math.BigMul` targeting caller `ValidCall` outputs at offset `0` and offset `8` steps
    directly in `cil_contract_steps` without manual `store_word64`. -/
theorem bigMul_unsigned_caller_outputs_step_directly :
    bigMulCallerOutContract.Holds [bigMulCallerOutMethod] 0 := by
  intro ⟨outRef, a, b⟩ caller valid
  have found : ([bigMulCallerOutMethod] : CIL.Program)[0]? = some bigMulCallerOutMethod := rfl
  cil_contract_steps [found]
  cil_contract_returns

#print axioms bigMul_unsigned_caller_outputs_step_directly

/-- Framed method passing `ldloca 0` as the `out ulong` target of unsigned `Math.BigMul`, then
    reading the written low product back with `ldloc 0`. -/
@[cil_code] private def bigMulLocalHomeMethod : CIL.Method := {
  code := [
    .ldarg 0, .ldarg 1, .ldloca 0, .call unsignedBigMulRef {},
    .ldloc 0, .add, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

bind_entry bigMulLocalEntry (a b : CIL.W64) (caller : Memory) (wf : caller.WellFormed) :=
  bigMulLocalHomeMethod with [.scalar (.i64 a), .scalar (.i64 b)] from caller allocating wf

private def bigMulLocalHomeContract : MethodContract (CIL.W64 × CIL.W64) CIL.W64 where
  args p := [.scalar (.i64 p.1), .scalar (.i64 p.2)]
  results out := [.scalar (.i64 out)]
  pre _ m := m.WellFormed
  footprint _ := []
  post p _ _ out := out = CIL.WideMultiply.high64 p.1 p.2 + p.1 * p.2

/-- Unsigned `Math.BigMul` writing into a `ldloca` `.word64` home updates `LocalSnapshots` so the
    following `ldloc` reads back the low product automatically. -/
theorem bigMul_unsigned_local_home_updates_snapshot :
    bigMulLocalHomeContract.Holds [bigMulLocalHomeMethod] 0 := by
  intro ⟨a, b⟩ caller wf
  have found : ([bigMulLocalHomeMethod] : CIL.Program)[0]? = some bigMulLocalHomeMethod := rfl
  obtain ⟨h0, entered, enter⟩ := bigMulLocalEntry.checked a b caller wf
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup]
  cil_contract_returns

#print axioms bigMul_unsigned_local_home_updates_snapshot

/-- Frameless method invoking signed `Math.BigMul(long, long, out long)` into a caller output. -/
@[cil_code] private def bigMulSignedOutMethod : CIL.Method := {
  code := [.ldarg 1, .ldarg 2, .ldarg 0, .call signedBigMulRef {}, .ret]
  locals := [], localKinds := [], returnsValue := true }

private def bigMulSignedOutContract :
    MethodContract (Reference × CIL.W64 × CIL.W64) CIL.W64 where
  args p := [.reference (.address p.1), .scalar (.i64 p.2.1), .scalar (.i64 p.2.2)]
  results out := [.scalar (.i64 out)]
  pre p m := ValidCall m [] [wordView p.1]
  footprint p := [(p.1, 8)]
  post p _ final out :=
    out = CIL.WideMultiply.signedHigh64 p.2.1 p.2.2 ∧
    read final p.1 8 1 = .ok (numberBytes (p.2.1 * p.2.2).toNat 8)

/-- Signed `Math.BigMul(Int64, Int64, out Int64)` targeting a caller output steps directly. -/
theorem bigMul_signed_caller_output_steps_directly :
    bigMulSignedOutContract.Holds [bigMulSignedOutMethod] 0 := by
  intro ⟨outRef, a, b⟩ caller valid
  have found : ([bigMulSignedOutMethod] : CIL.Program)[0]? = some bigMulSignedOutMethod := rfl
  cil_contract_steps [found]
  cil_contract_returns

#print axioms bigMul_signed_caller_output_steps_directly

/-! ## `List.Pairwise` unpacking and call-footprint reduction in framed slice loads -/

private def helperStore32Ref : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Ops" .classType
  name := name!"Write32"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64)]
  returnType := .void }

private def helperStore32Contract : MethodContract Reference Unit where
  args outRef := [.reference (.address outRef)]
  results _ := []
  pre outRef m := ValidCall m [] [wideView outRef]
  footprint outRef := [(outRef, 32)]
  post outRef _ final _ := read final outRef 32 1 = .ok (List.replicate 32 0)

/-- Framed method with 2 inputs and 3 outputs: writes `out0`, rereads `in0`, calls a helper
    writing `out1`, rereads `in1`, writes `out2`, and returns. -/
@[cil_code] private def fiveRefPairwiseMethod : CIL.Method := {
  profile := { sse2 := true }
  environment := Tests.WordFields.wordsEnvironment
  code := [
    .ldarg 0, .call vector128LoadUnsafeRef {}, .stloc 0,
    .ldarg 2, .ldloc 0, .stobj vector128UInt64,
    .ldarg 0, .call vector128LoadUnsafeRef {}, .stloc 0,
    .ldarg 3, .call helperStore32Ref {},
    .ldarg 1, .call vector128LoadUnsafeRef {}, .stloc 1,
    .ldarg 4, .ldloc 1, .stobj vector128UInt64,
    .ret]
  locals := [.v128 0, .v128 0]
  localKinds := [.vector128, .vector128]
  returnsValue := false
  links := [(10, .direct 1)] }

bind_entry fiveRefPairwiseEntry (in0 in1 out0 out1 out2 : Reference) (caller : Memory)
    (wf : caller.WellFormed) :=
  fiveRefPairwiseMethod with [
    .reference (.address in0), .reference (.address in1),
    .reference (.address out0), .reference (.address out1),
    .reference (.address out2)]
  from caller allocating wf

private def fiveRefPairwiseContract :
    MethodContract (Reference × Reference × Reference × Reference × Reference) Unit where
  args p := [
    .reference (.address p.1), .reference (.address p.2.1),
    .reference (.address p.2.2.1), .reference (.address p.2.2.2.1),
    .reference (.address p.2.2.2.2)]
  results _ := []
  pre p m :=
    ValidCall m [wideView p.1, wideView p.2.1]
      [wideView p.2.2.1, wideView p.2.2.2.1, wideView p.2.2.2.2] ∧
    List.Pairwise (· ≠ ·)
      [p.1.allocation, p.2.1.allocation, p.2.2.1.allocation,
       p.2.2.2.1.allocation, p.2.2.2.2.allocation]
  footprint p := [(p.2.2.1, 16), (p.2.2.2.1, 32), (p.2.2.2.2, 16)]
  post p _ final _ :=
    read final p.2.2.2.1 32 1 = .ok (List.replicate 32 0) ∧
    (∃ bs, read final p.2.2.1 16 1 = .ok bs) ∧
    (∃ bs, read final p.2.2.2.2 16 1 = .ok bs)

/-- `cilPrepareSliceLoad` unpacks `List.Pairwise (· ≠ ·)` inside `MethodContract.pre` and reduces
    `MethodContract.footprint` across `Confined` calls so framed rereads step automatically. -/
theorem framed_five_ref_pairwise_and_call_footprint_rereads_step
    (hHelper : helperStore32Contract.Holds [fiveRefPairwiseMethod, stubCallee] 1) :
    fiveRefPairwiseContract.Holds [fiveRefPairwiseMethod, stubCallee] 0 := by
  intro ⟨in0, in1, out0, out1, out2⟩ caller pre
  have found : ([fiveRefPairwiseMethod, stubCallee] : CIL.Program)[0]? =
    some fiveRefPairwiseMethod := rfl
  obtain ⟨h0, h1, entered, enter⟩ :=
    fiveRefPairwiseEntry.checked in0 in1 out0 out1 out2 caller pre.1.wellFormed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup, hHelper]
  cil_contract_returns
  exact ⟨frameReadback_1, ⟨_, frameReadback⟩, ⟨_, frameReadback_2⟩⟩

#print axioms framed_five_ref_pairwise_and_call_footprint_rereads_step

/-! ## Output-only `ValidCall` and per-input read transport across `Confined` calls -/

private def callOneWriteRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Ops" .classType
  name := name!"InitOut"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64), .byref (.primitive .uint64)]
  returnType := .void }

private def callTwoOutOnlyRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Ops" .classType
  name := name!"FinishOut"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64)]
  returnType := .void }

private def callTwoSubInputRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Ops" .classType
  name := name!"CombineIn1"
  hasThis := false
  genericArity := 0
  parameters := [.byref (.primitive .uint64), .byref (.primitive .uint64)]
  returnType := .void }

private def initOutContract : MethodContract (Reference × Reference) Unit where
  args p := [.reference (.address p.1), .reference (.address p.2)]
  results _ := []
  pre p m := ValidCall m [wideView p.1] [wideView p.2]
  footprint p := [(p.2, 32)]
  post p _ final _ := read final p.2 32 1 = .ok (List.replicate 32 0)

private def finishOutOnlyContract : MethodContract Reference Unit where
  args outRef := [.reference (.address outRef)]
  results _ := []
  pre outRef m := ValidCall m [] [wideView outRef]
  footprint outRef := [(outRef, 32)]
  post outRef _ final _ := read final outRef 32 1 = .ok (List.replicate 32 1)

private def combineIn1Contract : MethodContract (Reference × Reference) Unit where
  args p := [.reference (.address p.1), .reference (.address p.2)]
  results _ := []
  pre p m := ValidCall m [wideView p.1] [wideView p.2]
  footprint p := [(p.2, 32)]
  post p _ final _ := read final p.2 32 1 = .ok (List.replicate 32 2)

/-- Two-call method invoking `initOutContract` on `(in0, out0)` then `finishOutOnlyContract` on
    `out0`, without any apartness between `in0` and `out0`. -/
@[cil_code] private def twoCallOutOnlyMethod : CIL.Method := {
  code := [
    .ldarg 0, .ldarg 1, .call callOneWriteRef {},
    .ldarg 1, .call callTwoOutOnlyRef {},
    .ret]
  locals := [], localKinds := [], returnsValue := false
  links := [(2, .direct 1), (4, .direct 2)] }

/-- Output-only `ValidCall called [] [wideView out0]` discharges automatically across an earlier
    `Confined [(out0, 32)]` call even when `in0` is not known apart from `out0`. -/
theorem output_only_validCall_discharges_across_confined_call
    (caller : Memory) (in0 out0 : Reference)
    (valid : ValidCall caller [wideView in0] [wideView out0])
    (h1 : initOutContract.Holds [twoCallOutOnlyMethod, stubCallee, stubCallee] 1)
    (h2 : finishOutOnlyContract.Holds [twoCallOutOnlyMethod, stubCallee, stubCallee] 2) :
    WP (Execution (fun fuel => invoke [twoCallOutOnlyMethod, stubCallee, stubCallee] fuel 0
      [.reference (.address in0), .reference (.address out0)] caller))
      (fun result =>
        Confined [(out0, 32)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 out0 32 1 = .ok (List.replicate 32 1)) := by
  have _ := valid
  have found : ([twoCallOutOnlyMethod, stubCallee, stubCallee] : CIL.Program)[0]? =
    some twoCallOutOnlyMethod := rfl
  cil_contract_steps [found, h1, h2]
  exact ⟨by assumption, rfl, by assumption⟩

#print axioms output_only_validCall_discharges_across_confined_call

/-- Two-call method where call 1 writes `out0` (no apartness with `in0`) and call 2 reads `in1`
    (which is apart from `out0`) and writes `out0`. -/
@[cil_code] private def twoCallSubInputMethod : CIL.Method := {
  code := [
    .ldarg 0, .ldarg 2, .call callOneWriteRef {},
    .ldarg 1, .ldarg 2, .call callTwoSubInputRef {},
    .ret]
  locals := [], localKinds := [], returnsValue := false
  links := [(2, .direct 1), (5, .direct 2)] }

/-- Per-input read transport discharges `ValidCall called [wideView in1] [wideView out0]` across
    a `Confined [(out0, 32)]` call when only `in1` (and not `in0`) is apart from `out0`. -/
theorem subset_input_validCall_discharges_across_confined_call
    (caller : Memory) (in0 in1 out0 : Reference)
    (valid : ValidCall caller [wideView in0, wideView in1] [wideView out0])
    (apart1 : in1.allocation ≠ out0.allocation)
    (h1 : initOutContract.Holds [twoCallSubInputMethod, stubCallee, stubCallee] 1)
    (h2 : combineIn1Contract.Holds [twoCallSubInputMethod, stubCallee, stubCallee] 2) :
    WP (Execution (fun fuel => invoke [twoCallSubInputMethod, stubCallee, stubCallee] fuel 0
      [.reference (.address in0), .reference (.address in1), .reference (.address out0)] caller))
      (fun result =>
        Confined [(out0, 32)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 out0 32 1 = .ok (List.replicate 32 2)) := by
  have _ := valid; have _ := apart1
  have found : ([twoCallSubInputMethod, stubCallee, stubCallee] : CIL.Program)[0]? =
    some twoCallSubInputMethod := rfl
  cil_contract_steps [found, h1, h2]
  exact ⟨by assumption, rfl, by assumption⟩

#print axioms subset_input_validCall_discharges_across_confined_call

-- A call stepped from one memory variable skips evidence that starts at another memory's
-- entered activation or at a different activation count; a let-bound alias still matches.
open Lean Meta in
run_meta do
  let memory := mkConst ``CIL.Safety.Memory
  withLocalDeclD `caller memory fun caller => withLocalDeclD `called memory fun called => do
    let entered := mkApp (mkConst ``CIL.Safety.Memory.enterActivation) caller
    if (← cilStartsAt called entered) || (← cilStartsAt entered caller) then
      throwError "evidence from another memory is tried at the call"
    if (← exprMemEq called entered) || (← exprMemEq entered caller) then
      throwError "distinct memories compare equal"
    withLetDecl `alias memory entered fun alias => do
      unless (← cilStartsAt alias entered) && (← exprMemEq alias entered) do
        throwError "a let-bound alias of the entered memory is rejected"

-- A formation fact stated before frame entry still reaches a step from the entered activation.
set_option linter.unusedVariables false in
open CIL.Safety Lean Elab Tactic in
example (program : CIL.Program) (frame : Frame) (memory : CIL.Safety.Memory)
    (reference : Reference) (cilOutputFact : form memory reference = .ok reference) :
    ∃ outcome, run program 1 0 0 [] frame [.reference (.address reference)]
      memory.enterActivation = outcome := by
  run_tac do
    unless (← cilOutputFacts ``CIL.Instruction.ret).size == 1 do
      throwError "a formation fact from before frame entry is not retained"
  exact ⟨_, rfl⟩

/-! ## ARM `AdvSimd` 6-local add-overflow performance & generalized SIMD `@[cil_eval]` -/

private def advSimdExtract128Ref : CIL.Extraction.MethodRef := {
  owner := .atom CIL.Extraction.intrinsicsScope "System.Runtime.Intrinsics.Arm.AdvSimd" .classType
  name := name!"ExtractVector128"
  hasThis := false
  genericArity := 0
  parameters := [vector128UInt64, vector128UInt64, .primitive .byte]
  returnType := vector128UInt64 }

/-- Heavier ARM `Vector128` 256-bit add-with-overflow walk using `Vector128.AllBitsSet`,
    `AdvSimd.ExtractVector128`, `Vector128.Add`, `Vector128.LessThan`, two 16-byte `stobj` stores,
    and 6 `.vector128` local homes. -/
@[cil_code] private def armAdvSimdAddOverflowMethod : CIL.Method := {
  profile := { advSimd := true }
  environment := Tests.WordFields.wordsEnvironment
  code := [
    .ldarg 0, .call vector128LoadUnsafeRef {}, .stloc 0,
    .ldarg 1, .call vector128LoadUnsafeRef {}, .stloc 1,
    .call vector128AllBitsSetRef {}, .stloc 2,
    .ldloc 0, .ldloc 1, .call vector128AddRef {}, .stloc 3,
    .ldloc 3, .ldloc 0, .call vector128LessThanRef {}, .stloc 4,
    .ldloc 4, .ldloc 2, .ldc_i4 1, .call advSimdExtract128Ref {}, .stloc 5,
    .ldloc 3, .ldloc 5, .call vector128SubRef {}, .stloc 3,
    .ldarg 2, .ldloc 3, .stobj vector128UInt64,
    .ldarg 0, .ldc_i8 2, .call vector128LoadUnsafeOffsetRef {}, .stloc 0,
    .ldarg 1, .ldc_i8 2, .call vector128LoadUnsafeOffsetRef {}, .stloc 1,
    .ldloc 0, .ldloc 1, .call vector128AddRef {}, .stloc 3,
    .ldloc 3, .ldloc 0, .call vector128LessThanRef {}, .stloc 4,
    .ldloc 3, .ldloc 4, .ldloc 2, .ldc_i4 1, .call advSimdExtract128Ref {},
      .call vector128SubRef {}, .stloc 3,
    .ldarg 2, .ldc_i4 2, .call unsafeAddUInt64Ref {}, .ldloc 3, .stobj vector128UInt64,
    .ret]
  locals := List.replicate 6 (.v128 0)
  localKinds := List.replicate 6 .vector128
  returnsValue := false }

set_option maxHeartbeats 150000 in
/-- Six-local ARM `AdvSimd` 256-bit add-overflow kernel completes well under default heartbeats
    and exposes 32-byte `frameConfined` and `frameReadback`. -/
theorem arm_advSimd_six_local_add_overflow_within_budget
    (caller entered : Memory) (xRef yRef outRef h0 h1 h2 h3 h4 h5 : Reference)
    (valid : ValidCall caller [wideView xRef, wideView yRef] [wideView outRef])
    (enter : EntryChecked armAdvSimdAddOverflowMethod
      [.reference (.address xRef), .reference (.address yRef), .reference (.address outRef)]
      ⟨0, [.bytes .vector128 h0, .bytes .vector128 h1, .bytes .vector128 h2,
           .bytes .vector128 h3, .bytes .vector128 h4, .bytes .vector128 h5],
       [h0.allocation, h1.allocation, h2.allocation,
        h3.allocation, h4.allocation, h5.allocation], 0, []⟩
      caller entered
      [.vector128, .vector128, .vector128, .vector128, .vector128, .vector128]
      [.bytes .vector128 h0, .bytes .vector128 h1, .bytes .vector128 h2,
       .bytes .vector128 h3, .bytes .vector128 h4, .bytes .vector128 h5]) :
    WP (Execution (fun fuel => invoke [armAdvSimdAddOverflowMethod] fuel 0
      [.reference (.address xRef), .reference (.address yRef), .reference (.address outRef)]
      caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        ∃ bs, read result.1 outRef 32 1 = .ok bs) := by
  have _ := valid
  have found : ([armAdvSimdAddOverflowMethod] : CIL.Program)[0]? =
    some armAdvSimdAddOverflowMethod := rfl
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [found, enter.setup]
  exact ⟨frameConfined, rfl, _, frameReadback⟩

#print axioms arm_advSimd_six_local_add_overflow_within_budget

set_option maxHeartbeats 20000 in
/-- Generalized `@[cil_eval]` lemmas and `reduceEvalIntrinsicImmediate` evaluate arbitrary valid
    immediates and newly registered AVX2/AVX-512/AdvSimd/BMI1 operations cleanly. -/
theorem simd_cil_eval_arbitrary_immediates_and_ops
    (a b c : BitVec 256) (x y : BitVec 128) (u : CIL.W32) :
    CIL.evalIntrinsic (.avx512 .ternaryLogic) [.v256 a, .v256 b, .v256 c, .i32 165] =
      some (.v256 (CIL.Vector.ternaryLogic a b c 165#8)) ∧
    CIL.evalIntrinsic (.avx .blend32) [.v256 a, .v256 b, .i32 5] =
      some (.v256 (CIL.Vector.blend32 a b 5#8)) ∧
    CIL.evalIntrinsic (.avx512 .alignRight64) [.v256 a, .v256 b, .i32 1] =
      some (.v256 (CIL.Vector.alignRight64 a b 1)) ∧
    CIL.evalIntrinsic (.avx2 .permute4x64) [.v256 a, .i32 0x4E] =
      some (.v256 (CIL.Vector.permute4x64 a 0x4E#8)) ∧
    CIL.evalIntrinsic (.avx512 .geu64) [.v256 a, .v256 b] =
      some (.v256 (CIL.Vector.zip256 (fun l r => CIL.Vector.mask64 (!BitVec.ult l r)) a b)) ∧
    CIL.evalIntrinsic (.avx2 .shl64) [.v256 a, .i32 7] =
      some (.v256 (CIL.Vector.map256 (fun l => l <<< 7) a)) ∧
    CIL.evalIntrinsic (.avx2 .shr64) [.v256 a, .i32 9] =
      some (.v256 (CIL.Vector.map256 (fun l => l >>> 9) a)) ∧
    CIL.evalIntrinsic (.advSimd .extract64) [.v128 x, .v128 y, .i32 1] =
      some (.v128 (CIL.Vector.advExtract64 x y 1)) ∧
    CIL.evalIntrinsic (.sse .alignBytes) [.v128 x, .v128 y, .i32 12] =
      some (.v128 (CIL.Vector.ssseAlignBytes x y 12)) ∧
    CIL.evalIntrinsic (.bmi1 .bextr32) [.i32 u, .i32 4, .i32 12] =
      some (.i32 (CIL.Vector.bextr32 u 4 12)) := by
  simp only [cil_eval, and_self]

#print axioms simd_cil_eval_arbitrary_immediates_and_ops

private def avx512TernaryLogicRef : CIL.Extraction.MethodRef := {
  owner := .atom CIL.Extraction.intrinsicsScope
    "System.Runtime.Intrinsics.X86.Avx512F/VL" .classType
  name := name!"TernaryLogic"
  hasThis := false
  genericArity := 0
  parameters := [vector256UInt64, vector256UInt64, vector256UInt64, .primitive .byte]
  returnType := vector256UInt64 }

/-- Frameless method invoking `Avx512F.VL.TernaryLogic` with a non-hardcoded immediate (`0xA5`). -/
@[cil_code] private def avx512TernaryLogic165Method : CIL.Method := {
  profile := { avx512F := true, avx512FVL := true }
  code := [.ldarg 0, .ldarg 1, .ldarg 2, .ldc_i4 165, .call avx512TernaryLogicRef {}, .ret]
  locals := [], localKinds := [], returnsValue := true }

/-- Stepping `Avx512F.VL.TernaryLogic` with arbitrary immediate `0xA5` succeeds directly via
    `cil_contract_steps`. -/
theorem avx512_ternaryLogic_arbitrary_immediate_steps
    (caller : Memory) (a b c : BitVec 256) :
    WP (Execution (fun fuel => invoke [avx512TernaryLogic165Method] fuel 0
      [.scalar (.v256 a), .scalar (.v256 b), .scalar (.v256 c)] caller))
      (fun result =>
        result.1 = caller.enterActivation ∧
        result.2 = [.scalar (.v256 (CIL.Vector.ternaryLogic a b c 165))]) := by
  have found : ([avx512TernaryLogic165Method] : CIL.Program)[0]? =
    some avx512TernaryLogic165Method := rfl
  cil_contract_steps [found]
  exact ⟨rfl, rfl⟩

#print axioms avx512_ternaryLogic_arbitrary_immediate_steps

set_option maxHeartbeats 2000 in
/--
error: cil_contract_rfl: contract postcondition mismatch
  actual:   a <<< 3
  expected: a >>> 3
-/
#guard_msgs in
example (a : CIL.W64) : a <<< 3 = a >>> 3 := by
  cil_contract_rfl

/-! ## Forwarding an expensive borrow flag (#970) -/

/-- The consumer reads a little-endian integer one byte at a time. -/
private def byteSum (bytes : Nat → BitVec 8) (offset : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => (bytes offset).toNat + 256 * byteSum bytes (offset + 1) count

/-- A 256-bit operand whose comparison would expand both recursive byte sums. -/
private def inputValue (memory : Memory) (reference : Reference) : BitVec 256 :=
  BitVec.ofNat 256 (byteSum (fun index => (memory.cells reference.allocation index).bits)
    reference.offset (wideView reference).width)

/-- Entering a new frame preserves every byte of a caller operand. -/
@[cil_input_below]
private theorem inputValue_below {watermark : Nat} {before after : Memory}
    (below : MemoryBelow watermark before after) {reference : Reference}
    (old : reference.allocation < watermark) :
    inputValue after reference = inputValue before reference := by
  unfold inputValue
  simp only [below.cells _ old]
#print axioms inputValue_below

/-- The helper compares two caller-owned operands. -/
private def borrowRef : CIL.Extraction.MethodRef := {
  compareFlagRef with parameters := [.byref vector256UInt64, .byref vector256UInt64] }

/-- The helper returns the exact unsigned borrow bit. -/
private def borrowContract : MethodContract (Reference × Reference) CIL.W32 where
  args pair := [.reference (.address pair.1), .reference (.address pair.2)]
  results value := [.scalar (.i32 value)]
  pre pair memory := ValidCall memory [wideView pair.1, wideView pair.2] []
  footprint _ := []
  post pair memory _ value :=
    value = if decide (inputValue memory pair.1 < inputValue memory pair.2) then 1 else 0

/-- The void caller retains the helper's input requirements and empty footprint. -/
private def discardBorrowContract : MethodContract (Reference × Reference) Unit where
  args pair := [.reference (.address pair.1), .reference (.address pair.2)]
  results _ := []
  pre pair memory := ValidCall memory [wideView pair.1, wideView pair.2] []
  footprint _ := []
  post _ _ _ _ := True

/-- The void forwarder drops the comparison before returning. -/
@[cil_code] private def discardBorrow : CIL.Method := {
  code := [.ldarg 0, .ldarg 1, .call borrowRef {}, .pop, .ret]
  locals := [], returnsValue := false, links := [(2, .direct 1)] }

/-- The reporting forwarder passes the comparison through Boolean return storage. -/
@[cil_code] private def reportBorrow : CIL.Method := {
  code := [.ldarg 0, .ldarg 1, .call borrowRef {}, .ret]
  locals := [], returnsValue := true, links := [(2, .direct 1)]
  declared := { returnType := .primitive .boolean } }

/-- Discarding the returned flag fits the default heartbeat limit. -/
theorem discard_borrow_holds (program : CIL.Program) (found : program[0]? = some discardBorrow)
    (callee : borrowContract.Holds program 1) :
    discardBorrowContract.Holds program 0 := by
  intro ⟨left, right⟩ memory valid
  cil_contract_steps [found, callee]
  cil_contract_returns
#print axioms discard_borrow_holds

/-- Returning the exact flag at caller memory fits the default heartbeat limit. -/
theorem report_borrow_holds (program : CIL.Program) (found : program[0]? = some reportBorrow)
    (callee : borrowContract.Holds program 1) :
    borrowContract.Holds program 0 := by
  intro ⟨left, right⟩ memory valid
  cil_contract_steps [found, callee]
  cil_contract_returns
#print axioms report_borrow_holds

end Tests.ContractDischarge
