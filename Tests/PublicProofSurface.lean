import CIL

/-!
# Consumer proof surface

These proofs use the public umbrella and named evidence. They pin call continuations, vector
literal rewrites, overlapping inputs, mixed local snapshots and checked segment boundaries.
-/

namespace Tests.PublicProofSurface
open CIL.Safety

/-- An opaque scalar helper returns its input's successor without writing caller storage. -/
def successor : MethodContract CIL.W32 CIL.W32 where
  args value := [.scalar (.i32 value)]
  results value := [.scalar (.i32 value)]
  pre _ _ := True
  footprint _ := []
  post input _ _ output := output = input + 1

/-- The caller forwards one checked scalar and returns the helper's output. -/
@[cil_code] def forwarding : CIL.Method :=
  { locals := [], returnsValue := true,
    code := [.call { owner := .void, name := ⟨1⟩, hasThis := false, genericArity := 0,
                     returnType := .void, parameters := [.void] } {}, .ret],
    links := [(0, .direct 1)] }

/-- A call continuation selects postcondition and preservation facts by their names. -/
theorem named_call_continuation (program : CIL.Program) (memory : Memory) (value : CIL.W32)
    (found : program[0]? = some forwarding) (holds : successor.Holds program 1)
    (formed : memory.WellFormed) :
    WP (Execution (fun fuel => run program fuel 0 0 []
      { activation := 0, locals := [], owned := [] }
      [.scalar (.i32 value)] memory))
      (fun (final, values) => final.WellFormed ∧ values = [.scalar (.i32 (value + 1))]) := by
  cil_formed_call holds value [found, successor]
  case precondition => trivial
  case wellFormed => exact formed
  intro final output result preserved
  guard_hyp result :ₐ CallResult successor program 1 value memory final output
  guard_hyp preserved :ₐ FrameInvariants program memory final
  have output_eq := result.post
  have final_formed := preserved.formed
  cil_contract_steps [found, successor]
  exact ⟨final_formed, by rw [output_eq]⟩
#print axioms named_call_continuation

open CIL.Extraction in
private def wordVector (width : Nat) : TypeExpr :=
  .apply (.constructor intrinsicsScope s!"System.Runtime.Intrinsics.Vector{width}`1")
    (.primitive .uint64)

open CIL.Extraction in
private def permuteMethod : MethodRef :=
  { owner := .atom intrinsicsScope "System.Runtime.Intrinsics.X86.Avx2" .classType,
      name := name!"Permute4x64",
    hasThis := false, genericArity := 0, returnType := wordVector 256,
    parameters := [wordVector 256, .primitive .byte] }

open CIL.Extraction in
private def zeroMethod : MethodRef :=
  { owner := wordVector 256, name := name!"get_Zero", hasThis := false,
    genericArity := 0, returnType := wordVector 256, parameters := [] }

open CIL.Extraction in
private def equalityMethod (width : Nat) : MethodRef :=
  { owner := wordVector width, name := name!"op_Equality", hasThis := false,
    genericArity := 0, returnType := .primitive .boolean,
    parameters := [wordVector width, wordVector width] }

/-- The vector control is an ordinary literal in the emitted instructions. -/
@[cil_code] def reverseVector : CIL.Method :=
  { profile := { architecture := .x64, avx2 := true }, locals := [], returnsValue := true,
    code := [.ldc_i4 27, .call permuteMethod, .ret] }
cil_runtime_models reverseVector

/-- A rewrite stated with a literal still matches the vector value left by stepping. -/
theorem vector_literal_rewrite (memory : Memory) (frame : Frame) (vector reversed : BitVec 256)
    (fuel : Nat) (reverse : CIL.Vector.permute4x64 vector 27 = reversed) :
    run [reverseVector] (fuel + 2) 0 0 [] frame [.scalar (.v256 vector)] memory =
      run [reverseVector] fuel 0 2 [] frame [.scalar (.v256 reversed)] memory := by
  have evaluated : CIL.evalIntrinsic (.avx2 .permute4x64) [.v256 vector, .i32 27] =
      some (.v256 (CIL.Vector.permute4x64 vector 27)) := rfl
  cil_checked_steps 2 [evaluated]
  change run [reverseVector] fuel 0 2 [] frame
    [.scalar (.v256 (CIL.Vector.permute4x64 vector 27))] memory = _
  rw [reverse]
#print axioms vector_literal_rewrite

open CIL.Extraction in
/-- The three-operand AVX-512 alignment over four unsigned words. -/
private def alignMethod : MethodRef :=
  { owner := .atom intrinsicsScope "System.Runtime.Intrinsics.X86.Avx512F/VL" .classType,
    name := name!"AlignRight64", hasThis := false, genericArity := 0,
    returnType := wordVector 256,
    parameters := [wordVector 256, wordVector 256, .primitive .byte] }

open CIL.Extraction in
/-- The sign bits of the four aligned words supply the branch condition. -/
private def moveMaskMethod : MethodRef :=
  { owner := .atom intrinsicsScope "System.Runtime.Intrinsics.X86.Avx512DQ" .classType,
    name := name!"MoveMask", hasThis := false, genericArity := 0,
    returnType := .primitive .int32, parameters := [wordVector 256] }

/-- Both successors return the aligned vector that supplied the branch condition. -/
@[cil_code] def branchOnAligned : CIL.Method :=
  { profile := { architecture := .x64, avx512F := true, avx512FVL := true, avx512DQ := true },
    locals := [], returnsValue := true,
    code := [.ldarg 0, .call zeroMethod, .ldc_i4 3#32, .call alignMethod, .dup,
      .call moveMaskMethod, .brtrue 8, .ret, .ret] }
cil_runtime_models branchOnAligned

open CIL.Vector in
/-- A single lane lemma rewrites the branch fact and the result on both paths. -/
theorem aligned_zero_rewrite (program : CIL.Program) (index : Nat)
    (found : program[index]? = some branchOnAligned) (frame : Frame) (memory : Memory)
    (first second third fourth : CIL.W64) :
    ∃ fuel result returned, run program fuel index 0
      [.scalar (.v256 (pack256 first second third fourth))] frame [] memory =
        .ok (result, returned) ∧ returned = [.scalar (.v256 (pack256 0 first second third))] := by
  cil_contract_steps [found]
  split <;> rename_i condition
  all_goals
    rw [avx512_incoming] at condition
    cil_contract_steps [found]
    rw [avx512_incoming]
#print axioms aligned_zero_rewrite

open CIL.Vector in
/-- A hand-written zero operand admits the same rewrite as a stepped Vector256.Zero. -/
theorem explicit_zero_rewrite (a b c d : CIL.W64) :
    CIL.evalIntrinsic (.avx512 .alignRight64)
      [.v256 (pack256 a b c d), .v256 0, .i32 3#32] =
      some (.v256 (pack256 0 a b c)) := by
  simp only [cil_eval]
  rw [avx512_incoming]
#print axioms explicit_zero_rewrite

/-- The literal exposed by evaluation matches a consumer's pattern at every vector width. -/
theorem vector_zero_literals (accept : Option CIL.Value → Prop)
    (small : accept (some (.v128 0#128))) (medium : accept (some (.v256 0#256)))
    (large : accept (some (.v512 0#512))) :
    accept (CIL.evalIntrinsic (.vector (.zero 128)) []) ∧
    accept (CIL.evalIntrinsic (.vector (.zero 256)) []) ∧
    accept (CIL.evalIntrinsic (.vector (.zero 512)) []) := by
  simp only [cil_eval]
  guard_target =ₛ accept (some (.v128 0#128)) ∧ accept (some (.v256 0#256)) ∧
    accept (some (.v512 0#512))
  exact ⟨small, medium, large⟩
#print axioms vector_zero_literals

open CIL.Extraction in
/-- The closed Unsafe.BitCast from the fixture's 32-byte aggregate to Vector256<UInt64>. -/
private def bytesToVector : MethodRef :=
  let source := TypeExpr.aggregate "Fixture::Bytes" 0
  let target := wordVector 256
  { owner := unsafeOwner, name := name!"BitCast", hasThis := false, genericArity := 2,
    methodArguments := [source, target], parameters := [source], returnType := target }

/-- An aggregate is reinterpreted as a vector and compared with zero before a narrow return. -/
@[cil_code] def aggregateZero : CIL.Method :=
  {
  declared := { returnType := .primitive .boolean },
  environment := {
    rawLayouts := [{ identity := "Fixture::Bytes", explicit := true, packing := 1,
                     declaredSize := 32, fields := [] }]
    layouts := #[⟨{ size := 32, fields := [] }, 1, []⟩] },
  locals := [], returnsValue := true, code := [.ldobj (.aggregate "Fixture::Bytes" 0),
    .call bytesToVector,
    .call zeroMethod, .call (equalityMethod 256), .ret] }
cil_runtime_models aggregateZero

/-- Snapshot map rewrites and symbolic intrinsic results remain usable after checked stepping. -/
theorem aggregate_boolean_return (memory : Memory) (frame : Frame) (input : Reference)
    (byte : Nat → BitVec 8)
    (loaded : read memory input 32 1 = .ok ((List.range 32).map byte)) :
    run [aggregateZero] 5 0 0 [] frame [.reference (.address input)] memory =
      .ok (leaveFrame frame memory,
        [.scalar (.i32 (if BitVec.ofNat 256 (byteNumber ((List.range 32).map byte)) = 0
          then 1 else 0))]) := by
  cil_checked_steps [loaded]
#print axioms aggregate_boolean_return

/-- A vector comparison returns its scalar Boolean through the narrow return instruction. -/
@[cil_code] def equalVector : CIL.Method :=
  {
  declared := { returnType := .primitive .boolean },
  locals := [], returnsValue := true,
    code := [.call (equalityMethod 128), .ret] }
cil_runtime_models equalVector

/-- An intrinsic's private result helper does not obstruct a symbolic scalar return. -/
theorem vector_boolean_return (memory : Memory) (frame : Frame) (left right : BitVec 128) :
    run [equalVector] 2 0 0 [] frame [.scalar (.v128 right), .scalar (.v128 left)] memory =
      .ok (leaveFrame frame memory, [.scalar (.i32 (if left = right then 1 else 0))]) := by
  cil_checked_steps []
#print axioms vector_boolean_return

/-- A supplied checked conversion remains an opaque premise of a single instruction proof. -/
theorem checked_conversion_result (body : CIL.Method) (frame : Frame) (memory : Memory)
    (input : CIL.W64)
    (calculated : CIL.convertInteger 32 false true (.i64 input) =
      .ok (.i32 (BitVec.ofNat 32 input.toNat))) :
    step body (.conv_ovf_un .u4) 0 [] frame [.scalar (.i64 input)] memory =
      .ok (.next 1 [.scalar (.i32 (BitVec.ofNat 32 input.toNat))] frame memory) := by
  cil_checked_step [calculated]
#print axioms checked_conversion_result

/-- A fact about a 64-bit signed range drives the conversion to the native `int` target. -/
theorem native_conversion_result (body : CIL.Method) (frame : Frame) (memory : Memory)
    (input : CIL.W64)
    (calculated : CIL.convertInteger 64 true true (.i64 input) = .ok (.i64 input)) :
    step body (.conv_ovf_un .i) 0 [] frame [.scalar (.i64 input)] memory =
      .ok (.next 1 [.scalar (.i64 input)] frame memory) := by
  cil_checked_step [calculated]
#print axioms native_conversion_result

/-- A two-word aggregate argument is described independently of any callee body. -/
def pairView (reference : Reference) : ArgumentView := ⟨reference, 16⟩

/-- The checked call that accepts the output byref before the two field reads. -/
private def skipWord : CIL.Extraction.MethodRef :=
  let word := CIL.Extraction.TypeExpr.primitive .uint64
  { owner := CIL.Extraction.unsafeOwner, name := name!"SkipInit", hasThis := false,
    genericArity := 1, parameters := [.byref word], methodArguments := [word], returnType := .void }

private def pairEnvironment : CIL.LayoutEnvironment :=
  { rawLayouts := [
      { identity := "Pair", explicit := false, packing := 0, declaredSize := 0,
        fields := [{ type := .unsigned64 }, { type := .unsigned64 }] }]
    layouts := #[⟨⟨16, [⟨0, 8, false⟩, ⟨8, 8, false⟩]⟩, 8, []⟩] }

private def low : CIL.Extraction.FieldRef :=
  { owner := .aggregate "Pair" 0, index := 0, name := name!"Low",
    type := .primitive .uint64 }

private def high : CIL.Extraction.FieldRef := { low with index := 1, name := name!"High" }

cil_field_shape pairEnvironment low
cil_field_shape pairEnvironment high

/-- Both source fields are loaded before any output could overwrite them. -/
@[cil_code] def readPair : CIL.Method :=
  { environment := pairEnvironment, locals := [], returnsValue := true, code := [.ldarg 2, .call skipWord {},
      .ldarg 0, .ldfld low, .ldarg 1, .ldfld high, .add, .ret] }

cil_instruction_equations Tests.PublicProofSurface.readPair
cil_runtime_models Tests.PublicProofSurface.readPair

/-- Named call validity supplies field reads even when output aliases an entire input. -/
theorem overlapping_fields (memory : Memory) (left right : Reference)
    (call : ValidCall memory [pairView left, pairView right] [pairView left]) :
    WP (Execution (fun fuel => invoke [readPair] fuel 0
      [.reference (.address left), .reference (.address right), .reference (.address left)]
      memory))
      (fun (final, values) => final = memory.enterActivation ∧ values = [.scalar (.i64
        ((pairView left).word memory 0 + (pairView right).word memory 8))]) := by
  cil_contract_steps []
  exact ⟨rfl, rfl⟩
#print axioms overlapping_fields

/-- A helper initializes one private word while the caller retains a vector snapshot. -/
theorem mixed_local_snapshot {caller current final : Memory} {word vector : Reference}
    {known : Nat → Option CIL.Value} {value : CIL.W64} {saved : BitVec 256}
    (context : LoopFrame [] caller current [.word64, .vector256]
      [.bytes .word64 word, .bytes .vector256 vector] known)
    (remembered : known 1 = some (.v256 saved))
    (confined : Confined [(word, 8)] current final) (formed : final.WellFormed)
    (loaded : read final word 8 1 = .ok (numberBytes value.toNat 8))
    (body : CIL.Method) (pc : Nat) (arguments stack : List Value) :
    step body (.ldloc 1) pc arguments
      { activation := 0, locals := [.bytes .word64 word, .bytes .vector256 vector], owned := [] }
      stack final = .ok (.next (pc + 1) (.scalar (.v256 saved) :: stack)
        { activation := 0, locals := [.bytes .word64 word, .bytes .vector256 vector], owned := [] }
        final) := by
  have updated := context.after_local_write 0 .word64 word (.i64 value) value.toNat
    rfl confined formed rfl loaded
  have retained : rememberLocal known 0 (localResult .word64 (.i64 value)) 1 =
      some (.v256 saved) := remembered
  exact updated.snapshots.load (.v256 saved) retained
#print axioms mixed_local_snapshot

/-- One reusable arithmetic prefix adds one to the top word. -/
def incrementCode : List CIL.Instruction := [.ldc_i4 1, .add]

/-- A placed segment computes its stack value through the shared checked stepper. -/
theorem increment_segment {program : CIL.Program} {method start : Nat} {body : CIL.Method}
    (found : program[method]? = some body) (placed : CodeAt body start incrementCode)
    (arguments : List Value) (frame : Frame) (memory : Memory) (value : CIL.W32) :
    Segment program method start (start + 2)
      (SegmentState.exact arguments ⟨frame, [.scalar (.i32 value)], memory⟩)
      (SegmentState.exact arguments ⟨frame, [.scalar (.i32 (value + 1))], memory⟩) := by
  cil_segment 2 [found, placed, incrementCode]
#print axioms increment_segment

/-- Repeated code composes existing segment proofs without expanding their instructions again. -/
theorem repeated_segment {program : CIL.Program} {method : Nat} {body : CIL.Method}
    (found : program[method]? = some body) (placed : CodeAt body 0 (incrementCode ++ incrementCode))
    (arguments : List Value) (frame : Frame) (memory : Memory) (value : CIL.W32) :
    Segment program method 0 4
      (SegmentState.exact arguments ⟨frame, [.scalar (.i32 value)], memory⟩)
      (SegmentState.exact arguments ⟨frame, [.scalar (.i32 (value + 1 + 1))], memory⟩) := by
  exact (increment_segment found placed.append_left arguments frame memory value).trans
    (increment_segment found placed.append_right arguments frame memory (value + 1))
#print axioms repeated_segment

/-- A countdown body has one return and one continuing edge. -/
@[cil_code] def countdown : CIL.Method :=
  { locals := [], returnsValue := true,
    code := [.dup, .brfalse 5, .ldc_i4 1, .sub, .br 0, .ret] }

/-- The checked continuing path retains the exact stack expression at the loop head. -/
theorem loop_cutpoint (memory : Memory) (frame : Frame) (value : CIL.W32)
    (nonzero : value ≠ 0) :
    LoopReaches [countdown] 0 []
      ⟨1, frame, [.scalar (.i32 value), .scalar (.i32 value)], memory⟩
      ⟨0, frame, [.scalar (.i32 (value - 1))], memory⟩ := by
  cil_loop_steps [nonzero]
#print axioms loop_cutpoint

/-- A method with a byte-backed local and a by-value aggregate parameter home. -/
@[cil_code] def aggregateParamBody : CIL.Method :=
  { locals := [.i64 0], localKinds := [.word64],
    parameterHomes := [(0, .aggregate 16)],
    returnsValue := true, code := [.ldloc 0, .ret] }

bind_entry aggregateParamEntry (memory : Memory) (wellFormed : memory.WellFormed)
    (bytes : List (BitVec 8)) (bytesLen : bytes.length = 16) :=
  aggregateParamBody with [.scalar (.aggregate bytes)] from memory
  allocating wellFormed simplifying [bytesLen]

/-- `bind_entry ... allocating` is available from `import CIL`, supports by-value aggregate
    parameter homes, and exports `wellFormed`, `writableHomes`, and `completeHomes`. -/
theorem allocating_entry_exports (memory : Memory) (wellFormed : memory.WellFormed)
    (bytes : List (BitVec 8)) (bytesLen : bytes.length = 16) :
    ∃ home0 home1 entered,
      enterFrame aggregateParamBody [.scalar (.aggregate bytes)] memory =
        .ok (aggregateParamEntry.frame memory home0 home1, entered) ∧
      entered.WellFormed ∧
      CompleteWritableHomes entered memory.nextIdentity [.word64, .aggregate 16]
        [.bytes .word64 home0, .bytes (.aggregate 16) home1] := by
  obtain ⟨home0, home1, entered, entry⟩ :=
    aggregateParamEntry.checked memory wellFormed bytes bytesLen
  exact ⟨home0, home1, entered, entry.setup, entry.wellFormed, entry.completeHomes⟩
#print axioms allocating_entry_exports

/-- A method with 40 byte-backed locals, more than one list-literal chunk of the frame holds. -/
@[cil_code] def manyLocalsBody : CIL.Method :=
  { locals := [
      .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0,
      .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0,
      .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0,
      .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0],
    localKinds := [
      .word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64,
      .word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64,
      .word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64,
      .word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64, .word64],
    returnsValue := true, code := [.ldloc 39, .ret] }

set_option maxRecDepth 10000 in
bind_entry manyLocalsEntry (memory : Memory) (wellFormed : memory.WellFormed) :=
  manyLocalsBody with [] from memory allocating wellFormed

/-- `bind_entry ... allocating` exports `completeHomes` however many locals the frame has. -/
theorem many_locals_complete_homes (memory : Memory) (wellFormed : memory.WellFormed) :
    ∃ entered slots,
      CompleteWritableHomes entered memory.nextIdentity (List.replicate 40 .word64) slots := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, entered, entry⟩ :=
    manyLocalsEntry.checked memory wellFormed
  exact ⟨entered, _, entry.completeHomes⟩
#print axioms many_locals_complete_homes

/-- A method with mixed byte-backed and reference locals reads a caller field and returns it. -/
@[cil_code] def mixedAllocRead : CIL.Method :=
  { environment := pairEnvironment,
    locals := [.i64 0, .nullRef], localKinds := [.word64, .reference],
    returnsValue := true,
    code := [.ldarg 0, .ldfld low, .ret] }

cil_instruction_equations Tests.PublicProofSurface.mixedAllocRead

/-- `cil_contract_steps` enters a mixed allocating frame and preserves caller `ValidCall` facts. -/
theorem contract_steps_mixed_allocating (memory : Memory) (left : Reference)
    (call : ValidCall memory [pairView left] []) :
    WP (Execution (fun fuel => invoke [mixedAllocRead] fuel 0
      [.reference (.address left)] memory))
      (fun (_, values) => values = [.scalar (.i64 ((pairView left).word memory 0))]) := by
  cil_contract_steps []
  rfl
#print axioms contract_steps_mixed_allocating

end Tests.PublicProofSurface
