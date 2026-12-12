import CIL.Extraction.Features

set_option maxRecDepth 4096

namespace Tests.FeatureEvidence
open CIL CIL.Extraction

private def intType : TypeExpr := .primitive .int32
private def getter : CallSite := {
  declared := { convention := 0, returnType := .primitive .boolean },
  method := {
    owner := .atom intrinsicsScope "System.Runtime.Intrinsics.X86.Sse2" .classType,
    name := name!"get_IsSupported", hasThis := false, genericArity := 0,
    returnType := .primitive .boolean,
    parameters := [] },
  name := "get_IsSupported", target := .external
    s!"{intrinsicsScope}::System.Boolean System.Runtime.Intrinsics.X86.Sse2::get_IsSupported()",
  typeArguments := [],
  parameterCount := 0, returnsValue := true }
private def intrinsic (owner name : String) : CallSite :=
  { getter with
    method.owner := .atom intrinsicsScope ("System.Runtime.Intrinsics." ++ owner) .classType
    method.name := (MetadataName.ofBytes? (name.toUTF8.toList.map UInt8.toNat)).getD ⟨0⟩
    name, target := .external s!"{intrinsicsScope}::System.Boolean System.Runtime.Intrinsics.\
      {owner}::{name}()" }

-- Each getter binds to its own flag; Vector128 has no IsSupported.
example : platformGetterModel (intrinsic "X86.X86Base/X64" "get_IsSupported") =
    some (.feature .x86Base64) := by
  decide +kernel
example : platformGetterModel (intrinsic "Vector128" "get_IsHardwareAccelerated") =
    some (.feature .vector128Accelerated) := by decide +kernel
example : platformGetterModel (intrinsic "Vector128" "get_IsSupported") = none := by decide +kernel
example : platformGetterModel (intrinsic "Vector512" "get_IsHardwareAccelerated") =
    some (.feature .vector512Accelerated) := by decide +kernel
example : FeatureProfile.scalar.evaluate .vector512Accelerated = false := rfl
-- Every x86 ISA class derives from X86Base, and X86Base.X64 exists only on x64.
example : ¬ ({ architecture := .x64, bmi2 := true } : FeatureProfile).Valid := by decide
example : ¬ ({ architecture := .x64, bmi2 := true, x86Base64 := true } : FeatureProfile).Valid := by decide
example : ¬ ({ architecture := .arm64, x86Base64 := true } : FeatureProfile).Valid := by decide
example : ¬ ({ architecture := .arm64, vector128Accelerated := true } : FeatureProfile).Valid := by decide
-- .NET 11 x64 reports SSE2 only with SSSE3, SSE4.1 and SSE4.2; EnableHWIntrinsic=0 turns all off.
/-- An x64 process with SSE2 and without SSSE3, SSE4.1 and SSE4.2, which .NET 11 never starts. -/
private def belowBaseline : FeatureProfile := {
  architecture := .x64, x86Base64 := true, sse2 := true, vector128Accelerated := true }
example : ¬ belowBaseline.Valid := by decide
example : ({ architecture := .x64 } : FeatureProfile).Valid := by decide

private def v3 : FeatureProfile := {
  architecture := .x64, x86Base64 := true, sse2 := true, ssse3 := true, sse41 := true, sse42 := true
  avx := true, avx2 := true, bmi1 := true, bmi2 := true, vector128Accelerated := true, vector256Accelerated := true }
example : v3.Valid := by decide
example : { v3 with vector256Accelerated := false }.Valid := by decide
example : ¬ { v3 with bmi1 := false }.Valid := by decide
example : ¬ { v3 with bmi2 := false }.Valid := by decide
example : ¬ { v3 with sse42 := false }.Valid := by decide
example : ¬ { v3 with avx512F := true, avx512FVL := true }.Valid := by decide
example : ({ architecture := .arm64, armBase64 := true, advSimd := true, vector128Accelerated := true } : FeatureProfile).Valid := by decide
example : ¬ ({ architecture := .arm64, armBase64 := true } : FeatureProfile).Valid := by decide
example : ¬ ({ architecture := .arm64, vector256Accelerated := true } : FeatureProfile).Valid := by decide
-- Vector512 acceleration requires the AVX-512 group, which neither v3 nor ARM64 has.
example : ¬ { v3 with vector512Accelerated := true }.Valid := by decide
example : ¬ ({ architecture := .arm64, vector512Accelerated := true } : FeatureProfile).Valid := by decide
example : { v3 with avx512F := true, avx512FVL := true, avx512DQ := true, avx512DQVL := true,
    vector512Accelerated := true }.Valid := by decide
-- One preferred vector width gates both, so Vector512 acceleration needs Vector256 acceleration.
example : ¬ { v3 with avx512F := true, avx512FVL := true, avx512DQ := true, avx512DQVL := true,
    vector256Accelerated := false, vector512Accelerated := true }.Valid := by decide

private def raw (code : List RawInstruction) (locals : List TypeExpr := [])
    (returnType : TypeExpr := intType) : RawMethod := {
  token := 1, owner := "Fixture", hasThis := false, explicitThis := false,
  callingConvention := 0, attributes := 0, implementation := 0,
  returnType, parameters := [], locals, initLocals := true, maxStack := 8,
  genericParameters := [], code }
private def i (opcode : Nat) (operand : RawOperand := .none) : RawInstruction := ⟨0, opcode, operand⟩
private def state (stack : List (Option W32)) (locals : List (Nat × W32) := []) :
    Option FeatureState :=
  some ⟨stack, locals⟩
private def branchRaw := raw [i 40 (.call getter), i 45 (.target 4), i 22, i 42, i 23, i 42]
private def branchStates : FeatureCertificate := [state [], state [some 0], state [], state [some 0], none, none]
private def branchCode : List Instruction :=
  [.call getter.method {}, .brtrue 4, .ldc_i4 0, .ret, .unadmitted 23, .unadmitted 42]
private def branchMask := [true, true, true, true, false, false]

example : FeatureFlowValid #[] (fun _ => none) (fun _ => none)
    branchRaw .scalar branchStates branchMask branchCode := by decide
-- A forged incoming constant cannot justify deleting the actual fallthrough.
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none)
    branchRaw .scalar (branchStates.set 1 (state [some 1]))
    branchMask branchCode := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) branchRaw .scalar
    (branchStates.set 2 none)
    (branchMask.set 2 false) (branchCode.set 2 (.unadmitted 22)) := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) branchRaw .scalar branchStates
    branchMask
    (branchCode.set 0 (.call (intrinsic "X86.Avx2" "get_IsSupported").method)) := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) branchRaw .scalar branchStates
    branchMask
    (branchCode.set 1 (.brtrue 5)) := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none)
    branchRaw .scalar (branchStates.set 0 (state [none]))
    branchMask branchCode := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none)
    branchRaw .scalar branchStates (branchMask.set 0 false)
    branchCode := by decide

-- A backedge changes a local from zero to one. The join must forget the constant,
-- so the branch keeps both successors even though the first iteration is false.
private def loopRaw := raw
  [i 22, i 10, i 6, i 22, i 51 (.target 8), i 23, i 10, i 43 (.target 2), i 42] [intType] .void
private def loopStates : FeatureCertificate := [state [] [], state [some 0] [],
  state [] [], state [none] [], state [some 0, none] [],
  state [] [], state [some 1] [],
  state [] [(0, 1)], state [] []]
private def loopCode : List Instruction :=
  [.ldc_i4 0, .stloc 0, .ldloc 0, .ldc_i4 0, .bne_un 8, .ldc_i4 1, .stloc 0, .br 2, .ret]
example : FeatureFlowValid #[] (fun _ => none) (fun _ => none) loopRaw .scalar loopStates
    (List.replicate 9 true) loopCode := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none)
    loopRaw .scalar (loopStates.set 2 (state [] [(0, 0)]))
    (List.replicate 9 true) loopCode := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) loopRaw .scalar
    (loopStates.set 8 none)
    [true, true, true, true, true, true, true, true, false]
    (loopCode.set 8 (.unadmitted 42)) := by decide
-- Taking a local's address anywhere invalidates constant facts for that local.
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none)
    { loopRaw with code := loopRaw.code ++ [i 18 (.local 0)] }
    .scalar (loopStates ++ [none]) ((List.replicate 9 true) ++ [false])
    (loopCode ++ [.unadmitted 18]) := by decide

-- A state no edge reaches is checked for its shape alone: its known facts must name each local
-- once, by increasing index, below the local count, with a word the local's type admits.
private def boolType : TypeExpr := .primitive .boolean
private def deadRaw := raw [i 22, i 10, i 42, i 6, i 38, i 42] [intType, boolType] .void
private def deadStates (facts : List (Nat × W32)) : FeatureCertificate :=
  [state [], state [some 0], state [] [(0, 0)], state [] facts, state [some 0], state []]
private def deadCode : List Instruction := [.ldc_i4 0, .stloc 0, .ret, .ldloc 0, .pop, .ret]
example : FeatureFlowValid #[] (fun _ => none) (fun _ => none) deadRaw .scalar
    (deadStates [(0, 0), (1, 1)])
    (List.replicate 6 true) deadCode := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) deadRaw .scalar
    (deadStates [(1, 1), (0, 0)])
    (List.replicate 6 true) deadCode := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) deadRaw .scalar
    (deadStates [(0, 0), (0, 0)])
    (List.replicate 6 true) deadCode := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) deadRaw .scalar
    (deadStates [(0, 0), (2, 1)])
    (List.replicate 6 true) deadCode := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) deadRaw .scalar
    (deadStates [(0, 0), (1, 2)])
    (List.replicate 6 true) deadCode := by decide
-- The entry state has no known fact.
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) deadRaw .scalar
    ((deadStates [(0, 0)]).set 0 (state [] [(0, 0)])) (List.replicate 6 true) deadCode := by decide
-- Loading or storing a local the method does not have is rejected.
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none)
    (raw [i 17 (.local 2), i 38, i 42] [intType] .void) .scalar
    [state [], state [none], state []] (List.replicate 3 true) [.ldloc 2, .pop, .ret] := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none)
    (raw [i 22, i 19 (.local 2), i 42] [intType] .void) .scalar
    [state [], state [some 0], state []] (List.replicate 3 true) [.ldc_i4 0, .stloc 2, .ret] := by
  decide

private def switchRaw := raw [i 2, i 69 (.targets [4, 6]), i 23, i 42, i 24, i 42, i 25, i 42]
private def switchStates : FeatureCertificate := [state [], state [none], state [], state [some 1],
  state [], state [some 2], state [], state [some 3]]
private def switchCode : List Instruction :=
  [.ldarg 0, .switch [4, 6], .ldc_i4 1, .ret, .ldc_i4 2, .ret, .ldc_i4 3, .ret]
example : FeatureFlowValid #[] (fun _ => none) (fun _ => none) switchRaw .scalar switchStates
    (List.replicate 8 true) switchCode := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) switchRaw .scalar
    (switchStates.set 6 none)
    [true, true, true, true, true, true, false, true] (switchCode.set 6 (.unadmitted 25)) := by
  decide

-- Bitwise feature expressions preserve exact int32 words, including negative
-- constants. Unknown operands remain unknown; ceq never guesses equality.
example : featureTransfer #[] branchRaw .scalar (i 95) ⟨[some 3, some 1], []⟩ = some ⟨[some 1], []⟩ := by decide
example : featureTransfer #[] branchRaw .scalar (i 96) ⟨[some 2, some 1], []⟩ = some ⟨[some 3], []⟩ := by decide
example : featureTransfer #[] branchRaw .scalar (i 97) ⟨[some 1, some 1], []⟩ = some ⟨[some 0], []⟩ := by decide
example : featureTransfer #[] branchRaw .scalar (i 65025) ⟨[some 1, some 1], []⟩ = some ⟨[some 1], []⟩ := by decide
example : featureTransfer #[] branchRaw .scalar (i 65025) ⟨[none, some 1], []⟩ = some ⟨[none], []⟩ := by decide
example : featureTransfer #[] branchRaw .scalar (i 95) ⟨[], []⟩ = none := by decide
-- Native operand normalization does not change a binary branch destination.
example : featureOpMatches #[] branchRaw (i 48 (.target 2)) (.bgt 2) = true := by decide
example : featureOpMatches #[] branchRaw (i 48 (.target 2)) (.bgt 3) = false := by decide

-- A stack-changing replacement for nop used to forge the value at a following
-- branch while the raw-body analysis still justified pruning its taken edge.
private def nopRaw := raw [i 22, i 0, i 45 (.target 5), i 22, i 42, i 23, i 42]
private def nopStates : FeatureCertificate := [state [], state [some 0], state [some 0],
  state [], state [some 0], none, none]
private def nopCode : List Instruction :=
  [.ldc_i4 0, .nop, .brtrue 5, .ldc_i4 0, .ret, .unadmitted 23, .unadmitted 42]
example : FeatureFlowValid #[] (fun _ => none) (fun _ => none) nopRaw .scalar nopStates
    [true, true, true, true, true, false, false] nopCode := by decide
example : ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) nopRaw .scalar nopStates
    [true, true, true, true, true, false, false]
    (nopCode.set 1 (.ldc_i4 1)) := by decide
example : featureOpMatches #[] loopRaw (i 0) (.stloc 0) = false := by decide
example : featureOpMatches #[] loopRaw (i 38) (.stloc 0) = false := by decide
example : featureOpMatches #[] loopRaw (i 0) (.bgt 7) = false := by decide
example : featureOpMatches #[] loopRaw (i 0) (.ret) = false := by decide
example : featureOpMatches #[] loopRaw (i 33 (.integer 0)) (.ldloca 0) = false := by decide
example : featureOpMatches #[] loopRaw (i 10) (.stloc 1) = false := by decide
example : featureOpMatches #[] loopRaw (i 18 (.local 0)) (.ldloca 1) = false := by decide
example : featureOpMatches #[] loopRaw (i 122) (.pop) = false := by decide
example : featureOpMatches #[] loopRaw (i 65050) (.nop) = false := by decide
example : featureOpMatches #[] loopRaw (i 220) (.nop) = false := by decide
example : featureOpMatches #[] loopRaw (i 65041) (.pop) = false := by decide
example : featureOpMatches #[] loopRaw (i 39) (.nop) = false := by decide
-- Unknown-result operations still have to preserve the rest of the stack.
example : featureOpMatches #[] branchRaw (i 88) (.add) = true := by decide
example : featureOpMatches #[] branchRaw (i 88) (.nop) = false := by decide
-- A Boolean local that is never addressed is eligible for constant facts; its load and store bind
-- to the plain instructions at its own index, since the slot's kind does the narrowing.
private def booleanRaw := raw [i 6, i 10] [.primitive .boolean] .void
example : featureOpMatches #[] booleanRaw (i 6) (.ldloc 0) = true := by decide +kernel
example : featureOpMatches #[] booleanRaw (i 10) (.stloc 0) = true := by decide +kernel
example : featureOpMatches #[] booleanRaw (i 6) (.ldloc 1) = false := by decide +kernel
example : featureOpMatches #[] booleanRaw (i 10) (.ldloc 0) = false := by decide +kernel
example : featureOpMatches #[] booleanRaw (i 6) (.stloc 0) = false := by decide +kernel
-- Taking the address of a span local or of a span argument binds only the address instruction of
-- the same local or argument, whose step pushes the span's view; a load in its place is rejected.
private def spanRaw := raw [i 18 (.local 0), i 15 (.argument 0)]
  [.apply (.constructor runtimeScope "System.Span`1") (.primitive .uint32)] .void
example : featureOpMatches #[] spanRaw (i 18 (.local 0)) (.ldloca 0) = true := by decide +kernel
example : featureOpMatches #[] spanRaw (i 18 (.local 0)) (.ldloc 0) = false := by decide +kernel
example : featureOpMatches #[] spanRaw (i 15 (.argument 0)) (.ldarga 0) = true := by
  decide +kernel
example : featureOpMatches #[] spanRaw (i 15 (.argument 0)) (.ldarga 1) = false := by
  decide +kernel
example : featureOpMatches #[] spanRaw (i 15 (.argument 0)) (.ldloca 1) = false := by
  decide +kernel
example : featureOpMatches #[] spanRaw (i 15 (.argument 0)) (.ldarg 0) = false := by decide +kernel
-- An argument store binds only `starg` of the same argument, not a store to its home slot.
example : featureOpMatches #[] spanRaw (i 16 (.argument 0)) (.starg 0) = true := by decide +kernel
example : featureOpMatches #[] spanRaw (i 16 (.argument 0)) (.stloc 1) = false := by decide +kernel
example : featureOpMatches #[] spanRaw (i 16 (.argument 0)) (.starg 1) = false := by decide +kernel
example : emittedFeatureEffect (.cpblk 8) false = some (3, 0) := by decide
example : emittedFeatureEffect (.newobj (.arity 2)) false = some (2, 1) := by decide
/-- Indexed facts retain boolean bounds, exact type identity, address exclusions and absence. -/
theorem indexed_local_eligibility :
    let types := [intType, .primitive .boolean,
      .atom "Wrong.Runtime" "System.Int32" .valueType, .byref intType]
    let locals := FeatureLocalIndex.ofRaw (raw [i 18 (.local 0), i 65037 (.local 3)] types)
    locals.eligible 0 (some 1) = false ∧ locals.eligible 0 none = true ∧
    locals.eligible 1 (some 0) = true ∧ locals.eligible 1 (some 1) = true ∧
    locals.eligible 1 (some 2) = false ∧ locals.eligible 2 (some 0) = false ∧
    locals.eligible 3 (some 0) = false ∧ locals.eligible 99 (some 0) = false ∧
    locals.eligible 99 none = true := by decide +kernel
#print axioms indexed_local_eligibility

/-- A malformed address operand neither invents an index nor excludes an unrelated local. -/
theorem indexed_malformed_address :
    let locals := FeatureLocalIndex.ofRaw (raw [i 18 (.integer 0), i 65037 (.local 99)] [intType])
    locals.eligible 0 (some 42) = true ∧ locals.eligible 99 (some 42) = false := by decide +kernel
#print axioms indexed_malformed_address

/-- Signed and unsigned boundary decisions agree in both short and long branch encodings. -/
theorem constant_branch_boundaries :
    ([( -1, 0, [false, false, false, true, true, true, true, true, false, false]),
      (0, -1, [false, true, true, false, false, true, false, false, true, true]),
      (-2147483648, 2147483647,
        [false, false, false, true, true, true, true, true, false, false]),
      (2147483647, -2147483648,
        [false, true, true, false, false, true, false, false, true, true]),
      (-1, -1, [true, true, false, true, false, false, true, false, true, false])] :
        List (Int × Int × List Bool)).all (fun (left, right, expected) =>
          [46, 59].all fun first => (List.range 10).all fun index =>
            featureSuccessors none 2 (i (first + index) (.target 5))
              [some (BitVec.ofInt 32 right), some (BitVec.ofInt 32 left)] ==
                some [if expected[index]?.getD false then 5 else 3]) = true := by decide +kernel
#print axioms constant_branch_boundaries

/-- An unknown operand keeps both comparison edges; no argument fact is guessed. -/
theorem unknown_comparison_edges :
    [46, 59].all (fun first => (List.range 10).all fun index =>
      [([none, some 0] : List (Option W32)), [some 0, none], [none, none]].all fun stack =>
        featureSuccessors none 2 (i (first + index) (.target 5)) stack == some [5, 3]) =
          true := by decide +kernel
#print axioms unknown_comparison_edges

/-- A known signed comparison prunes only its untaken edge in the independent flow certificate. -/
theorem comparison_certificate :
    let body := raw [i 21, i 22, i 50 (.target 5), i 22, i 42, i 23, i 42]
    let facts := [state [], state [some (-1)], state [some 0, some (-1)], none, none,
      state [], state [some 1]]
    let code := [.ldc_i4 (-1), .ldc_i4 0, (.blt 5), .unadmitted 22, .unadmitted 42,
      .ldc_i4 1, .ret]
    FeatureFlowValid #[] (fun _ => none) (fun _ => none)
        body .scalar facts [true, true, true, false, false, true, true] code ∧
    ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none)
        body .scalar facts [true, true, true, false, false, true, true]
      (code.set 2 (.blt_un 5)) ∧
    ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) body .scalar (facts.set 5 none)
      [true, true, true, false, false, false, true] code := by decide +kernel
#print axioms comparison_certificate

/-- Comparison results preserve unknowns and distinguish signed from unsigned ordering. -/
theorem comparison_results :
    ([65025, 65026, 65027, 65028, 65029].zip [0, 0, 1, 1, 0]).all
      (fun (opcode, expected) =>
        featureTransfer #[] (raw []) .scalar (i opcode) ⟨[some 0, some (-1)], []⟩ ==
          some ⟨[some expected], []⟩ &&
        featureTransfer #[] (raw []) .scalar (i opcode) ⟨[none, some (-1)], []⟩ ==
          some ⟨[none], []⟩) = true := by decide +kernel
#print axioms comparison_results

/-- Widening an int32 constant does not create a native-width fact in the int32 domain. -/
theorem widened_comparison_unknown :
    featureTransfer #[] (raw []) .scalar (i 211) ⟨[some (-1)], []⟩ = some ⟨[none], []⟩ ∧
    featureTransfer #[] (raw []) .scalar (i 224) ⟨[some (-1)], []⟩ = some ⟨[none], []⟩ ∧
    featureSuccessors none 2 (i 51 (.target 5)) [none, some (-1)] = some [5, 3] :=
  by decide +kernel
#print axioms widened_comparison_unknown

/-- Switch indices are unsigned int32 values; unknowns preserve every encoded successor. -/
theorem constant_switch_successors :
    featureSuccessors none 1 (i 69 (.targets [4, 6])) [some 0] = some [4] ∧
    featureSuccessors none 1 (i 69 (.targets [4, 6])) [some 1] = some [6] ∧
    featureSuccessors none 1 (i 69 (.targets [4, 4])) [some 1] = some [4] ∧
    featureSuccessors none 1 (i 69 (.targets [4, 6])) [some 2] = some [2] ∧
    featureSuccessors none 1 (i 69 (.targets [4, 6])) [some (-1)] = some [2] ∧
    featureSuccessors none 1 (i 69 (.targets [])) [some 0] = some [2] ∧
    featureSuccessors none 1 (i 69 (.targets [4, 6])) [none] = some [2, 4, 6] :=
  by decide +kernel
#print axioms constant_switch_successors

/-- Unselected switch targets still belong to the method and must match the emitted table. -/
theorem switch_certificate_targets :
    let body := raw [i 22, i 69 (.targets [4, 6]), i 23, i 42, i 24, i 42, i 25, i 42]
    let facts := [state [], state [some 0], none, none, state [], state [some 2], none, none]
    let code := [.ldc_i4 0, .switch [4, 6], .unadmitted 23, .unadmitted 42,
      .ldc_i4 2, .ret, .unadmitted 25, .unadmitted 42]
    let mask := [true, true, false, false, true, true, false, false]
    FeatureFlowValid #[] (fun _ => none) (fun _ => none) body .scalar facts mask code ∧
    ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) body .scalar facts mask
      (code.set 1 (.switch [4, 5])) ∧
    ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none)
        { body with code := body.code.set 1 (i 69 (.targets [4, 100])) }
      .scalar facts mask (code.set 1 (.switch [4, 100])) ∧
    ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) body .scalar (facts.set 4 none)
      (mask.set 4 false)
      (code.set 4 (.unadmitted 24)) := by decide +kernel
#print axioms switch_certificate_targets

/-- An unselected table arm or untaken comparison cannot enter a tail transfer after its prefix. -/
theorem pruned_tail_entry_rejected :
    let tail := [i 65044, i 40 (.call { getter with target := .managed 0 }), i 42]
    let switchBody := raw ([i 22, i 69 (.targets [2, 5]), i 23, i 42] ++ tail)
    let switchFacts := [state [], state [some 0], state [], state [some 1], none, none, none]
    let switchCode := [.ldc_i4 0, .switch [2, 5], .ldc_i4 1, .ret,
      .unadmitted 65044, .unadmitted 40, .unadmitted 42]
    let branchBody := raw ([i 22, i 22, i 51 (.target 6), i 23, i 42] ++ tail)
    let branchFacts := [state [], state [some 0], state [some 0, some 0], state [], state [some 1],
      none, none, none]
    let branchCode := [.ldc_i4 0, .ldc_i4 0, .bne_un 6, .ldc_i4 1, .ret,
      .unadmitted 65044, .unadmitted 40, .unadmitted 42]
    FeatureFlowValid #[] (fun _ => none) (fun _ => none)
      { switchBody with code := switchBody.code.set 1 (i 69 (.targets [2, 4])) }
      .scalar switchFacts [true, true, true, true, false, false, false]
      (switchCode.set 1 (.switch [2, 4])) ∧
    ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) switchBody .scalar switchFacts
      [true, true, true, true, false, false, false] switchCode ∧
    FeatureFlowValid #[] (fun _ => none) (fun _ => none)
        { branchBody with code := branchBody.code.set 2 (i 51 (.target 5)) }
      .scalar branchFacts [true, true, true, true, true, false, false, false]
      (branchCode.set 2 (.bne_un 5)) ∧
    ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) branchBody .scalar branchFacts
      [true, true, true, true, true, false, false, false] branchCode := by decide +kernel
#print axioms pruned_tail_entry_rejected

/-- A switch selector weakened by a backedge cannot retain the first iteration's chosen arm. -/
theorem switch_backedge_weakening :
    let body := raw [i 22, i 10, i 6, i 69 (.targets [4, 7]), i 23, i 10,
      i 43 (.target 2), i 42] [intType] .void
    let facts := [state [] [], state [some 0] [], state [] [], state [none] [],
      state [] [], state [some 1] [], state [] [(0, 1)], state [] []]
    let code := [.ldc_i4 0, .stloc 0, .ldloc 0, .switch [4, 7], .ldc_i4 1, .stloc 0,
      .br 2, .ret]
    FeatureFlowValid #[] (fun _ => none) (fun _ => none) body .scalar facts (List.replicate 8 true)
      code ∧
    ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) body .scalar
      (facts.set 2 (state [] [(0, 0)]))
      (List.replicate 8 true) code ∧
    ¬ FeatureFlowValid #[] (fun _ => none) (fun _ => none) body .scalar (facts.set 7 none)
      [true, true, true, true, true, true, true, false]
      (code.set 7 (.unadmitted 42)) := by decide +kernel
#print axioms switch_backedge_weakening

end Tests.FeatureEvidence
