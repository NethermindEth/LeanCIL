import CIL.Safety.SymbolicExecution
import CIL.SIMD.Evaluation256Lemmas

/-!
# Reusable intrinsic executions

Execution facts for broadcast arithmetic separate instruction dispatch from vector evaluation.
Concrete runtime comparisons instantiate these facts without reducing the interpreter again. Each
method takes the declared signature and layout environment an extraction records. The execution
facts require argument and return storage that preserve complete 64-bit values.
-/

namespace CIL.Safety

set_option maxRecDepth 4096

/-- A binary operation applied to broadcast operands, followed by a call that extracts a lane. -/
@[cil_code] def broadcastBinaryMethod (profile : FeatureProfile) (reference : Extraction.MethodRef)
    (lane : W32) (declared : DeclaredSignature) (environment : LayoutEnvironment) : Method := {
  profile := profile, returnsValue := true, locals := [], declared := declared,
  environment := environment
  code := [.ldarg 0, .call Extraction.broadcast256Method {},
    .ldarg 1, .call Extraction.broadcast256Method {}, .call reference {},
    .ldc_i4 lane, .call Extraction.getElement256Method {}, .ret] }

cil_runtime_models broadcastBinaryMethod

/-- Broadcasting a word does not observe any unspecified bits. -/
theorem checked_broadcast256 (word : W64) :
    checkedIntrinsic (.vector (.create64 256)) [.i64 word] =
      .ok (.v256 (Vector.pack256 word word word word)) := rfl

#print axioms checked_broadcast256

/-- Extracting a valid lane reads the corresponding 64 bits. -/
theorem checked_extract256 (bits : BitVec 256) (lane : W32) (bound : lane.toNat < 4) :
    checkedIntrinsic (.vector (.extract64 256)) [.v256 bits, .i32 lane] =
      .ok (.i64 (Vector.lane64 bits lane.toNat)) := by
  change (match (if lane.toNat < 4 then some (CIL.Value.i64
    (Vector.lane64 bits lane.toNat)) else none) with
    | some value => .ok value | none => .error .invalidState : ExecutionResult CIL.Value) = _
  simp only [if_pos bound]

#print axioms checked_extract256

/-- A broadcast binary method returns the selected lane of its checked intrinsic result. -/
theorem invoke_broadcastBinary {declared : DeclaredSignature} {environment : LayoutEnvironment}
    (profile : FeatureProfile) (operation : AVX2Intrinsic) {reference : Extraction.MethodRef}
    (lane : W32) (left right : W64) (bits : BitVec 256) (memory : Memory)
    (returnStorage : Extraction.declaredNarrow environment.rawLayouts declared.returnType = none)
    (leftStorage : (declared.argumentType 0).bind
      (Extraction.declaredNarrow environment.rawLayouts) = none)
    (rightStorage : (declared.argumentType 1).bind
      (Extraction.declaredNarrow environment.rawLayouts) = none)
    (resolved : Extraction.runtimeModel environment .call reference =
      some (.intrinsic (.avx2 operation) 2))
    (available : profile.avx2 = true) (bound : lane.toNat < 4)
    (evaluated : checkedIntrinsic (.avx2 operation)
      [.v256 (Vector.pack256 left left left left),
        .v256 (Vector.pack256 right right right right)] = .ok (.v256 bits)) :
    invoke [broadcastBinaryMethod profile reference lane declared environment] 256 0
      [.scalar (.i64 left), .scalar (.i64 right)] memory =
      .ok (memory.enterActivation, [.scalar (.i64 (Vector.lane64 bits lane.toNat))]) := by
  cil_checked_steps [returnStorage, Method.returnNarrow, Method.argumentAccess, List.findIdx?_nil,
    leftStorage, rightStorage, available, evaluated, checked_broadcast256,
    checked_extract256 bits lane bound]

#print axioms invoke_broadcastBinary

/-- Every in-range lane of a broadcast holds the original word. -/
theorem lane_broadcast256 (word : W64) (lane : Nat) (bound : lane < 4) :
    Vector.lane64 (Vector.pack256 word word word word) lane = word := by
  have cases : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> simp

#print axioms lane_broadcast256

/-- A broadcast result permits every valid lane selection without vector computation. -/
theorem invoke_broadcastBinary_word {declared : DeclaredSignature}
    {environment : LayoutEnvironment} (profile : FeatureProfile) (operation : AVX2Intrinsic)
    {reference : Extraction.MethodRef}
    (lane : W32) (left right word : W64) (memory : Memory)
    (returnStorage : Extraction.declaredNarrow environment.rawLayouts declared.returnType = none)
    (leftStorage : (declared.argumentType 0).bind
      (Extraction.declaredNarrow environment.rawLayouts) = none)
    (rightStorage : (declared.argumentType 1).bind
      (Extraction.declaredNarrow environment.rawLayouts) = none)
    (resolved : Extraction.runtimeModel environment .call reference =
      some (.intrinsic (.avx2 operation) 2))
    (available : profile.avx2 = true) (bound : lane.toNat < 4)
    (evaluated : checkedIntrinsic (.avx2 operation)
      [.v256 (Vector.pack256 left left left left),
        .v256 (Vector.pack256 right right right right)] =
        .ok (.v256 (Vector.pack256 word word word word))) :
    invoke [broadcastBinaryMethod profile reference lane declared environment] 256 0
      [.scalar (.i64 left), .scalar (.i64 right)] memory =
      .ok (memory.enterActivation, [.scalar (.i64 word)]) := by
  simpa only [lane_broadcast256 word lane.toNat bound] using
    invoke_broadcastBinary profile operation lane left right _ memory returnStorage leftStorage
      rightStorage resolved available bound evaluated

#print axioms invoke_broadcastBinary_word

/-- AVX2 AND distributes over broadcast lanes. -/
theorem checked_broadcast_and (left right : W64) :
    checkedIntrinsic (.avx2 .band)
      [.v256 (Vector.pack256 left left left left),
        .v256 (Vector.pack256 right right right right)] =
      .ok (.v256 (Vector.pack256 (left &&& right) (left &&& right)
        (left &&& right) (left &&& right))) := by
  change Except.ok (CIL.Value.v256 (_ &&& _)) = _
  rw [Vector.pack256_and]

#print axioms checked_broadcast_and

/-- AVX2 OR distributes over broadcast lanes. -/
theorem checked_broadcast_or (left right : W64) :
    checkedIntrinsic (.avx2 .bor)
      [.v256 (Vector.pack256 left left left left),
        .v256 (Vector.pack256 right right right right)] =
      .ok (.v256 (Vector.pack256 (left ||| right) (left ||| right)
        (left ||| right) (left ||| right))) := by
  change Except.ok (CIL.Value.v256 (_ ||| _)) = _
  rw [Vector.pack256_or]

#print axioms checked_broadcast_or

/-- AVX2 XOR distributes over broadcast lanes. -/
theorem checked_broadcast_xor (left right : W64) :
    checkedIntrinsic (.avx2 .bxor)
      [.v256 (Vector.pack256 left left left left),
        .v256 (Vector.pack256 right right right right)] =
      .ok (.v256 (Vector.pack256 (left ^^^ right) (left ^^^ right)
        (left ^^^ right) (left ^^^ right))) := by
  change Except.ok (CIL.Value.v256 (_ ^^^ _)) = _
  rw [Vector.pack256_xor]

#print axioms checked_broadcast_xor

/-- AVX2 AND-NOT complements the left broadcast operand before intersecting lanes. -/
theorem checked_broadcast_andNot (left right : W64) :
    checkedIntrinsic (.avx2 .andNot)
      [.v256 (Vector.pack256 left left left left),
        .v256 (Vector.pack256 right right right right)] =
      .ok (.v256 (Vector.pack256 ((~~~left) &&& right) ((~~~left) &&& right)
        ((~~~left) &&& right) ((~~~left) &&& right))) := by
  change Except.ok (CIL.Value.v256 ((~~~_) &&& _)) = _
  rw [Vector.pack256_not, Vector.pack256_and]

#print axioms checked_broadcast_andNot

/-- A full-width shift count is held in an opaque local so its high bits stay unspecified. -/
@[cil_code] def broadcastShiftMethod (profile : FeatureProfile) (reference : Extraction.MethodRef)
    (lane : W32) (declared : DeclaredSignature) (environment : LayoutEnvironment) : Method := {
  profile := profile, returnsValue := true, locals := [.v128 0#128], declared := declared,
  environment := environment
  localKinds := [.vector128], opaqueVectorLocals := [0]
  code := [.ldarg 1, .call Extraction.createScalarUnsafeMethod {}, .stloc 0,
    .ldarg 0, .call Extraction.broadcast256Method {}, .ldloc 0,
    .call reference {}, .ldc_i4 lane,
    .call Extraction.getElement256Method {}, .ret] }

cil_runtime_models broadcastShiftMethod

/-- Creating an unsafe scalar vector records only the low lane. -/
theorem checked_scalarUnsafe (word : W64) :
    checkedIntrinsic (.vector .createScalarUnsafe64) [.i64 word] =
      .ok (.v128Low64 word) := rfl

#print axioms checked_scalarUnsafe

/-- Shifting a broadcast returns the selected lane of the checked shift result. -/
theorem invoke_broadcastShift {declared : DeclaredSignature} {environment : LayoutEnvironment}
    (profile : FeatureProfile) (operation : AVX2Intrinsic) {reference : Extraction.MethodRef}
    (lane : W32) (value count word : W64) (memory : Memory)
    (returnStorage : Extraction.declaredNarrow environment.rawLayouts declared.returnType = none)
    (valueStorage : (declared.argumentType 0).bind
      (Extraction.declaredNarrow environment.rawLayouts) = none)
    (countStorage : (declared.argumentType 1).bind
      (Extraction.declaredNarrow environment.rawLayouts) = none)
    (resolved : Extraction.runtimeModel environment .call reference =
      some (.intrinsic (.avx2 operation) 2))
    (available : profile.avx2 = true) (bound : lane.toNat < 4)
    (evaluated : checkedIntrinsic (.avx2 operation)
      [.v256 (Vector.pack256 value value value value), .v128Low64 count] =
        .ok (.v256 (Vector.pack256 word word word word))) :
    invoke [broadcastShiftMethod profile reference lane declared environment] 256 0
      [.scalar (.i64 value), .scalar (.i64 count)] memory =
      .ok (memory.enterActivation, [.scalar (.i64 word)]) := by
  cil_checked_steps [returnStorage, Method.returnNarrow, Method.argumentAccess, List.findIdx?_nil,
    valueStorage, countStorage, available, evaluated, checked_broadcast256, checked_scalarUnsafe,
    checked_extract256, lane_broadcast256, bound, Opaque128Value.value]

#print axioms invoke_broadcastShift

/-- A full-width left shift clears all lanes when the count is at least 64. -/
theorem checked_broadcast_shiftLeft (value count : W64) :
    checkedIntrinsic (.avx2 .shl64Count)
      [.v256 (Vector.pack256 value value value value), .v128Low64 count] =
      .ok (.v256 (let word := if count.toNat >= 64 then 0 else value <<< count.toNat
        Vector.pack256 word word word word)) := by
  change Except.ok (CIL.Value.v256 (Vector.shiftLeftCount64 _ _)) = _
  by_cases large : count.toNat >= 64 <;>
    simp [Vector.shiftLeftCount64, Vector.map256, large] <;> rfl

#print axioms checked_broadcast_shiftLeft

/-- A full-width right shift clears all lanes when the count is at least 64. -/
theorem checked_broadcast_shiftRight (value count : W64) :
    checkedIntrinsic (.avx2 .shr64Count)
      [.v256 (Vector.pack256 value value value value), .v128Low64 count] =
      .ok (.v256 (let word := if count.toNat >= 64 then 0 else value >>> count.toNat
        Vector.pack256 word word word word)) := by
  change Except.ok (CIL.Value.v256 (Vector.shiftRightCount64 _ _)) = _
  by_cases large : count.toNat >= 64 <;>
    simp [Vector.shiftRightCount64, Vector.map256, large] <;> rfl

#print axioms checked_broadcast_shiftRight

/-- An explicit zero operand has the same form as the result of Vector128.Zero. -/
@[cil_eval] theorem vectorZero128 : (0 : BitVec 128) = 0#128 := rfl
#print axioms vectorZero128

/-- An explicit zero operand has the same form as the result of Vector256.Zero. -/
@[cil_eval] theorem vectorZero256 : (0 : BitVec 256) = 0#256 := rfl
#print axioms vectorZero256

/-- An explicit zero operand has the same form as the result of Vector512.Zero. -/
@[cil_eval] theorem vectorZero512 : (0 : BitVec 512) = 0#512 := rfl
#print axioms vectorZero512

attribute [cil_eval]
  CIL.Vector.intrinsic_create128 CIL.Vector.intrinsic_create128_broadcast
  CIL.Vector.intrinsic_create256 CIL.Vector.intrinsic_create256_broadcast
  CIL.Vector.intrinsic_createScalar64_128 CIL.Vector.intrinsic_createScalar64_256
  CIL.Vector.intrinsic_bextr32
  CIL.Vector.intrinsic_sub128 CIL.Vector.intrinsic_add128 CIL.Vector.intrinsic_mul128
  CIL.Vector.intrinsic_lt128 CIL.Vector.intrinsic_slt128 CIL.Vector.intrinsic_eq128
  CIL.Vector.intrinsic_and128 CIL.Vector.intrinsic_or128
  CIL.Vector.intrinsic_xor128 CIL.Vector.intrinsic_not128
  CIL.Vector.intrinsic_zero128 CIL.Vector.intrinsic_ones128 CIL.Vector.intrinsic_equal_all128
  CIL.Vector.intrinsic_extractMSB64_128 CIL.Vector.intrinsic_sum64_128
  CIL.Vector.intrinsic_ashr128
  CIL.Vector.intrinsic_adv_extract CIL.Vector.intrinsic_sse_shift
  CIL.Vector.intrinsic_sse_align CIL.Vector.intrinsic_reinterpret128
  CIL.Vector.intrinsic_extract128
  CIL.Vector.intrinsic_add256 CIL.Vector.intrinsic_sub256 CIL.Vector.intrinsic_mul256
  CIL.Vector.intrinsic_lt256 CIL.Vector.intrinsic_slt256 CIL.Vector.intrinsic_eq256
  CIL.Vector.intrinsic_and256 CIL.Vector.intrinsic_or256
  CIL.Vector.intrinsic_xor256 CIL.Vector.intrinsic_not256
  CIL.Vector.intrinsic_equal_all256 CIL.Vector.intrinsic_extractMSB64_256
  CIL.Vector.intrinsic_sum64_256 CIL.Vector.intrinsic_extract256
  CIL.Vector.intrinsic_reinterpret256
  CIL.Vector.intrinsic_zero256 CIL.Vector.intrinsic_zero512 CIL.Vector.intrinsic_ones256
  CIL.Vector.intrinsic_permute256 CIL.Vector.intrinsic_blend256
  CIL.Vector.intrinsic_avx_blend256 CIL.Vector.intrinsic_align256
  CIL.Vector.intrinsic_ternary256 CIL.Vector.intrinsic_ashr256
  CIL.Vector.intrinsic_movemask256 CIL.Vector.intrinsic_movemask32_256
  CIL.Vector.intrinsic_testz256
  CIL.Vector.intrinsic_avx2_band256 CIL.Vector.intrinsic_avx2_bor256
  CIL.Vector.intrinsic_avx2_bxor256 CIL.Vector.intrinsic_avx2_andNot256
  CIL.Vector.intrinsic_avx2_add256 CIL.Vector.intrinsic_avx2_eq256
  CIL.Vector.intrinsic_avx2_signedgt256
  CIL.Vector.intrinsic_avx2_shl64Count_low CIL.Vector.intrinsic_avx2_shr64Count_low
  CIL.Vector.intrinsic_avx2_shl64Count CIL.Vector.intrinsic_avx2_shr64Count
  CIL.Vector.intrinsic_avx2_shl64 CIL.Vector.intrinsic_avx2_shr64
  CIL.Vector.intrinsic_avx2_multiplyEven32 CIL.Vector.intrinsic_avx2_shuffleBytes256
  CIL.Vector.intrinsic_avx512_ltu64 CIL.Vector.intrinsic_avx512_gtu64
  CIL.Vector.intrinsic_avx512_geu64 CIL.Vector.intrinsic_avx512_ltu512
  CIL.Vector.intrinsic_avx512_gtu512 CIL.Vector.intrinsic_avx512_permuteVar256
  CIL.Vector.intrinsic_avx512dq_movemask64 CIL.Vector.intrinsic_avx512dq_movemask512
  CIL.Vector.intrinsic_avx512dq_mul64

open Lean Meta in
/-- Extract a concrete `Nat` literal from a `CIL.Value.i32` operand regardless of whether it is
    spelled as `OfNat.ofNat n`, `BitVec.ofNat 32 n`, or `BitVec.ofInt 32 (Int.ofNat n)`. -/
private def extractImmediateNat? (arg : Expr) : MetaM (Option Nat) := do
  let a := arg.consumeMData
  unless a.isAppOfArity ``CIL.Value.i32 1 do return none
  let bv := a.appArg!.consumeMData
  if bv.isAppOfArity ``BitVec.ofNat 2 then
    return ← getNatValue? bv.appArg!
  if bv.isAppOfArity ``OfNat.ofNat 3 then
    return ← getNatValue? (bv.getArg! 1)
  if bv.isAppOfArity ``BitVec.ofInt 2 then
    let iv := bv.appArg!.consumeMData
    if iv.isAppOfArity ``Int.ofNat 1 then
      return ← getNatValue? iv.appArg!
    if iv.isAppOfArity ``OfNat.ofNat 3 then
      return ← getNatValue? (iv.getArg! 1)
  return none

open Lean Meta in
/-- Peel a literal `List CIL.Value` expression into an array of its elements. -/
private partial def peelValueList? (e : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  let c := e.consumeMData
  if c.isAppOfArity ``List.nil 1 then some acc
  else if c.isAppOfArity ``List.cons 3 then
    peelValueList? (c.getArg! 2) (acc.push (c.getArg! 1))
  else none

open Lean Meta in
/-- Evaluate immediate-parameterized SIMD intrinsics for any concrete valid immediate
    (`0..bound-1`) by instantiating their generalized `@[cil_eval]` lemmas with a decided
    range proof. -/
simproc [cil_eval] reduceEvalIntrinsicImmediate (CIL.evalIntrinsic _ _) := fun expr => do
  let_expr CIL.evalIntrinsic op argsList := expr | return .continue
  let some args := peelValueList? argsList | return .continue
  let opC := op.consumeMData
  let mkBound (n bound : Nat) : MetaM (Option Expr) := do
    unless n < bound do return none
    return some (← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit n, mkNatLit bound]))
  let applyLemma (thm : Name) (thmArgs : Array Expr) : MetaM Simp.Step := do
    let proof := mkAppN (mkConst thm) thmArgs
    let some (_, _, rhs) := (← instantiateMVars (← inferType proof)).eq? | return .continue
    let typed := mkApp2 (mkConst ``id [Level.zero]) (← mkEq expr rhs) proof
    return .done { expr := rhs, proof? := some typed }
  let matchUnary (ctor : Name) (nBound : Nat) (thm : Name) : MetaM Simp.Step := do
    let #[vArg, immArg] := args | return .continue
    let vC := vArg.consumeMData
    unless vC.isAppOfArity ctor 1 do return .continue
    let some n ← extractImmediateNat? immArg | return .continue
    let some hn ← mkBound n nBound | return .continue
    applyLemma thm #[vC.appArg!, mkNatLit n, hn]
  let matchBinary (ctor : Name) (nBound : Nat) (thm : Name) : MetaM Simp.Step := do
    let #[v1, v2, immArg] := args | return .continue
    let (v1C, v2C) := (v1.consumeMData, v2.consumeMData)
    unless v1C.isAppOfArity ctor 1 && v2C.isAppOfArity ctor 1 do return .continue
    let some n ← extractImmediateNat? immArg | return .continue
    let some hn ← mkBound n nBound | return .continue
    applyLemma thm #[v1C.appArg!, v2C.appArg!, mkNatLit n, hn]
  if opC.isAppOfArity ``CIL.Intrinsic.bmi1 1 &&
      opC.appArg!.consumeMData.isConstOf ``CIL.BMI1Intrinsic.bextr32 then
    let #[vArg, sArg, lArg] := args | return .continue
    let vC := vArg.consumeMData
    unless vC.isAppOfArity ``CIL.Value.i32 1 do return .continue
    let (some s, some l) := (← extractImmediateNat? sArg, ← extractImmediateNat? lArg)
      | return .continue
    let (some hs, some hl) := (← mkBound s 256, ← mkBound l 256) | return .continue
    return ← applyLemma ``CIL.Vector.intrinsic_bextr32
      #[vC.appArg!, mkNatLit s, mkNatLit l, hs, hl]
  if opC.isAppOfArity ``CIL.Intrinsic.vector 1 then
    let inner := opC.appArg!.consumeMData
    if inner.isAppOfArity ``CIL.VectorIntrinsic.ashr64 1 then
      match ← getNatValue? inner.appArg! with
      | some 128 => return ← matchUnary ``CIL.Value.v128 64 ``CIL.Vector.intrinsic_ashr128
      | some 256 => return ← matchUnary ``CIL.Value.v256 64 ``CIL.Vector.intrinsic_ashr256
      | _ => return .continue
    if inner.isAppOfArity ``CIL.VectorIntrinsic.extract64 1 then
      match ← getNatValue? inner.appArg! with
      | some 128 => return ← matchUnary ``CIL.Value.v128 2 ``CIL.Vector.intrinsic_extract128
      | some 256 => return ← matchUnary ``CIL.Value.v256 4 ``CIL.Vector.intrinsic_extract256
      | _ => return .continue
    return .continue
  if opC.isAppOfArity ``CIL.Intrinsic.advSimd 1 &&
      opC.appArg!.consumeMData.isConstOf ``CIL.AdvSimdIntrinsic.extract64 then
    return ← matchBinary ``CIL.Value.v128 2 ``CIL.Vector.intrinsic_adv_extract
  if opC.isAppOfArity ``CIL.Intrinsic.sse 1 then
    let inner := opC.appArg!.consumeMData
    if inner.isConstOf ``CIL.SSEIntrinsic.shiftLeftBytes then
      return ← matchUnary ``CIL.Value.v128 256 ``CIL.Vector.intrinsic_sse_shift
    if inner.isConstOf ``CIL.SSEIntrinsic.alignBytes then
      return ← matchBinary ``CIL.Value.v128 256 ``CIL.Vector.intrinsic_sse_align
    return .continue
  if opC.isAppOfArity ``CIL.Intrinsic.avx 1 &&
      opC.appArg!.consumeMData.isConstOf ``CIL.AVXIntrinsic.blend32 then
    return ← matchBinary ``CIL.Value.v256 256 ``CIL.Vector.intrinsic_avx_blend256
  if opC.isAppOfArity ``CIL.Intrinsic.avx2 1 then
    let inner := opC.appArg!.consumeMData
    if inner.isConstOf ``CIL.AVX2Intrinsic.permute4x64 then
      return ← matchUnary ``CIL.Value.v256 256 ``CIL.Vector.intrinsic_permute256
    if inner.isConstOf ``CIL.AVX2Intrinsic.blend32 then
      return ← matchBinary ``CIL.Value.v256 256 ``CIL.Vector.intrinsic_blend256
    if inner.isConstOf ``CIL.AVX2Intrinsic.shl64 then
      return ← matchUnary ``CIL.Value.v256 256 ``CIL.Vector.intrinsic_avx2_shl64
    if inner.isConstOf ``CIL.AVX2Intrinsic.shr64 then
      return ← matchUnary ``CIL.Value.v256 256 ``CIL.Vector.intrinsic_avx2_shr64
    return .continue
  if opC.isAppOfArity ``CIL.Intrinsic.avx512 1 then
    let inner := opC.appArg!.consumeMData
    if inner.isConstOf ``CIL.AVX512Intrinsic.alignRight64 then
      return ← matchBinary ``CIL.Value.v256 256 ``CIL.Vector.intrinsic_align256
    if inner.isConstOf ``CIL.AVX512Intrinsic.ternaryLogic then
      let #[v1, v2, v3, immArg] := args | return .continue
      let (v1C, v2C, v3C) := (v1.consumeMData, v2.consumeMData, v3.consumeMData)
      unless v1C.isAppOfArity ``CIL.Value.v256 1 &&
          v2C.isAppOfArity ``CIL.Value.v256 1 && v3C.isAppOfArity ``CIL.Value.v256 1 do
        return .continue
      let some n ← extractImmediateNat? immArg | return .continue
      let some hn ← mkBound n 256 | return .continue
      return ← applyLemma ``CIL.Vector.intrinsic_ternary256
        #[v1C.appArg!, v2C.appArg!, v3C.appArg!, mkNatLit n, hn]
    return .continue
  return .continue

end CIL.Safety
