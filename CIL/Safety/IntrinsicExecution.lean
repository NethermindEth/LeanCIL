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
  profile := profile, returnsValue := true, locals := [.v128 0], declared := declared,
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

attribute [cil_eval]
  CIL.Vector.intrinsic_create256 CIL.Vector.intrinsic_bextr_flag
  CIL.Vector.intrinsic_sub128 CIL.Vector.intrinsic_add128
  CIL.Vector.intrinsic_lt128 CIL.Vector.intrinsic_eq128
  CIL.Vector.intrinsic_and128 CIL.Vector.intrinsic_or128
  CIL.Vector.intrinsic_zero128 CIL.Vector.intrinsic_ones128 CIL.Vector.intrinsic_equal_all128
  CIL.Vector.intrinsic_adv_extract CIL.Vector.intrinsic_sse_shift
  CIL.Vector.intrinsic_sse_align CIL.Vector.intrinsic_reinterpret128
  CIL.Vector.intrinsic_extract128
  CIL.Vector.intrinsic_add256 CIL.Vector.intrinsic_sub256
  CIL.Vector.intrinsic_lt256 CIL.Vector.intrinsic_eq256
  CIL.Vector.intrinsic_and256 CIL.Vector.intrinsic_reinterpret256
  CIL.Vector.intrinsic_zero256 CIL.Vector.intrinsic_ones256
  CIL.Vector.intrinsic_permute256 CIL.Vector.intrinsic_blend256
  CIL.Vector.intrinsic_align256 CIL.Vector.intrinsic_ternary_add256
  CIL.Vector.intrinsic_ternary_sub256 CIL.Vector.intrinsic_sign256
  CIL.Vector.intrinsic_movemask256 CIL.Vector.intrinsic_testz256

end CIL.Safety
