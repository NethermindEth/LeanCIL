import CIL.SIMD.PackedLanes
import CIL.Safety.FrameSetupLemmas
import CIL.Safety.Execution

/-!
# Unspecified vector lanes

The soundness of `Vector128.CreateScalarUnsafe` and `Vector64.ToVector128Unsafe`, whose upper
lane the runtime leaves unspecified: the model keeps only the low lane (`v128Low64`), and every
intrinsic that accepts such a value gives the same answer for every possible upper lane. The
64-bit lanewise `^` and SHA3 operations keep that lane unspecified in their result. Last,
the checked interpreter's opaque 128-bit locals, which hold such a value whole rather than as
bytes.
-/

namespace CIL

/-- `concrete` is a 128-bit vector the runtime may hold where the model holds `value`: the
    same bits, or for `v128Low64` any vector with that low lane. -/
def Vector128Represents (value : Value) (concrete : Vector.V128) : Prop :=
  match value with
  | .v128 bits => concrete = bits
  | .v128Low64 low => Vector.lane64 concrete 0 = low
  | _ => False

theorem scalarUnsafe_represents_every_upper (low upper : W64) :
    Vector128Represents (.v128Low64 low) (Vector.pack128 low upper) := by
  simp [Vector128Represents]

/-- No upper lane is fixed by `CreateScalarUnsafe`, so no proof may depend on one. -/
theorem scalarUnsafe_no_fixed_upper (low upper : W64) :
    ¬ ∀ concrete, Vector128Represents (.v128Low64 low) concrete →
      Vector.lane64 concrete 1 = upper := by
  intro fixed
  have zero := fixed (Vector.pack128 low 0) (scalarUnsafe_represents_every_upper low 0)
  have one := fixed (Vector.pack128 low 1) (scalarUnsafe_represents_every_upper low 1)
  simp only [Vector.lane128_1] at zero one
  have impossible : (0 : W64) = 1 := zero.trans one.symm
  exact (by decide : (0 : W64) ≠ 1) impossible

theorem scalarUnsafe_extract_all_concretizations (low : W64) (concrete : Vector.V128)
    (represents : Vector128Represents (.v128Low64 low) concrete) :
    evalIntrinsic (.vector (.extract64 128)) [.v128 concrete, .i32 0] = some (.i64 low) := by
  change Vector.lane64 concrete 0 = low at represents
  change some (Value.i64 (Vector.lane64 concrete 0)) = some (Value.i64 low)
  exact congrArg (fun lane => some (Value.i64 lane)) represents

/-- `GetLower` reads only the lane `ToVector128Unsafe` and `CreateScalarUnsafe` fix, so it
    returns that lane whatever the upper lane holds. -/
theorem scalarUnsafe_lower_all_concretizations (low : W64) (concrete : Vector.V128)
    (represents : Vector128Represents (.v128Low64 low) concrete) :
    evalIntrinsic (.vector .lower64) [.v128 concrete] = some (.i64 low) := by
  change Vector.lane64 concrete 0 = low at represents
  change some (Value.i64 (Vector.lane64 concrete 0)) = some (Value.i64 low)
  exact congrArg (fun lane => some (Value.i64 lane)) represents

theorem scalarUnsafe_lower_preserves (low : W64) :
    evalIntrinsic (.vector .lower64) [.v128Low64 low] = some (.i64 low) := rfl

theorem scalarUnsafe_reinterpret_preserves (low : W64) :
    evalIntrinsic (.vector (.reinterpret 128)) [.v128Low64 low] = some (.v128Low64 low) := rfl

theorem scalarUnsafe_shiftLeft_all_concretizations (value : Vector.V256) (low : W64)
    (concrete : Vector.V128) (represents : Vector128Represents (.v128Low64 low) concrete) :
    evalIntrinsic (.avx2 .shl64Count) [.v256 value, .v128 concrete] =
      evalIntrinsic (.avx2 .shl64Count) [.v256 value, .v128Low64 low] := by
  change Vector.lane64 concrete 0 = low at represents
  change some (Value.v256 (Vector.shiftLeftCount64 value (Vector.lane64 concrete 0))) =
    some (Value.v256 (Vector.shiftLeftCount64 value low))
  exact congrArg
    (fun count => some (Value.v256 (Vector.shiftLeftCount64 value count))) represents

theorem scalarUnsafe_shiftRight_all_concretizations (value : Vector.V256) (low : W64)
    (concrete : Vector.V128) (represents : Vector128Represents (.v128Low64 low) concrete) :
    evalIntrinsic (.avx2 .shr64Count) [.v256 value, .v128 concrete] =
      evalIntrinsic (.avx2 .shr64Count) [.v256 value, .v128Low64 low] := by
  change Vector.lane64 concrete 0 = low at represents
  change some (Value.v256 (Vector.shiftRightCount64 value (Vector.lane64 concrete 0))) =
    some (Value.v256 (Vector.shiftRightCount64 value low))
  exact congrArg
    (fun count => some (Value.v256 (Vector.shiftRightCount64 value count))) represents

/-- `concrete` is a value the runtime may hold where the model holds `value`. -/
def Concretizes (value concrete : Value) : Prop :=
  match value with
  | .v128Low64 _ => ∃ bits, concrete = .v128 bits ∧ Vector128Represents value bits
  | _ => concrete = value

/-- `Concretizes`, pointwise over two argument lists of equal length. -/
def ConcretizesAll : List Value → List Value → Prop
  | [], [] => True
  | value :: values, concrete :: concretes =>
    Concretizes value concrete ∧ ConcretizesAll values concretes
  | _, _ => False

namespace Vector

/-- Every 128-bit vector is the packing of its two lanes. -/
private theorem exists_pack128 (x : V128) : ∃ low high, x = pack128 low high :=
  ⟨_, _, (pack128_lanes x).symm⟩

theorem lane64_xor_zero (x y : V128) : lane64 (x ^^^ y) 0 = lane64 x 0 ^^^ lane64 y 0 := by
  obtain ⟨x0, x1, rfl⟩ := exists_pack128 x
  obtain ⟨y0, y1, rfl⟩ := exists_pack128 y
  simp only [pack128_xor, lane128_0]

theorem lane64_armSha3Xor_zero (x y z : V128) :
    lane64 (armSha3Xor x y z) 0 = lane64 x 0 ^^^ lane64 y 0 ^^^ lane64 z 0 := by
  obtain ⟨x0, x1, rfl⟩ := exists_pack128 x
  obtain ⟨y0, y1, rfl⟩ := exists_pack128 y
  obtain ⟨z0, z1, rfl⟩ := exists_pack128 z
  simp only [armSha3Xor_pack128, lane128_0]

theorem lane64_armSha3BitwiseClearXor_zero (x v m : V128) :
    lane64 (armSha3BitwiseClearXor x v m) 0 = lane64 x 0 ^^^ (lane64 v 0 &&& ~~~lane64 m 0) := by
  obtain ⟨x0, x1, rfl⟩ := exists_pack128 x
  obtain ⟨v0, v1, rfl⟩ := exists_pack128 v
  obtain ⟨m0, m1, rfl⟩ := exists_pack128 m
  simp only [armSha3BitwiseClearXor_pack128, lane128_0]

theorem lane64_armSha3RotateLeftBy1AndXor_zero (x r : V128) :
    lane64 (armSha3RotateLeftBy1AndXor x r) 0 = lane64 x 0 ^^^ (lane64 r 0).rotateLeft 1 := by
  obtain ⟨x0, x1, rfl⟩ := exists_pack128 x
  obtain ⟨r0, r1, rfl⟩ := exists_pack128 r
  simp only [armSha3RotateLeftBy1AndXor_pack128, lane128_0]

theorem lane64_armSha3XorRotateRight_zero (l r : V128) (count : Nat) :
    lane64 (armSha3XorRotateRight l r count) 0 =
      (lane64 l 0 ^^^ lane64 r 0).rotateRight count := by
  obtain ⟨l0, l1, rfl⟩ := exists_pack128 l
  obtain ⟨r0, r1, rfl⟩ := exists_pack128 r
  simp only [armSha3XorRotateRight_pack128, lane128_0]

end Vector

/-- Operands with a defined low lane in each place concretize only to whole vectors with those
    low lanes. -/
theorem lowLanes_concretizations {args concrete : List Value} {lanes : List W64}
    (lowered : lowLanes args = some lanes) (represents : ConcretizesAll args concrete) :
    ∃ bits : List Vector.V128, concrete = bits.map Value.v128 ∧
      bits.map (Vector.lane64 · 0) = lanes := by
  induction args generalizing concrete lanes with
  | nil =>
    cases concrete with
    | nil =>
      simp only [lowLanes, Option.some.injEq] at lowered
      subst lowered
      exact ⟨[], rfl, rfl⟩
    | cons _ _ => exact (represents : False).elim
  | cons value values recurse =>
    cases concrete with
    | nil => exact (represents : False).elim
    | cons first rest =>
      obtain ⟨head, tail⟩ :=
        (represents : Concretizes value first ∧ ConcretizesAll values rest)
      cases lowValue : lowLane value with
      | none => simp only [lowLanes, lowValue, reduceCtorEq] at lowered
      | some lane =>
        cases lowRest : lowLanes values with
        | none => simp only [lowLanes, lowValue, lowRest, reduceCtorEq] at lowered
        | some laneRest =>
          simp only [lowLanes, lowValue, lowRest, Option.some.injEq] at lowered
          subst lowered
          obtain ⟨bits, rfl, rfl⟩ := recurse lowRest tail
          cases value <;> simp only [lowLane, Option.some.injEq, reduceCtorEq] at lowValue
          case v128 vector =>
            subst lowValue
            change first = .v128 vector at head
            subst head
            exact ⟨vector :: bits, rfl, rfl⟩
          case v128Low64 low =>
            subst lowValue
            obtain ⟨vector, rfl, lane⟩ := head
            have lane' : Vector.lane64 vector 0 = low := lane
            exact ⟨vector :: bits, rfl, by simp only [List.map_cons, lane']⟩

theorem partialLowLanes_concretizations {args concrete : List Value} {lanes : List W64}
    (lowered : partialLowLanes args = some lanes) (represents : ConcretizesAll args concrete) :
    ∃ bits : List Vector.V128, concrete = bits.map Value.v128 ∧
      bits.map (Vector.lane64 · 0) = lanes := by
  unfold partialLowLanes at lowered
  split at lowered
  · exact lowLanes_concretizations lowered represents
  · cases lowered

/-- `^` with an unspecified upper lane agrees with every concretization on the low lane. -/
theorem partialXor_concretizations {args concrete : List Value} {result : Value}
    (evaluated : partialXor args = some result) (represents : ConcretizesAll args concrete) :
    ∃ value, evalIntrinsic (.vector (.bxor 128)) concrete = some value ∧
      Concretizes result value := by
  unfold partialXor at evaluated
  cases lowered : partialLowLanes args with
  | none => simp only [lowered, reduceCtorEq] at evaluated
  | some lanes =>
    obtain ⟨bits, rfl, lanesEq⟩ := partialLowLanes_concretizations lowered represents
    rcases lanes with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [lowered, Option.some.injEq, reduceCtorEq] at evaluated
    subst evaluated
    rcases bits with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, eq_self_iff_true,
        and_true, and_false] at lanesEq
    obtain ⟨rfl, rfl⟩ := lanesEq
    exact ⟨.v128 (x ^^^ y), rfl, x ^^^ y, rfl, Vector.lane64_xor_zero x y⟩

/-- EOR3 with an unspecified upper lane agrees with every concretization on the low lane. -/
theorem partialEor3_concretizations {args concrete : List Value} {result : Value}
    (evaluated : partialEor3 args = some result) (represents : ConcretizesAll args concrete) :
    ∃ value, evalIntrinsic (.armSha3 .xor3) concrete = some value ∧
      Concretizes result value := by
  unfold partialEor3 at evaluated
  cases lowered : partialLowLanes args with
  | none => simp only [lowered, reduceCtorEq] at evaluated
  | some lanes =>
    obtain ⟨bits, rfl, lanesEq⟩ := partialLowLanes_concretizations lowered represents
    rcases lanes with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp only [lowered, Option.some.injEq, reduceCtorEq] at evaluated
    subst evaluated
    rcases bits with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, eq_self_iff_true,
        and_true, and_false] at lanesEq
    obtain ⟨rfl, rfl, rfl⟩ := lanesEq
    exact ⟨.v128 (Vector.armSha3Xor x y z), rfl, _, rfl, Vector.lane64_armSha3Xor_zero x y z⟩

/-- BCAX with an unspecified upper lane agrees with every concretization on the low lane. -/
theorem partialBcax_concretizations {args concrete : List Value} {result : Value}
    (evaluated : partialBcax args = some result) (represents : ConcretizesAll args concrete) :
    ∃ value, evalIntrinsic (.armSha3 .bitwiseClearXor) concrete = some value ∧
      Concretizes result value := by
  unfold partialBcax at evaluated
  cases lowered : partialLowLanes args with
  | none => simp only [lowered, reduceCtorEq] at evaluated
  | some lanes =>
    obtain ⟨bits, rfl, lanesEq⟩ := partialLowLanes_concretizations lowered represents
    rcases lanes with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp only [lowered, Option.some.injEq, reduceCtorEq] at evaluated
    subst evaluated
    rcases bits with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, eq_self_iff_true,
        and_true, and_false] at lanesEq
    obtain ⟨rfl, rfl, rfl⟩ := lanesEq
    exact ⟨.v128 (Vector.armSha3BitwiseClearXor x y z), rfl, _, rfl,
      Vector.lane64_armSha3BitwiseClearXor_zero x y z⟩

/-- RAX1 with an unspecified upper lane agrees with every concretization on the low lane. -/
theorem partialRax1_concretizations {args concrete : List Value} {result : Value}
    (evaluated : partialRax1 args = some result) (represents : ConcretizesAll args concrete) :
    ∃ value, evalIntrinsic (.armSha3 .rotateLeftBy1AndXor) concrete = some value ∧
      Concretizes result value := by
  unfold partialRax1 at evaluated
  cases lowered : partialLowLanes args with
  | none => simp only [lowered, reduceCtorEq] at evaluated
  | some lanes =>
    obtain ⟨bits, rfl, lanesEq⟩ := partialLowLanes_concretizations lowered represents
    rcases lanes with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [lowered, Option.some.injEq, reduceCtorEq] at evaluated
    subst evaluated
    rcases bits with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, eq_self_iff_true,
        and_true, and_false] at lanesEq
    obtain ⟨rfl, rfl⟩ := lanesEq
    exact ⟨.v128 (Vector.armSha3RotateLeftBy1AndXor x y), rfl, _, rfl,
      Vector.lane64_armSha3RotateLeftBy1AndXor_zero x y⟩

/-- XAR with an unspecified upper lane agrees with every concretization on the low lane. -/
theorem partialXar_concretizations {args concrete : List Value} {result : Value}
    (evaluated : partialXar args = some result) (represents : ConcretizesAll args concrete) :
    ∃ value, evalIntrinsic (.armSha3 .xorRotateRight) concrete = some value ∧
      Concretizes result value := by
  rcases args with _ | ⟨left, _ | ⟨right, _ | ⟨count, _ | ⟨_, _⟩⟩⟩⟩ <;>
    simp only [partialXar, reduceCtorEq] at evaluated
  rcases concrete with _ | ⟨first, _ | ⟨second, _ | ⟨third, _ | ⟨_, _⟩⟩⟩⟩ <;>
    simp only [ConcretizesAll, and_false, and_true] at represents
  obtain ⟨leftRepresents, rightRepresents, countRepresents⟩ := represents
  cases lowered : partialLowLanes [left, right] with
  | none => simp only [lowered, reduceCtorEq] at evaluated
  | some lanes =>
    cases immediateCount : immediate count with
    | none => simp only [lowered, immediateCount, reduceCtorEq] at evaluated
    | some amount =>
      have sameCount : third = count := by
        cases count <;> first
          | exact countRepresents
          | simp only [immediate, reduceCtorEq] at immediateCount
      have pairRepresents : ConcretizesAll [left, right] [first, second] :=
        ⟨leftRepresents, rightRepresents, trivial⟩
      obtain ⟨bits, pair, lanesEq⟩ := partialLowLanes_concretizations lowered pairRepresents
      rcases lanes with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [lowered, immediateCount, reduceCtorEq] at evaluated
      rw [← sameCount] at immediateCount
      rcases bits with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, eq_self_iff_true,
          and_true, and_false] at lanesEq pair
      obtain ⟨rfl, rfl⟩ := lanesEq
      obtain ⟨rfl, rfl⟩ := pair
      by_cases fits : amount.toNat < 64
      · simp only [fits, ↓reduceIte, Option.some.injEq] at evaluated
        subst evaluated
        refine ⟨.v128 (Vector.armSha3XorRotateRight x y amount.toNat), ?_, _, rfl,
          Vector.lane64_armSha3XorRotateRight_zero x y _⟩
        have plain : evalIntrinsic (.armSha3 .xorRotateRight) [.v128 x, .v128 y, third] =
            evalSha3 .xorRotateRight [.v128 x, .v128 y, third] := rfl
        rw [plain]
        first
          | simp only [evalSha3, immediateCount, fits, ↓reduceIte, Bind.bind, Option.bind]
          | simp [evalSha3, immediateCount, fits]
      · simp only [fits, ↓reduceIte, reduceCtorEq] at evaluated

/-- The lanewise operations on an unspecified upper lane agree with every concretization. -/
theorem evalPartialLanes_concretizations {op : Intrinsic} {args concrete : List Value}
    {result : Value} (evaluated : evalPartialLanes op args = some result)
    (represents : ConcretizesAll args concrete) :
    ∃ value, evalIntrinsic op concrete = some value ∧ Concretizes result value := by
  unfold evalPartialLanes at evaluated
  split at evaluated
  · subst_vars; exact partialXor_concretizations evaluated represents
  · subst_vars; exact partialEor3_concretizations evaluated represents
  · subst_vars; exact partialBcax_concretizations evaluated represents
  · subst_vars; exact partialRax1_concretizations evaluated represents
  · subst_vars; exact partialXar_concretizations evaluated represents
  · simp only [reduceCtorEq] at evaluated

/-- The plain evaluator takes the lanewise rule wherever an operand has an unspecified lane. -/
theorem evalIntrinsic_of_partialLanes {op : Intrinsic} {args : List Value} {result : Value}
    (evaluated : evalPartialLanes op args = some result) :
    evalIntrinsic op args = some result := by
  have shape : op = .vector (.bxor 128) ∨ ∃ sha3, op = .armSha3 sha3 := by
    unfold evalPartialLanes at evaluated
    split at evaluated <;> (try subst_vars) <;> first
      | exact .inl rfl
      | exact .inr ⟨_, rfl⟩
      | simp only [reduceCtorEq] at evaluated
  rcases shape with rfl | ⟨sha3, rfl⟩
  · first
      | (show (evalPartialLanes (.vector (.bxor 128)) args).orElse _ = _
         rw [evaluated]
         rfl)
      | (unfold evalIntrinsic; simp only [evaluated, Option.orElse])
  · first
      | (show (evalPartialLanes (.armSha3 sha3) args).orElse _ = _
         rw [evaluated]
         rfl)
      | (unfold evalIntrinsic; simp only [evaluated, Option.orElse])

/-- Whatever the unspecified upper lanes hold, the ISA result agrees with the model result. -/
theorem evalUnspecifiedIntrinsic_concretizations {op : Intrinsic} {args concrete : List Value}
    {result : Value}
    (evaluated : evalUnspecifiedIntrinsic op args = some result)
    (represents : ConcretizesAll args concrete) :
    ∃ value, evalIntrinsic op concrete = some value ∧ Concretizes result value := by
  unfold evalUnspecifiedIntrinsic at evaluated
  split at evaluated
  · cases evaluated
    rcases concrete with _ | ⟨first, _ | ⟨_, _⟩⟩ <;>
      simp only [ConcretizesAll, and_false, and_true] at represents
    obtain ⟨bits, rfl, lane⟩ := represents
    exact ⟨.v128 bits, rfl, bits, rfl, lane⟩
  · rename_i low index
    rcases concrete with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [ConcretizesAll, and_false, and_true] at represents
    obtain ⟨⟨bits, rfl, lane⟩, rfl⟩ := represents
    change Vector.lane64 bits 0 = low at lane
    split at evaluated
    · rename_i zero
      cases evaluated
      have zero : index.toNat = 0 := Nat.eq_of_beq_eq_true zero
      refine ⟨.i64 low, ?_, rfl⟩
      show (if index.toNat < 2 then some (Value.i64 (Vector.lane64 bits index.toNat))
        else none) = _
      rw [zero, lane]
      rfl
    · cases evaluated
  all_goals first
    | cases evaluated
      rcases concrete with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [ConcretizesAll, and_false, and_true] at represents
      obtain ⟨rfl, bits, rfl, lane⟩ := represents
      change Vector.lane64 bits 0 = _ at lane
      exact ⟨_, rfl, by simp only [Concretizes, lane]⟩
    | cases evaluated
      rcases concrete with _ | ⟨first, _ | ⟨_, _⟩⟩ <;>
        simp only [ConcretizesAll, and_false, and_true] at represents
      obtain ⟨bits, rfl, lane⟩ := represents
      change Vector.lane64 bits 0 = _ at lane
      exact ⟨_, rfl, by simp only [Concretizes, lane]⟩
    | exact evalPartialLanes_concretizations evaluated represents
    | cases evaluated

/-- The checked and the plain evaluator agree wherever unspecified lanes are consumed. -/
theorem evalUnspecifiedIntrinsic_sound {op : Intrinsic} {args : List Value} {result : Value}
    (evaluated : evalUnspecifiedIntrinsic op args = some result) :
    evalIntrinsic op args = some result := by
  unfold evalUnspecifiedIntrinsic at evaluated
  split at evaluated
  all_goals first
    | (cases evaluated; rfl)
    | (cases evaluated)
    | exact evaluated
    | exact evalIntrinsic_of_partialLanes evaluated

end CIL

namespace CIL.Safety

/-- Every intrinsic the checked semantics evaluates on unspecified lanes agrees with every
    runtime concretisation of them; no other operation can succeed on such operands. -/
theorem checkedIntrinsic_unspecified {op : CIL.Intrinsic} {operands concrete : List CIL.Value}
    {result : CIL.Value}
    (unspecified : operands.any CIL.Value.hasUnspecified = true)
    (checked : checkedIntrinsic op operands = .ok result)
    (represents : CIL.ConcretizesAll operands concrete) :
    ∃ value, CIL.evalIntrinsic op concrete = some value ∧ CIL.Concretizes result value := by
  unfold checkedIntrinsic at checked
  simp only [unspecified, ite_true] at checked
  split at checked
  · cases checked
    exact CIL.evalUnspecifiedIntrinsic_concretizations (by assumption) represents
  · cases checked

theorem opaque128_load (memory : Memory) (value : Opaque128Value) :
    loadLocal memory (.opaque128 (some value)) = .ok (.scalar value.value) := rfl

theorem opaque128_store_load (memory : Memory) (before : Option Opaque128Value)
    (value : Opaque128Value) :
    storeLocal memory (.opaque128 before) (.scalar value.value) =
      .ok (.opaque128 (some value), memory) ∧
    loadLocal memory (.opaque128 (some value)) = .ok (.scalar value.value) := by
  cases value <;> exact ⟨rfl, rfl⟩

theorem opaque128_store_memory_identity (memory result : Memory) (before : Option Opaque128Value)
    (value : Value) (slot : LocalSlot)
    (stored : storeLocal memory (.opaque128 before) value = .ok (slot, result)) :
    result = memory := by
  cases value with
  | scalar value =>
    cases value with
    | v128 bits =>
      change (Except.ok (.opaque128 (some (.known bits)), memory) :
        ExecutionResult (LocalSlot × Memory)) = .ok (slot, result) at stored
      exact (congrArg Prod.snd (Except.ok.inj stored)).symm
    | v128Low64 low =>
      change (Except.ok (.opaque128 (some (.low64 low)), memory) :
        ExecutionResult (LocalSlot × Memory)) = .ok (slot, result) at stored
      exact (congrArg Prod.snd (Except.ok.inj stored)).symm
    | _ => cases stored
  | reference _ => cases stored
  | span _ _ => cases stored
  | bufferSpan _ | readOnlyReference _ | array _ | methodPointer _ | methodTable _
  | typeHandle _ | runtimeType _ | object _ | spanHome _ | holder _ _ => cases stored

theorem opaque128_init_zero (memory : Memory) :
    makeOpaque128 (.v128 0#128) memory =
      .ok (.opaque128 (some (.known 0#128)), [], memory) := rfl

theorem opaque128_init_unknown (memory : Memory) :
    makeOpaque128 .unmodeled memory = .ok (.opaque128 none, [], memory) ∧
    loadLocal memory (.opaque128 none) =
      .error (.unsupported "Uninitialized opaque vector local") := ⟨rfl, rfl⟩

/-- Storing into an opaque 128-bit local changes no allocation, cell, view or static binding. -/
theorem opaque128_store_preserves_world (memory result : Memory) (before : Option Opaque128Value)
    (value : Value) (slot : LocalSlot)
    (stored : storeLocal memory (.opaque128 before) value = .ok (slot, result)) :
    result.allocations = memory.allocations ∧ result.cells = memory.cells ∧
      result.views = memory.views ∧ result.staticBindings = memory.staticBindings := by
  rw [opaque128_store_memory_identity _ _ _ _ _ stored]
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms opaque128_store_load
#print axioms opaque128_store_memory_identity
#print axioms opaque128_store_preserves_world
end CIL.Safety

#print axioms CIL.scalarUnsafe_represents_every_upper
#print axioms CIL.scalarUnsafe_no_fixed_upper
#print axioms CIL.scalarUnsafe_shiftLeft_all_concretizations
#print axioms CIL.scalarUnsafe_shiftRight_all_concretizations
#print axioms CIL.scalarUnsafe_extract_all_concretizations
#print axioms CIL.scalarUnsafe_reinterpret_preserves
#print axioms CIL.scalarUnsafe_lower_all_concretizations
#print axioms CIL.scalarUnsafe_lower_preserves
#print axioms CIL.Vector.lane64_xor_zero
#print axioms CIL.Vector.lane64_armSha3Xor_zero
#print axioms CIL.Vector.lane64_armSha3BitwiseClearXor_zero
#print axioms CIL.Vector.lane64_armSha3RotateLeftBy1AndXor_zero
#print axioms CIL.Vector.lane64_armSha3XorRotateRight_zero
#print axioms CIL.lowLanes_concretizations
#print axioms CIL.partialLowLanes_concretizations
#print axioms CIL.partialXor_concretizations
#print axioms CIL.partialEor3_concretizations
#print axioms CIL.partialBcax_concretizations
#print axioms CIL.partialRax1_concretizations
#print axioms CIL.partialXar_concretizations
#print axioms CIL.evalPartialLanes_concretizations
#print axioms CIL.evalIntrinsic_of_partialLanes
#print axioms CIL.evalUnspecifiedIntrinsic_concretizations
#print axioms CIL.evalUnspecifiedIntrinsic_sound
#print axioms CIL.Safety.checkedIntrinsic_unspecified
#print axioms CIL.Safety.opaque128_load
#print axioms CIL.Safety.opaque128_init_zero
#print axioms CIL.Safety.opaque128_init_unknown
