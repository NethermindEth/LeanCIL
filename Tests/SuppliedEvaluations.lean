import CIL
import Tests.Automation

/-!
# Supplied evaluation facts with the whole library loaded

`import CIL` loads the library's evaluation rules for the SIMD and bit intrinsics. A proof that
supplies its own evaluation fact still steps to the value the fact states. The three walks of
`Tests.Automation` that supply one are repeated here. Each intrinsic with an immediate that the
library evaluates is then stepped with a fact about an opaque result, which the library's own
evaluation cannot give.
-/

open CIL.Safety
open CIL.Extraction (MethodRef runtimeModel)

namespace Tests.SuppliedEvaluations

open Tests.Automation (reverseLanes eval_reverse_lanes permuteStoreProgram)

/-- A store fact about the stated value applies to the step after the evaluation. -/
theorem evaluated_then_stored (v : CIL.Vector.V256) (destination : Reference)
    (memory final : Memory)
    (stored : ∀ rest, memoryInstruction .store256
      (.scalar (.v256 (reverseLanes v)) :: .reference (.address destination) :: rest) memory =
        .ok (final, rest)) :
    run permuteStoreProgram 3 0 0 [] { activation := 0, locals := [], owned := [] }
      [.scalar (.i32 (BitVec.ofInt 32 27)), .scalar (.v256 v), .reference (.address destination)]
      memory = .ok (final, []) := by
  cil_checked_steps [stored, eval_reverse_lanes]

#print axioms evaluated_then_stored

/-- Each slot below the operands keeps the spelling it had, literal or not. -/
theorem evaluated_keeps_lower_slots (v : CIL.Vector.V256) (destination : Reference)
    (memory : Memory) (x : Nat) (k : Except LocatedFault (Memory × List Value))
    (rest : run permuteStoreProgram 2 0 1 [] { activation := 0, locals := [], owned := [] }
      [.scalar (.v256 (reverseLanes v)), .reference (.address destination),
        .scalar (.i32 (BitVec.ofNat 32 x)), .scalar (.i32 (BitVec.ofNat 32 5)),
        .scalar (.v256 0#256)] memory = k) :
    run permuteStoreProgram 3 0 0 [] { activation := 0, locals := [], owned := [] }
      [.scalar (.i32 (BitVec.ofInt 32 27)), .scalar (.v256 v), .reference (.address destination),
        .scalar (.i32 (BitVec.ofNat 32 x)), .scalar (.i32 (BitVec.ofNat 32 5)),
        .scalar (.v256 0#256)] memory = k := by
  cil_checked_run_step [eval_reverse_lanes]
  with_reducible exact rest

#print axioms evaluated_keeps_lower_slots

/-- A hypothesis applied to its operand is used like a quantified theorem. -/
theorem evaluated_by_applied_hypothesis (v : CIL.Vector.V256) (destination : Reference)
    (memory : Memory) (k : Except LocatedFault (Memory × List Value))
    (eval : ∀ w, CIL.evalIntrinsic (.avx2 .permute4x64) [.v256 w, .i32 27] =
      some (.v256 (reverseLanes w)))
    (rest : run permuteStoreProgram 2 0 1 [] { activation := 0, locals := [], owned := [] }
      [.scalar (.v256 (reverseLanes v)), .reference (.address destination)] memory = k) :
    run permuteStoreProgram 3 0 0 [] { activation := 0, locals := [], owned := [] }
      [.scalar (.i32 (BitVec.ofInt 32 27)), .scalar (.v256 v), .reference (.address destination)]
      memory = k := by
  cil_checked_run_step [eval v]
  with_reducible exact rest

#print axioms evaluated_by_applied_hypothesis

/-! ## Every intrinsic with an immediate -/

/-- A method that calls `method`, with each feature an intrinsic below needs. -/
@[cil_code] private def caller (method : MethodRef) : CIL.Method := {
  profile := {
    architecture := .x64, advSimd := true, sse2 := true, ssse3 := true, avx := true, avx2 := true
    avx512F := true, avx512FVL := true, bmi1 := true }
  code := [.call method {}], locals := [], returnsValue := true }

/-- A call of an intrinsic modeled as `operation`, with `operands` deepest first, continues with
    `result` above the rest of the stack. -/
private abbrev Pushes (operation : CIL.Intrinsic) (operands : List Value) (result : CIL.Value) :
    Prop :=
  ∀ (method : MethodRef),
    runtimeModel {} .call method = some (.intrinsic operation operands.length) →
    ∀ (frame : Frame) (memory : Memory) (rest : List Value)
      (outcome : Except LocatedFault (Memory × List Value)),
      run [caller method] 2 0 1 [] frame (.scalar result :: rest) memory = outcome →
      run [caller method] 3 0 0 [] frame (operands.reverseAux rest) memory = outcome

/-- Step the call of a `Pushes` goal with its model and the supplied evaluation facts. The facts
    are used as stated, without the normal forms that `cil_checked_steps` derives from them. -/
local macro "push_by " "[" facts:term,* "]" : tactic => `(tactic| (
  intro method modeled frame memory rest outcome continued
  dsimp only [List.length, List.reverseAux] at modeled ⊢
  cil_checked_run_step [modeled, $[$facts:term],*]
  with_reducible exact continued))

/-- The literal an `ldc.i4` of a small constant pushes. -/
private abbrev pushed (bits : Int) : Value := .scalar (.i32 (BitVec.ofInt 32 bits))

section
variable (v w x : BitVec 256) (a b : BitVec 128) (n : BitVec 32)

theorem bextr32 (f : BitVec 32 → BitVec 32)
    (eval : ∀ n, CIL.evalIntrinsic (.bmi1 .bextr32) [.i32 n, .i32 3, .i32 8] = some (.i32 (f n))) :
    Pushes (.bmi1 .bextr32) [.scalar (.i32 n), pushed 3, pushed 8] (.i32 (f n)) := by
  push_by [eval]

#print axioms bextr32

theorem arithmetic_shift128 (f : BitVec 128 → BitVec 128)
    (eval : ∀ a, CIL.evalIntrinsic (.vector (.ashr64 128)) [.v128 a, .i32 27] =
      some (.v128 (f a))) :
    Pushes (.vector (.ashr64 128)) [.scalar (.v128 a), pushed 27] (.v128 (f a)) := by
  push_by [eval]

#print axioms arithmetic_shift128

theorem arithmetic_shift256 (f : BitVec 256 → BitVec 256)
    (eval : ∀ v, CIL.evalIntrinsic (.vector (.ashr64 256)) [.v256 v, .i32 27] =
      some (.v256 (f v))) :
    Pushes (.vector (.ashr64 256)) [.scalar (.v256 v), pushed 27] (.v256 (f v)) := by
  push_by [eval]

#print axioms arithmetic_shift256

theorem extract128 (f : BitVec 128 → BitVec 64)
    (eval : ∀ a, CIL.evalIntrinsic (.vector (.extract64 128)) [.v128 a, .i32 1] =
      some (.i64 (f a))) :
    Pushes (.vector (.extract64 128)) [.scalar (.v128 a), pushed 1] (.i64 (f a)) := by
  push_by [eval]

#print axioms extract128

theorem extract256 (f : BitVec 256 → BitVec 64)
    (eval : ∀ v, CIL.evalIntrinsic (.vector (.extract64 256)) [.v256 v, .i32 1] =
      some (.i64 (f v))) :
    Pushes (.vector (.extract64 256)) [.scalar (.v256 v), pushed 1] (.i64 (f v)) := by
  push_by [eval]

#print axioms extract256

theorem arm_extract (f : BitVec 128 → BitVec 128 → BitVec 128)
    (eval : ∀ a b, CIL.evalIntrinsic (.advSimd .extract64) [.v128 a, .v128 b, .i32 1] =
      some (.v128 (f a b))) :
    Pushes (.advSimd .extract64)
      [.scalar (.v128 a), .scalar (.v128 b), pushed 1] (.v128 (f a b)) := by
  push_by [eval]

#print axioms arm_extract

theorem sse_shift_bytes (f : BitVec 128 → BitVec 128)
    (eval : ∀ a, CIL.evalIntrinsic (.sse .shiftLeftBytes) [.v128 a, .i32 4] = some (.v128 (f a))) :
    Pushes (.sse .shiftLeftBytes) [.scalar (.v128 a), pushed 4] (.v128 (f a)) := by
  push_by [eval]

#print axioms sse_shift_bytes

theorem sse_align (f : BitVec 128 → BitVec 128 → BitVec 128)
    (eval : ∀ a b, CIL.evalIntrinsic (.sse .alignBytes) [.v128 a, .v128 b, .i32 4] =
      some (.v128 (f a b))) :
    Pushes (.sse .alignBytes)
      [.scalar (.v128 a), .scalar (.v128 b), pushed 4] (.v128 (f a b)) := by
  push_by [eval]

#print axioms sse_align

theorem avx_blend (f : BitVec 256 → BitVec 256 → BitVec 256)
    (eval : ∀ v w, CIL.evalIntrinsic (.avx .blend32) [.v256 v, .v256 w, .i32 27] =
      some (.v256 (f v w))) :
    Pushes (.avx .blend32) [.scalar (.v256 v), .scalar (.v256 w), pushed 27] (.v256 (f v w)) := by
  push_by [eval]

#print axioms avx_blend

theorem permute (f : BitVec 256 → BitVec 256)
    (eval : ∀ v, CIL.evalIntrinsic (.avx2 .permute4x64) [.v256 v, .i32 27] = some (.v256 (f v))) :
    Pushes (.avx2 .permute4x64) [.scalar (.v256 v), pushed 27] (.v256 (f v)) := by
  push_by [eval]

#print axioms permute

theorem avx2_blend (f : BitVec 256 → BitVec 256 → BitVec 256)
    (eval : ∀ v w, CIL.evalIntrinsic (.avx2 .blend32) [.v256 v, .v256 w, .i32 27] =
      some (.v256 (f v w))) :
    Pushes (.avx2 .blend32) [.scalar (.v256 v), .scalar (.v256 w), pushed 27] (.v256 (f v w)) := by
  push_by [eval]

#print axioms avx2_blend

theorem shift_left (f : BitVec 256 → BitVec 256)
    (eval : ∀ v, CIL.evalIntrinsic (.avx2 .shl64) [.v256 v, .i32 27] = some (.v256 (f v))) :
    Pushes (.avx2 .shl64) [.scalar (.v256 v), pushed 27] (.v256 (f v)) := by
  push_by [eval]

#print axioms shift_left

theorem shift_right (f : BitVec 256 → BitVec 256)
    (eval : ∀ v, CIL.evalIntrinsic (.avx2 .shr64) [.v256 v, .i32 27] = some (.v256 (f v))) :
    Pushes (.avx2 .shr64) [.scalar (.v256 v), pushed 27] (.v256 (f v)) := by
  push_by [eval]

#print axioms shift_right

theorem align_right (f : BitVec 256 → BitVec 256 → BitVec 256)
    (eval : ∀ v w, CIL.evalIntrinsic (.avx512 .alignRight64) [.v256 v, .v256 w, .i32 3] =
      some (.v256 (f v w))) :
    Pushes (.avx512 .alignRight64)
      [.scalar (.v256 v), .scalar (.v256 w), pushed 3] (.v256 (f v w)) := by
  push_by [eval]

#print axioms align_right

theorem ternary (f : BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256)
    (eval : ∀ v w x, CIL.evalIntrinsic (.avx512 .ternaryLogic)
      [.v256 v, .v256 w, .v256 x, .i32 142] =
      some (.v256 (f v w x))) :
    Pushes (.avx512 .ternaryLogic)
      [.scalar (.v256 v), .scalar (.v256 w), .scalar (.v256 x), pushed 142]
      (.v256 (f v w x)) := by
  push_by [eval]

#print axioms ternary

/-! ## Other forms of a fact -/

/-- A fact about the checked evaluation is used like one about the evaluation. -/
theorem checked_fact (f : BitVec 256 → BitVec 256)
    (eval : ∀ v, checkedIntrinsic (.avx2 .permute4x64) [.v256 v, .i32 27] =
      .ok (.v256 (f v))) :
    Pushes (.avx2 .permute4x64) [.scalar (.v256 v), pushed 27] (.v256 (f v)) := by
  push_by [eval]

#print axioms checked_fact

/-- A fact in the spelling of the library's rules meets a numeral on the stack. -/
theorem numeral_on_stack (f : BitVec 256 → BitVec 256)
    (eval : ∀ v, CIL.evalIntrinsic (.avx2 .permute4x64) [.v256 v, .i32 (BitVec.ofNat 32 27)] =
      some (.v256 (f v))) :
    Pushes (.avx2 .permute4x64) [.scalar (.v256 v), .scalar (.i32 27)] (.v256 (f v)) := by
  push_by [eval]

#print axioms numeral_on_stack

/-- The two immediates of one call may be spelled differently. -/
theorem mixed_on_stack (f : BitVec 32 → BitVec 32)
    (eval : ∀ n, CIL.evalIntrinsic (.bmi1 .bextr32) [.i32 n, .i32 3, .i32 8] =
      some (.i32 (f n))) :
    Pushes (.bmi1 .bextr32) [.scalar (.i32 n), pushed 3, .scalar (.i32 8)] (.i32 (f n)) := by
  push_by [eval]

#print axioms mixed_on_stack

/-- A literal vector operand of an intrinsic without an immediate is matched in the same way. -/
theorem zero_vector_operand (f : BitVec 256 → BitVec 256)
    (eval : ∀ v, CIL.evalIntrinsic (.avx2 .add64) [.v256 v, .v256 0] = some (.v256 (f v))) :
    Pushes (.avx2 .add64) [.scalar (.v256 v), .scalar (.v256 0#256)] (.v256 (f v)) := by
  push_by [eval]

#print axioms zero_vector_operand

/-- The other supplied facts discharge a premise of the evaluation fact. -/
theorem fact_with_premise (valid : BitVec 256 → Prop) (f : BitVec 256 → BitVec 256)
    (eval : True ∧ ∀ v, valid v → CIL.evalIntrinsic (.avx2 .permute4x64) [.v256 v, .i32 27] =
      some (.v256 (f v)))
    (holds : valid v) :
    Pushes (.avx2 .permute4x64) [.scalar (.v256 v), pushed 27] (.v256 (f v)) := by
  push_by [eval, holds]

#print axioms fact_with_premise

/-- A fact whose premise is false does not stop a later fact about the same operands. -/
theorem premise_selects_fact (p : Prop) (f g : BitVec 256 → BitVec 256)
    (otherwise : ¬p → ∀ v, CIL.evalIntrinsic (.avx2 .permute4x64) [.v256 v, .i32 27] =
      some (.v256 (g v)))
    (eval : p → ∀ v, CIL.evalIntrinsic (.avx2 .permute4x64) [.v256 v, .i32 27] =
      some (.v256 (f v)))
    (holds : p) :
    Pushes (.avx2 .permute4x64) [.scalar (.v256 v), pushed 27] (.v256 (f v)) := by
  push_by [otherwise, eval, holds]

#print axioms premise_selects_fact

/-- A conjunct that states a fault does not discard the conjunct that states a result. -/
theorem result_beside_fault (f : BitVec 256 → BitVec 256)
    (eval : ∀ v, CIL.evalIntrinsic (.avx2 .permute4x64) [.v256 v, .i32 300] = none ∧
      CIL.evalIntrinsic (.avx2 .permute4x64) [.v256 v, .i32 27] = some (.v256 (f v))) :
    Pushes (.avx2 .permute4x64) [.scalar (.v256 v), pushed 27] (.v256 (f v)) := by
  push_by [eval]

#print axioms result_beside_fault

/-! ## The library's evaluation -/

/-- With no fact, the library evaluates the intrinsic. -/
theorem library_evaluation :
    Pushes (.avx2 .permute4x64) [.scalar (.v256 v), pushed 27]
      (.v256 (CIL.Vector.permute4x64 v (BitVec.ofNat 8 27))) := by
  push_by []

#print axioms library_evaluation

/-- A fact at another immediate does not apply, so the library evaluates the intrinsic. -/
theorem other_immediate (f : BitVec 256 → BitVec 256)
    (_eval : ∀ v, CIL.evalIntrinsic (.avx2 .permute4x64) [.v256 v, .i32 28] =
      some (.v256 (f v))) :
    Pushes (.avx2 .permute4x64) [.scalar (.v256 v), pushed 27]
      (.v256 (CIL.Vector.permute4x64 v (BitVec.ofNat 8 27))) := by
  push_by [_eval]

#print axioms other_immediate

/-- A fact with an open premise does not apply, so the library evaluates the intrinsic. -/
theorem open_premise (valid : BitVec 256 → Prop) (f : BitVec 256 → BitVec 256)
    (_eval : ∀ v, valid v → CIL.evalIntrinsic (.avx2 .permute4x64) [.v256 v, .i32 27] =
      some (.v256 (f v))) :
    Pushes (.avx2 .permute4x64) [.scalar (.v256 v), pushed 27]
      (.v256 (CIL.Vector.permute4x64 v (BitVec.ofNat 8 27))) := by
  push_by [_eval]

#print axioms open_premise

/-- A fact whose result depends on a variable the operands do not fix does not apply. -/
theorem undetermined_result (f : BitVec 256 → Nat → BitVec 256)
    (_eval : ∀ v k, CIL.evalIntrinsic (.avx2 .permute4x64) [.v256 v, .i32 27] =
      some (.v256 (f v k))) :
    Pushes (.avx2 .permute4x64) [.scalar (.v256 v), pushed 27]
      (.v256 (CIL.Vector.permute4x64 v (BitVec.ofNat 8 27))) := by
  push_by [_eval]

#print axioms undetermined_result

/-- `evalIntrinsic` does not decide an operand with unspecified bits, so a fact about it does not
    apply there. -/
theorem unspecified_operand (low : BitVec 64) (f : BitVec 64 → BitVec 64)
    (_eval : ∀ low, CIL.evalIntrinsic (.vector .lower64) [.v128Low64 low] = some (.i64 (f low))) :
    Pushes (.vector .lower64) [.scalar (.v128Low64 low)] (.i64 low) := by
  push_by [_eval]

#print axioms unspecified_operand

end

end Tests.SuppliedEvaluations
