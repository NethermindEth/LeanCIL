import CIL.Safety.MethodContract
import CIL.Safety.OutcomeContract
import Tests.Support
import Tests.WordFields

/-! Store facts stated in their source form, as a carry or borrow helper's proof
    states them, rather than in the form the checked steps compute. -/
namespace Tests.StoreFacts
open Tests.WordFields

open CIL.Safety

/-- `*sum = a + b + c; *carry = (a + b + c < a) ? 1 : 0`. -/
@[cil_code] def carryMethod : CIL.Method := {
  code := [.ldarg 3, .ldarg 0, .ldarg 1, .add, .ldarg 2, .add, .stind .i8,
    .ldarg 4, .ldarg 0, .ldarg 1, .add, .ldarg 2, .add, .ldarg 0, .clt_un, .conv_u8, .stind .i8,
    .ret]
  locals := [], returnsValue := false }
@[cil_code] def carryProgram : CIL.Program := [carryMethod]

/-- `*difference = a - b - c; *borrow = (a < b) | (c & (a == b))`, with sign-extended flags. -/
@[cil_code] def borrowMethod : CIL.Method := {
  code := [.ldarg 3, .ldarg 0, .ldarg 1, .sub, .ldarg 2, .sub, .stind .i8,
    .ldarg 4, .ldarg 0, .ldarg 1, .clt_un, .conv_i8, .ldarg 2, .ldarg 0, .ldarg 1, .ceq, .conv_i8,
    .and, .or, .stind .i8, .ret]
  locals := [], returnsValue := false }
@[cil_code] def borrowProgram : CIL.Program := [borrowMethod]

/-- `*target = word` through a native-int store. -/
@[cil_code] def nativeWordMethod : CIL.Method := {
  code := [.ldarg 1, .ldarg 0, .stind .i, .ret], locals := [], returnsValue := false }
@[cil_code] def nativeWordProgram : CIL.Program := [nativeWordMethod]

def carryOut (a b c : CIL.W64) : CIL.W64 := (if a + b + c < a then (1 : CIL.W32) else 0).zeroExtend 64

def borrowOut (a b c : CIL.W64) : CIL.W64 :=
  (if a < b then (1 : CIL.W32) else 0).signExtend 64 ||| (c &&& (if a = b then (1 : CIL.W32) else 0).signExtend 64)

def carryArgs (a b c : CIL.W64) (sum carry : Reference) : List Value :=
  [.scalar (.i64 a), .scalar (.i64 b), .scalar (.i64 c), .reference (.address sum), .reference (.address carry)]

-- Each write equation names its value as the contract does; the simp set only adds `carryOut`.
theorem carry_stores (a b c : CIL.W64) (sum carry : Reference) (m m1 m2 : Memory)
    (formedSum : form m sum = .ok sum) (formedCarry : form m carry = .ok carry)
    (formedCarry1 : form m1 carry = .ok carry)
    (sumWrite : write m sum (numberBytes (a + b + c).toNat 8) 1 = .ok m1)
    (carryWrite : write m1 carry (numberBytes (carryOut a b c).toNat 8) 1 = .ok m2) :
    invoke carryProgram (CIL.executionBound carryProgram 0) 0 (carryArgs a b c sum carry) m =
      .ok (m2.enterActivation, []) := by
  have enteredSum := write_enterActivation sumWrite
  have enteredCarry := write_enterActivation carryWrite
  cil_checked_steps [carryArgs, carryOut, formedSum, formedCarry,
    formedCarry1, enteredSum, enteredCarry]

#print axioms carry_stores

theorem borrow_stores (a b c : CIL.W64) (difference borrow : Reference) (m m1 m2 : Memory)
    (formedDifference : form m difference = .ok difference) (formedBorrow : form m borrow = .ok borrow)
    (formedBorrow1 : form m1 borrow = .ok borrow)
    (differenceWrite : write m difference (numberBytes (a - b - c).toNat 8) 1 = .ok m1)
    (borrowWrite : write m1 borrow (numberBytes (borrowOut a b c).toNat 8) 1 = .ok m2) :
    invoke borrowProgram (CIL.executionBound borrowProgram 0) 0 (carryArgs a b c difference borrow) m =
      .ok (m2.enterActivation, []) := by
  have enteredDiff := write_enterActivation differenceWrite
  have enteredBorrow := write_enterActivation borrowWrite
  cil_checked_steps [carryArgs, borrowOut, formedDifference, formedBorrow,
    formedBorrow1, enteredDiff, enteredBorrow]

#print axioms borrow_stores

/-- An eight-byte write fact steps `stind.i` as it steps `stind.i8`. -/
theorem native_word_stores (word : CIL.W64) (target : Reference) (m m1 : Memory)
    (formed : form m target = .ok target)
    (written : write m target (numberBytes word.toNat 8) 1 = .ok m1) :
    invoke nativeWordProgram (CIL.executionBound nativeWordProgram 0) 0
      [.scalar (.i64 word), .reference (.address target)] m = .ok (m1.enterActivation, []) := by
  have enteredWrite := write_enterActivation written
  cil_checked_steps [formed, enteredWrite]

#print axioms native_word_stores

-- The same facts drive `cil_contract_steps` on an existential run.
theorem carry_contract_steps (a b c : CIL.W64) (sum carry : Reference) (m m1 m2 : Memory)
    (formedSum : form m sum = .ok sum) (formedCarry : form m carry = .ok carry)
    (formedCarry1 : form m1 carry = .ok carry)
    (sumWrite : write m sum (numberBytes (a + b + c).toNat 8) 1 = .ok m1)
    (carryWrite : write m1 carry (numberBytes (carryOut a b c).toNat 8) 1 = .ok m2) :
    ∃ fuel final values, invoke carryProgram fuel 0 (carryArgs a b c sum carry) m = .ok (final, values) ∧
      final = m2.enterActivation ∧ values = [] := by
  have enteredSum := write_enterActivation sumWrite
  have enteredCarry := write_enterActivation carryWrite
  cil_contract_steps [carryArgs, carryOut, formedSum, formedCarry,
    formedCarry1, enteredSum, enteredCarry]
  exact ⟨rfl, rfl⟩

#print axioms carry_contract_steps

-- Hand-written stepping gets the same normalisation, under its own simp configuration.
example (a b c : CIL.W64) (r : Reference) (m m1 : Memory)
    (written : write m r (numberBytes (a + b + c).toNat 8) 1 = .ok m1) :
    storeValue m (.address r) (.i64 (a + b + c)) = .ok m1 := by
  -- Plain simp rewrites the stored sum but leaves `written` as stated, so it never fires.
  set_option linter.unusedSimpArgs false in
    fail_if_success (simp [storeValue, referenceAt, checkedAt, Except.mapError,
      Bind.bind, Except.bind, written]; done)
  cil_fact_simp (config := { implicitDefEqProofs := false })
    [storeValue, referenceAt, checkedAt, Except.mapError, Bind.bind, Except.bind] [written]

-- A fact that differs after normalisation stops the steps at its store, with the fact as stated.
-- The carry write names the sum: the second store is wrong.
/-- ⊢ run carryProgram 3 0 (15 + 1) -/
#guard_msgs (substring := true) in
example (a b c : CIL.W64) (sum carry : Reference) (m m1 m2 : Memory)
    (formedSum : form m sum = .ok sum) (formedCarry : form m carry = .ok carry)
    (formedCarry1 : form m1 carry = .ok carry)
    (sumWrite : write m sum (numberBytes (a + b + c).toNat 8) 1 = .ok m1)
    (carryWrite : write m1 carry (numberBytes (a + b + c).toNat 8) 1 = .ok m2) :
    invoke carryProgram (CIL.executionBound carryProgram 0) 0 (carryArgs a b c sum carry) m =
      .ok (m2.enterActivation, []) := by
  have enteredSum := write_enterActivation sumWrite
  have wrongCarry := write_enterActivation carryWrite
  cil_checked_steps [carryArgs, carryOut, formedSum, formedCarry,
    formedCarry1, enteredSum, wrongCarry]

-- The sum written to the carry's address.
/-- ⊢ run carryProgram 13 0 (5 + 1) -/
#guard_msgs (substring := true) in
example (a b c : CIL.W64) (sum carry : Reference) (m m1 : Memory)
    (formedSum : form m sum = .ok sum) (formedCarry : form m carry = .ok carry)
    (sumWrite : write m carry (numberBytes (a + b + c).toNat 8) 1 = .ok m1) :
    invoke carryProgram (CIL.executionBound carryProgram 0) 0 (carryArgs a b c sum carry) m =
      .ok (m1.enterActivation, []) := by
  cil_checked_steps [carryArgs, formedSum, formedCarry, sumWrite]

-- The sum written from a memory the method never reaches.
/-- ⊢ run carryProgram 13 0 (5 + 1) -/
#guard_msgs (substring := true) in
example (a b c : CIL.W64) (sum carry : Reference) (m m1 m2 : Memory)
    (formedSum : form m sum = .ok sum) (formedCarry : form m carry = .ok carry)
    (sumWrite : write m1 sum (numberBytes (a + b + c).toNat 8) 1 = .ok m2) :
    invoke carryProgram (CIL.executionBound carryProgram 0) 0 (carryArgs a b c sum carry) m =
      .ok (m2.enterActivation, []) := by
  cil_checked_steps [carryArgs, formedSum, formedCarry, sumWrite]

open Lean Elab Tactic in
elab "fact_normalizations " expected:num " in " body:tacticSeq : tactic => do
  let before ← getTraceState
  withOptions (fun options => options.setBool `trace.CIL.factNormalize true) do
    evalTactic body
  let after ← getTraceState
  setTraceState before
  let count := after.traces.size - before.traces.size
  unless count = expected.getNat do
    throwError "Expected {expected.getNat} fact normalizations, got {count}"

@[cil_code] def twentySeven : CIL.Method :=
  { code := List.replicate 26 .nop ++ [.ret], locals := [], returnsValue := false }

@[cil_code] def twentySevenProgram : CIL.Program := [twentySeven]

theorem normalize_once (words : Nat → Nat) (memory : Memory)
    (_h0 : words 0 = 0) (_h1 : words 1 = 0) (_h2 : words 2 = 0) (_h3 : words 3 = 0)
    (_h4 : words 4 = 0) (_h5 : words 5 = 0) (_h6 : words 6 = 0) (_h7 : words 7 = 0)
    (_h8 : words 8 = 0) (_h9 : words 9 = 0) (_h10 : words 10 = 0) (_h11 : words 11 = 0) :
    invoke twentySevenProgram 27 0 [] memory = .ok (memory.enterActivation, []) := by
  fact_normalizations 12 in
    cil_checked_steps [_h0, _h1, _h2, _h3, _h4, _h5, _h6, _h7, _h8, _h9, _h10, _h11]

theorem contract_normalize_once (words : Nat → Nat) (memory : Memory) (_zero : words 0 = 0) :
    ∃ fuel final values, invoke twentySevenProgram fuel 0 [] memory = .ok (final, values) ∧
      final = memory.enterActivation ∧ values = [] := by
  fact_normalizations 1 in
    cil_contract_steps [_zero]
  exact ⟨rfl, rfl⟩

@[cil_code] def twentySevenRaises : CIL.Method :=
  { code := List.replicate 26 .nop ++ [.throw (some .baseException)], locals := [],
    returnsValue := false }

@[cil_code] def twentySevenRaisesProgram : CIL.Program := [twentySevenRaises]

theorem raise_normalize_once (words : Nat → Nat) (memory : Memory) (_zero : words 0 = 0) :
    Raises twentySevenRaisesProgram 0 [] memory (.runtime .baseException) := by
  fact_normalizations 1 in
    cil_raise_steps [_zero]

@[cil_code] def normalizationCallee : CIL.Method :=
  { code := [.nop, .ret], locals := [], returnsValue := false }

@[cil_code] def normalizationCaller : CIL.Method :=
  { code := [.call (Tests.callee 0) {}, .ret], links := [(0, .direct 1)], locals := [],
    returnsValue := false }

@[cil_code] def normalizationCallProgram : CIL.Program := [normalizationCaller, normalizationCallee]

theorem call_normalize_once (words : Nat → Nat) (memory : Memory) (_zero : words 0 = 0) :
    invoke normalizationCallProgram 3 0 [] memory =
      .ok (memory.enterActivation.enterActivation, []) := by
  fact_normalizations 1 in
    cil_checked_steps [_zero]

set_option maxHeartbeats 10000 in
theorem large_indexed_fact (words : Fin 65536 → Nat) (all : ∀ index, words index = 0) :
    words 32768 = 0 := by
  cil_fact_simp [] [all]

@[cil_code] def fourLimb : CIL.Method :=
  { environment := wordsEnvironment, code := [.ldarg 0, .ldfld word0, .ldarg 0, .ldfld word1, .ldarg 0, .ldfld word2,
      .ldarg 0, .ldfld word3, .pop, .pop, .pop, .ret], locals := [], returnsValue := true }

@[cil_code] def fourLimbProgram : CIL.Program := [fourLimb]

theorem indexed_fields (memory : Memory) (left : Reference) (words : Fin 4 → CIL.W64)
    (formed : form memory left = .ok left)
    (limbs : ∀ (index : Fin 4) rest,
      loadValueField (8 * index.val) 8 false (.reference (.address left) :: rest) memory =
        .ok (memory, .scalar (.i64 (words index)) :: rest)) :
    invoke fourLimbProgram 12 0 [.reference (.address left)] memory =
      .ok (memory.enterActivation, [.scalar (.i64 (words 0))]) := by
  have enteredLimbs := fun i rest => loadValueField_enterActivation (limbs i rest)
  cil_checked_steps [formed, enteredLimbs]

@[cil_code] def literalBranch : CIL.Method :=
  { environment := wordsEnvironment, code := [.ldarg 0, .ldfld word1, .brfalse 5, .ldc_i4 9, .ret, .ldc_i4 0, .ret],
    locals := [], returnsValue := true }

@[cil_code] def literalBranchProgram : CIL.Program := [literalBranch]

theorem constructor_index_branch (memory : Memory) (left : Reference) (words : Fin 4 → CIL.W64)
    (bound : 1 < 4) (formed : form memory left = .ok left)
    (field : ∀ rest, loadValueField 8 8 false (.reference (.address left) :: rest) memory =
      .ok (memory, .scalar (.i64 (words ⟨1, bound⟩)) :: rest))
    (zero : words 1 = 0) :
    invoke literalBranchProgram 7 0 [.reference (.address left)] memory =
      .ok (memory.enterActivation, [.scalar (.i32 0)]) := by
  have enteredField := fun rest => loadValueField_enterActivation (field rest)
  cil_checked_steps [formed, enteredField, zero]

#print axioms normalize_once
#print axioms contract_normalize_once
#print axioms raise_normalize_once
#print axioms call_normalize_once
#print axioms large_indexed_fact
#print axioms indexed_fields
#print axioms constructor_index_branch

theorem contract_literal_stack (memory : Memory) (value : CIL.W64) :
    ∃ fuel final values,
      run [({ code := [.ret], locals := [], returnsValue := true } : CIL.Method)]
        fuel 0 0 [] { activation := 0, locals := [], owned := [] }
        (([Value.scalar (.i64 value)].reverse ++ []).drop 0) memory = .ok (final, values) ∧
      final = memory ∧ values = [.scalar (.i64 value)] := by
  cil_contract_steps []
  exact ⟨rfl, rfl⟩

/-- Store `word` through `target` and load it back eight times, then return it. -/
@[cil_code] def rereadWord : CIL.Method := {
  locals := [], returnsValue := true,
  code := [.ldarg 0, .ldarg 1, .stind .i8, .ldarg 0, .ldind .i8, .pop, .ldarg 0, .ldarg 1,
    .stind .i8, .ldarg 0, .ldind .i8, .pop, .ldarg 0, .ldarg 1, .stind .i8, .ldarg 0,
    .ldind .i8, .pop, .ldarg 0, .ldarg 1, .stind .i8, .ldarg 0, .ldind .i8, .pop, .ldarg 0,
    .ldarg 1, .stind .i8, .ldarg 0, .ldind .i8, .pop, .ldarg 0, .ldarg 1, .stind .i8,
    .ldarg 0, .ldind .i8, .pop, .ldarg 0, .ldarg 1, .stind .i8, .ldarg 0, .ldind .i8, .pop,
    .ldarg 0, .ldarg 1, .stind .i8, .ldarg 0, .ldind .i8, .pop, .ldarg 0, .ldind .i8, .ret] }

-- 51 steps at a budget of 110 each, which the performance documentation states.
set_option maxHeartbeats 5610 in
/-- A checked walk over stores and loads keeps within its budget per step. -/
theorem checked_walk_budget (memory : Memory) (target : Reference) (word : CIL.W64)
    (loaded : read memory target 8 1 = .ok (numberBytes word.toNat 8))
    (written : write memory target (numberBytes word.toNat 8) 1 = .ok memory) (frame : Frame) :
    run [rereadWord] 52 0 0 [.reference (.address target), .scalar (.i64 word)] frame [] memory =
      .ok (leaveFrame frame memory, [.scalar (.i64 word)]) := by
  have formed := access_reference_valid _ _ _ _ _ (read_access loaded)
  cil_checked_steps [formed, loaded, written]

#print axioms checked_walk_budget

-- The same 51 steps and the same budget of 110 each.
set_option maxHeartbeats 5610 in
/-- A contract walk over the same body keeps within the budget of a checked walk. -/
theorem contract_walk_budget (memory : Memory) (target : Reference) (word : CIL.W64)
    (loaded : read memory target 8 1 = .ok (numberBytes word.toNat 8))
    (written : write memory target (numberBytes word.toNat 8) 1 = .ok memory) (frame : Frame) :
    WP (Execution (fun fuel => run [rereadWord] fuel 0 0
      [.reference (.address target), .scalar (.i64 word)] frame [] memory))
      (fun result => result.2 = [.scalar (.i64 word)]) := by
  have formed := access_reference_valid _ _ _ _ _ (read_access loaded)
  cil_contract_steps [formed, loaded, written]
  exact rfl

#print axioms contract_walk_budget

end Tests.StoreFacts
