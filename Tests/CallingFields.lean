import CIL.Safety.CallingFields
import CIL.Safety.LoopFrames
import CIL.Safety.CallSegments
import CIL.Safety.Forwarders
import Tests.Support
import Tests.WordFields

/-!
# Checked by-reference field evidence

These fixtures take two four-word inputs and a writable output, with arbitrary overlap.
The stepper obtains field reads and formed references from `ValidCall` itself.
-/

namespace Tests.CallingFields
open CIL.Safety
open Tests.WordFields

/-- A four-word argument range. -/
def words (reference : Reference) : ArgumentView := ⟨reference, 32⟩

/-- The instantiated byref argument of Unsafe.SkipInit<T::Words>. -/
def skipWords : CIL.Extraction.MethodRef :=
  { owner := CIL.Extraction.unsafeOwner, name := name!"SkipInit", hasThis := false,
    genericArity := 1, returnType := .void, parameters := [.byref (.aggregate "T::Words" 0)],
    methodArguments := [.aggregate "T::Words" 0] }

/-- Read every input field before any output could be written. -/
@[cil_code] def reader : CIL.Method :=
  { locals := [], returnsValue := true, environment := wordsEnvironment, code := [
    .ldarg 2, .call skipWords {},
    .ldarg 0, .ldfld word0, .ldarg 1, .ldfld word0, .add,
    .ldarg 0, .ldfld word1, .ldarg 1, .ldfld word1, .add, .add,
    .ldarg 0, .ldfld word2, .ldarg 1, .ldfld word2, .add, .add,
    .ldarg 0, .ldfld word3, .ldarg 1, .ldfld word3, .add, .add, .ret] }

cil_instruction_equations Tests.CallingFields.reader
cil_runtime_models Tests.CallingFields.reader

/-- Field evidence is gathered with no per-field hypotheses or stepper arguments. -/
theorem reads_four_words (memory : Memory) (left right output : Reference)
    (call : ValidCall memory [words left, words right] [words output]) :
    WP (Execution (fun fuel => invoke [reader] fuel 0
      [.reference (.address left), .reference (.address right),
        .reference (.address output)] memory))
      (fun (final, values) => final = memory.enterActivation ∧ values = [.scalar (.i64 (
        ((words left).word memory 0 + (words right).word memory 0) +
        ((words left).word memory 8 + (words right).word memory 8) +
        ((words left).word memory 16 + (words right).word memory 16) +
        ((words left).word memory 24 + (words right).word memory 24)))]) := by
  cil_contract_steps []
  exact ⟨rfl, rfl⟩

#print axioms reads_four_words

/-- The same proof allows the output to be exactly the left input. -/
theorem overlapping_read (memory : Memory) (left right : Reference)
    (call : ValidCall memory [words left, words right] [words left]) :
    WP (Execution (fun fuel => invoke [reader] fuel 0
      [.reference (.address left), .reference (.address right), .reference (.address left)] memory))
      (fun (final, _) => final = memory.enterActivation) :=
  (reads_four_words memory left right left call).consequence (fun _ result => result.1)

#print axioms overlapping_read

/-- Sum all input words and write the result only after reading every input. -/
@[cil_code] def writer : CIL.Method :=
  { locals := [], returnsValue := false, environment := wordsEnvironment,
    code := [.ldarg 2] ++ reader.code.dropLast ++ [.stind .i8, .ret] }

cil_instruction_equations Tests.CallingFields.writer
cil_runtime_models Tests.CallingFields.writer

/-- The checksum uses the original input snapshots, including when output overlaps an input. -/
def checksum (memory : Memory) (left right : Reference) : CIL.W64 :=
  ((words left).word memory 0 + (words right).word memory 0) +
  ((words left).word memory 8 + (words right).word memory 8) +
  ((words left).word memory 16 + (words right).word memory 16) +
  ((words left).word memory 24 + (words right).word memory 24)

/-- Output requires write access, not initial contents or separation from either input. -/
theorem writes_after_reads (memory : Memory) (left right output : Reference)
    (call : ValidCall memory [words left, words right] [words output]) :
    WP (Execution (fun fuel => invoke [writer] fuel 0
      [.reference (.address left), .reference (.address right),
        .reference (.address output)] memory))
      (fun (final, values) => values = [] ∧
        read final output 8 1 = .ok (numberBytes (checksum memory left right).toNat 8) ∧
        ValidCall final [words left, words right] [words output]) := by
  cil_contract_steps []
  exact ⟨rfl, by simpa only [checksum, words, Nat.add_zero] using readback, storedCall⟩

#print axioms writes_after_reads

/-- Four writes followed by a read exercise argument evidence at each new memory. -/
@[cil_code] def repeatedWriter : CIL.Method :=
  { environment := wordsEnvironment, locals := [], returnsValue := true, code := [
    .ldarg 2, .ldc_i8 1, .stind .i8,
    .ldarg 2, .ldc_i8 2, .stfld word1,
    .ldarg 2, .ldc_i8 3, .stfld word2,
    .ldarg 2, .ldc_i8 4, .stfld word3,
    .ldarg 0, .ldfld word0, .ret] }

/-- Later loads observe the current memory, even when output aliases either input. -/
theorem reads_after_writes (memory : Memory) (left right output : Reference)
    (call : ValidCall memory [words left, words right] [words output]) :
    WP (Execution (fun fuel => invoke [repeatedWriter] fuel 0
      [.reference (.address left), .reference (.address right),
        .reference (.address output)] memory))
      (fun (final, values) =>
        values = [.scalar (.i64 ((words left).word final 0))] ∧
        read final { output with offset := output.offset + 24 } 8 1 =
          .ok (numberBytes 4 8) ∧
        ValidCall final [words left, words right] [words output]) := by
  cil_contract_steps []
  exact ⟨rfl, readback_3, storedCall_3⟩

#print axioms reads_after_writes

/-- `repeatedWriter` with its field accesses decoded: each store and the load name a field. -/
@[cil_code] def decodedWriter : CIL.Method :=
  { locals := [], returnsValue := true, environment := wordsEnvironment, code := [
    .ldarg 2, .ldc_i8 1, .stind .i8,
    .ldarg 2, .ldc_i8 2, .stfld word1,
    .ldarg 2, .ldc_i8 3, .stfld word2,
    .ldarg 2, .ldc_i8 4, .stfld word3,
    .ldarg 0, .ldfld word0, .ret] }

/-- A decoded field store writes an output word through `ValidCall` as the lowered store of its
    shape does. -/
theorem decoded_reads_after_writes (memory : Memory) (left right output : Reference)
    (call : ValidCall memory [words left, words right] [words output]) :
    WP (Execution (fun fuel => invoke [decodedWriter] fuel 0
      [.reference (.address left), .reference (.address right),
        .reference (.address output)] memory))
      (fun (final, values) =>
        values = [.scalar (.i64 ((words left).word final 0))] ∧
        read final { output with offset := output.offset + 24 } 8 1 =
          .ok (numberBytes 4 8) ∧
        ValidCall final [words left, words right] [words output]) := by
  cil_contract_steps []
  exact ⟨rfl, readback_3, storedCall_3⟩

#print axioms decoded_reads_after_writes

/-- An explicit successful write retains its exact final memory when automation can derive
    another existential write from the same permissions. -/
theorem supplied_write_priority (memory after : Memory) (output : Reference) (word : CIL.W64)
    (_call : ValidCall memory [] [⟨output, 8⟩])
    (written : write memory output (numberBytes word.toNat 8) 1 = .ok after) :
    WP (Execution (fun fuel => run
      [{ locals := [], returnsValue := false, code := [.stind .i8, .ret] }] fuel 0 0 []
      { activation := 0, locals := [], owned := [] }
      [.scalar (.i64 word), .reference (.address output)] memory))
      (fun (final, values) => final = after ∧ values = []) := by
  cil_contract_steps [written]
  exact ⟨rfl, rfl⟩

#print axioms supplied_write_priority

/-- Output synthesis rejects an out-of-range field and a reference without write authority. -/
theorem output_bounds_and_permissions (memory : Memory) (output _other : Reference)
    (_call : ValidCall memory [] [⟨output, 8⟩]) : True := by
  fail_if_success
    have outside : WP (Execution (fun fuel => run
      [{ environment := wordsEnvironment, locals := [], returnsValue := false, code := [.stfld word1, .ret] }] fuel 0 0 []
      { activation := 0, locals := [], owned := [] }
      [.scalar (.i64 1), .reference (.address output)] memory)) (fun _ => True) := by
      cil_contract_steps []
      trivial
  fail_if_success
    have unauthorized : WP (Execution (fun fuel => run
      [{ locals := [], returnsValue := false, code := [.stind .i8, .ret] }] fuel 0 0 []
      { activation := 0, locals := [], owned := [] }
      [.scalar (.i64 1), .reference (.address _other)] memory)) (fun _ => True) := by
      cil_contract_steps []
      trivial
  trivial

#print axioms output_bounds_and_permissions

/-- A span home over a four-word output loads as its view, and its last element is the output
    advanced by three words. -/
theorem output_span_home (memory : Memory) (output : Reference)
    (call : ValidCall memory [] [words output]) :
    loadLocal memory (.span 8 true (some ⟨.address output, 4, 8, true⟩)) =
        .ok (.bufferSpan ⟨.address output, 4, 8, true⟩) ∧
      SpanView.element ⟨.address output, 4, 8, true⟩ memory 3 =
        .ok { output with offset := output.offset + 3 * 8 } :=
  ⟨call.output_span_load (words output) (by simp) true (by simp [words]),
    call.output_span_element (words output) (by simp) true 3 (by decide) (by simp [words])⟩

#print axioms output_span_home

/-- The two scalar helpers differ only in their checked arithmetic instruction. -/
@[cil_code] def helper (subtract : Bool) : CIL.Method :=
  { locals := [], returnsValue := true,
    code := [.ldarg 0, .ldarg 1, if subtract then .sub else .add, .ret] }

/-- A helper preserves memory and returns its specified wrapping arithmetic result. -/
def arithmetic (subtract : Bool) : MethodContract (CIL.W64 × CIL.W64) CIL.W64 where
  args input := [.scalar (.i64 input.1), .scalar (.i64 input.2)]
  results value := [.scalar (.i64 value)]
  pre _ _ := True
  footprint _ := []
  post input initial final value := final = initial.enterActivation ∧
    value = if subtract then input.1 - input.2 else input.1 + input.2

/-- Each helper contract is proved against its instructions in the actual program. -/
theorem helper_checked (subtract : Bool) {program : CIL.Program} {callee : Nat}
    (found : program[callee]? = some (helper subtract)) :
    (arithmetic subtract).Holds program callee := by
  intro input memory _
  cases subtract <;> cil_contract_steps [found, helper, arithmetic]
  all_goals exact ⟨Confined.enterActivation [] memory, _, rfl, rfl, rfl⟩

#print axioms helper_checked

/-- Both helper choices share the same caller segment and return convention. -/
@[cil_code] def caller (callee : Nat) : CIL.Method :=
  { environment := wordsEnvironment, locals := [], returnsValue := false,
    code := loadCallStoreCode (Tests.callee 2) word0 word0 ++ [.ret],
    links := [(5, .direct callee)] }

/-- The shared segment writes the chosen operation on the original input snapshots. -/
def Composed (subtract : Bool) : Prop :=
  ∀ (memory : Memory) (left right output : Reference),
    ValidCall memory [⟨left, 8⟩, ⟨right, 8⟩] [⟨output, 8⟩] →
    WP (Execution (fun fuel => run [caller 1, helper subtract] fuel 0 0
      [.reference (.address left), .reference (.address right), .reference (.address output)]
      { activation := 0, locals := [], owned := [] } [] memory))
      (fun (final, values) => values = [] ∧
        read final output 8 1 = .ok (numberBytes
          ((if subtract then
            (⟨left, 8⟩ : ArgumentView).word memory 0 -
              (⟨right, 8⟩ : ArgumentView).word memory 0
          else (⟨left, 8⟩ : ArgumentView).word memory 0 +
              (⟨right, 8⟩ : ArgumentView).word memory 0)).toNat 8))

/-- One caller proof composes either checked helper, including overlapping output. -/
theorem composed (subtract : Bool) : Composed subtract := by
  intro memory left right output call
  apply WP.load_call_store (helper_checked subtract rfl)
    ((⟨left, 8⟩ : ArgumentView).word memory 0,
      (⟨right, 8⟩ : ArgumentView).word memory 0) id left right output
    rfl (by rfl) rfl rfl rfl rfl (fun _ _ => rfl) call rfl trivial (fun _ => rfl)
  intro middle value after result written
  have readback := write_readback _ _ _ _ _ written
  simp only [numberBytes, List.length_map, List.length_range] at readback
  have value_eq := result.post.2
  cil_contract_steps [caller]
  exact ⟨rfl, value_eq ▸ readback⟩

#print axioms composed

/-- Addition instantiates the shared segment with the addition contract. -/
theorem composed_add : Composed false := composed false

#print axioms composed_add

/-- Subtraction instantiates the same segment with the subtraction contract. -/
theorem composed_subtract : Composed true := composed true

#print axioms composed_subtract

/-- A checked helper returns its supplied result without changing the readable input. -/
def viewResult (value : CIL.Value) : MethodContract Reference Unit where
  args input := [.reference (.address input), .scalar value]
  results _ := [.scalar value]
  pre input memory := ValidCall memory [words input] []
  footprint _ := []
  post _ initial final _ := final = initial.enterActivation

/-- The result helper keeps the argument's exact scalar or aggregate encoding. -/
@[cil_code] def resultHelper : CIL.Method :=
  { locals := [], returnsValue := true, code := [.ldarg 1, .ret] }

/-- A wrapper forwards both arguments and the helper's checked result. -/
@[cil_code] def resultWrapper (narrow : Option CIL.NarrowKind) : CIL.Method :=
  { locals := [], returnsValue := true, code := forwarderCode [0, 1] (Tests.callee 2),
    links := [(2, .direct 1)],
    declared := { returnType := match narrow with
      | none => .primitive .int64
      | some .signed8 => .primitive .sbyte
      | some .unsigned8 => .primitive .byte
      | some .signed16 => .primitive .int16
      | some .unsigned16 => .primitive .uint16 } }

/-- The same forwarding proof preserves the valid-call precondition and exact result encoding. -/
theorem forwards_view_result (value : CIL.Value) (narrow : Option CIL.NarrowKind)
    (numeric : numericValue value = true)
    (known : value.hasUnspecified = false)
    (unchanged : ReturnsUnchanged narrow [.scalar value]) :
    ((viewResult value).withArgs (viewResult value).args
      (fun _ initial final _ => final = initial.enterActivation.enterActivation)).Holds
      [resultWrapper narrow, resultHelper] 0 := by
  have helperHolds : (viewResult value).Holds [resultWrapper narrow, resultHelper] 1 := by
    intro input memory call
    change ValidCall memory [words input] [] at call
    have formed : form memory input = .ok input :=
      call.input_formed (input := words input) (by simp)
    have valid : ∀ memory, checkedValue memory (.scalar value) = .ok (.scalar value) :=
      fun memory => by simp only [checkedValue, numeric, ↓reduceIte]
    apply WP.enter (body := resultHelper) rfl
      (by simp [viewResult, checkedValue, formValue, checkedAt, numeric, formed,
        Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]) rfl
    apply WP.step rfl rfl (step_load_unchanged rfl (valid memory.enterActivation) (.plain rfl))
    apply WP.returned rfl rfl
      (step_return_unchanged (narrow := none) rfl rfl
        (by simpa [Value.hasUnspecified] using known)
        (by simp [valid] <;> rfl) trivial) (by simp [valid] <;> rfl)
    exact ⟨Confined.enterActivation [] memory, (), rfl, rfl⟩
  exact helperHolds.forward (loads := [0, 1]) (narrow := narrow)
    rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by cases narrow with | none => rfl | some kind => cases kind <;> rfl⟩ (fun _ => rfl)
    (fun _ _ _ => plainLoads_unchanged (fun _ _ => rfl) _)
    (fun _ _ _ _ member => .inl member)
    (fun _ _ _ => by simpa only [viewResult, List.any_cons, List.any_nil,
      Value.hasUnspecified, Bool.false_or, Bool.or_false] using known)
    (fun _ _ _ _ _ => unchanged)
    (fun _ memory call => ⟨memory.enterActivation_setup.wellFormed call.wellFormed,
      fun input member => by
        obtain ⟨bytes, read⟩ := call.readable input member
        exact ⟨bytes, (read_enterActivation _ _ _ _).trans read⟩, call.writable⟩)
    (fun _ _ _ _ _ post => post)

#print axioms forwards_view_result

/-- A read-only word result uses the shared forwarding proof and preserves caller memory. -/
theorem readonly_view_forward :
    ((viewResult (.i64 7)).withArgs (viewResult (.i64 7)).args
      (fun _ initial final _ => final = initial.enterActivation.enterActivation)).Holds
      [resultWrapper none, resultHelper] 0 :=
  forwards_view_result (.i64 7) none rfl rfl trivial

#print axioms readonly_view_forward

/-- A reporting flag remains unchanged by the wrapper's narrowed return. -/
theorem flag_view_forward :
    ((viewResult (.i32 1)).withArgs (viewResult (.i32 1)).args
      (fun _ initial final _ => final = initial.enterActivation.enterActivation)).Holds
      [resultWrapper (some .unsigned8), resultHelper] 0 :=
  forwards_view_result (.i32 1) (some .unsigned8) rfl rfl ⟨1, rfl, rfl⟩

#print axioms flag_view_forward

/-- An aggregate result retains its complete byte list through the same forwarding rule. -/
theorem aggregate_view_forward (bytes : List (BitVec 8)) :
    ((viewResult (.aggregate bytes)).withArgs (viewResult (.aggregate bytes)).args
      (fun _ initial final _ => final = initial.enterActivation.enterActivation)).Holds
      [resultWrapper none, resultHelper] 0 :=
  forwards_view_result (.aggregate bytes) none rfl rfl trivial

#print axioms aggregate_view_forward

/-- `ValidCall.input_vector256_pack_read` bridges a 32-byte view to `numberBytes` of `pack256`. -/
theorem vector256_pack_bridge (memory : Memory) (input : Reference)
    (call : ValidCall memory [words input] []) :
    read memory input 32 1 =
      .ok (numberBytes (CIL.Vector.pack256 ((words input).word memory 0)
        ((words input).word memory 8) ((words input).word memory 16)
        ((words input).word memory 24)).toNat 32) :=
  call.input_vector256_pack_read (words input) (by simp) rfl

#print axioms vector256_pack_bridge

/-- `ValidCall.checked_args` checks mixed input, output, and scalar arguments in one step. -/
theorem valid_call_checked_args (memory : Memory) (left out : Reference) (n : CIL.W64)
    (call : ValidCall memory [words left] [words out]) :
    ([.reference (.address left), .readOnlyReference (.address left),
      .reference (.address out), .scalar (.i64 n)] : List Value).mapM (checkedValue memory) =
      .ok [.reference (.address left), .readOnlyReference (.address left),
        .reference (.address out), .scalar (.i64 n)] := by
  apply ValidCall.checked_args
  intro value member
  rcases List.mem_cons.mp member with rfl | member
  · exact call.checked_input (List.mem_cons_self)
  rcases List.mem_cons.mp member with rfl | member
  · exact call.checked_input_readOnly (List.mem_cons_self)
  rcases List.mem_cons.mp member with rfl | member
  · exact call.checked_output (List.mem_cons_self)
  rcases List.mem_singleton.mp member with rfl
  rfl
#print axioms valid_call_checked_args

end Tests.CallingFields
