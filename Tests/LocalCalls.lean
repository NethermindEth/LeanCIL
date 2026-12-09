import CIL.Safety.LocalCalls
import CIL.Safety.Forwarders
import CIL.Safety.WideMultiply
import Tests.LoopFrames
import Tests.Support

/-!
# Private outputs of checked helpers

A wide-multiply helper writes the low word through an out reference and returns the high word.
Its caller retains initialized vector snapshots alongside an initially unknown word home.
The same transition applies to vector outputs without assuming any previous initialization.
-/

namespace Tests.LocalCalls
open CIL.Safety

/-- The static unsigned multiplication overload taking a low-word destination. -/
private def multiplyMethod : CIL.Extraction.MethodRef :=
  let word := CIL.Extraction.TypeExpr.primitive .uint64
  { owner := .atom CIL.Extraction.runtimeScope "System.Math" .classType, name := name!"BigMul",
    hasThis := false, genericArity := 0, parameters := [word, word, .byref word],
    returnType := word }

/-- The checked body of an unsigned wide multiply with an out reference. -/
@[cil_code] def multiplyBody : CIL.Method :=
  { locals := [], returnsValue := true,
    code := [.ldarg 0, .ldarg 1, .ldarg 2, .call multiplyMethod {}, .ret] }

cil_runtime_models multiplyBody

/-- Inputs name the two factors and the actual low-word destination. -/
structure BinaryOutputInput where
  left : CIL.W64
  right : CIL.W64
  low : Reference

/-- Multiplication initializes the low word and returns the exact high word, confined to the
    destination. It does not require the destination to have an initial value. -/
def multiplyContract : MethodContract BinaryOutputInput CIL.W64 where
  args input := [.scalar (.i64 input.left), .scalar (.i64 input.right),
    .reference (.address input.low)]
  results value := [.scalar (.i64 value)]
  pre input memory := access memory input.low 8 1 true = .ok ()
  footprint input := [(input.low, 8)]
  post input _ final high := high = CIL.WideMultiply.high64 input.left input.right ∧
    read final input.low 8 1 = .ok (numberBytes (input.left * input.right).toNat 8)

/-- The helper contract follows from its actual checked instructions and a successful write. -/
theorem multiply_holds {program : CIL.Program} {callee : Nat}
    (found : program[callee]? = some multiplyBody) : multiplyContract.Holds program callee := by
  intro input memory writable
  obtain ⟨final, written, _, readback⟩ := store_word64 (input.left * input.right) writable
  have formed := access_reference_valid _ _ _ _ _ writable
  cil_contract_steps [found, formed]
  refine run_next_exists _ found rfl (step_bigMul64_of_write (pc := 3) rfl
    multiplyBody_model3 written) ?_
  cil_contract_steps [found]
  exact ⟨Confined.write written (by simp [numberBytes_length]),
    CIL.WideMultiply.high64 input.left input.right, rfl, rfl, readback⟩

#print axioms multiply_holds

/-- A real helper invocation replaces the selected word snapshot and preserves a vector in
    any other local. The result contains both the exact low word and the exact high word. -/
theorem multiply_updates_mixed_frame {program : CIL.Program} {callee : Nat}
    {caller current : Memory} {kinds : List CIL.LocalKind} {slots : List LocalSlot}
    {known : Nat → Option CIL.Value} {low : Reference}
    (context : LoopFrame [] caller current kinds slots known)
    (found : program[callee]? = some multiplyBody)
    (slot : slots[0]? = some (.bytes .word64 low)) (left right : CIL.W64)
    (free : HandlerFree program := by handler_free) :
    WP (Execution (fun fuel => invoke program fuel callee
      [.scalar (.i64 left), .scalar (.i64 right), .reference (.address low)] current))
      (fun (final, values) => values = [.scalar (.i64 (CIL.WideMultiply.high64 left right))] ∧
        LoopFrame [] caller final kinds slots (rememberLocal known 0 (.i64 (left * right)))) := by
  have execution := (multiply_holds found ⟨left, right, low⟩ current
    (context.homes.writable_at slot)).frame
    (assertion := fun result => result.1.WellFormed) (initial := (current, []))
    context.wellFormed (fun _ _ invoked formed =>
      invoke_preserves_wellFormed _ _ _ _ _ _ _ formed invoked)
  apply execution.consequence
  rintro ⟨final, values⟩ ⟨⟨confined, high, encoded, correct⟩, formed⟩
  obtain ⟨rfl, loaded⟩ := correct
  exact ⟨encoded,
    context.after_local_write 0 .word64 low (.i64 (left * right)) (left * right).toNat
      slot confined formed rfl loaded⟩

#print axioms multiply_updates_mixed_frame

/-- A caller returns its low-word local after the helper returned the high word. -/
@[cil_code] def callerBody : CIL.Method :=
  { locals := [.unmodeled, .v256 42], localKinds := [.word64, .vector256],
    returnsValue := true,
    code := [.ldarg 0, .ldarg 1, .ldloca 0, .call (Tests.callee 3) {}, .pop, .ldloc 0, .ret],
    links := [(3, .direct 1)] }

bind_entry callerEntry (memory : Memory) (left right : CIL.W64)
    (formed : memory.WellFormed) := callerBody
  with [.scalar (.i64 left), .scalar (.i64 right)] from memory allocating formed

/-- The checked call rule carries the low-word snapshot through the caller's load and return.
    The vector and all other known homes remain in the named frame evidence at the call boundary. -/
theorem caller_loads_helper_output {caller current : Memory} {frame : Frame}
    {known : Nat → Option CIL.Value} {low : Reference}
    (context : LoopFrame [] caller current callerBody.localKinds frame.locals known)
    (slot : frame.locals[0]? = some (.bytes .word64 low)) (left right : CIL.W64)
    {entered : Memory}
    (setup : enterFrame callerBody [.scalar (.i64 left), .scalar (.i64 right)] caller =
      .ok (frame, entered)) :
    WP (Execution (fun fuel => run [callerBody, multiplyBody] fuel 0 3
      [.scalar (.i64 left), .scalar (.i64 right)] frame
      [.reference (.address low), .scalar (.i64 right), .scalar (.i64 left)] current))
      (fun (final, values) => Confined [] caller final ∧
        values = [.scalar (.i64 (left * right))]) := by
  have formed := context.form_home 0 slot
  apply WP.local_call context (multiply_holds (callee := 1) (by rfl)) ⟨left, right, low⟩
    (by rfl) (by rfl) (by cil_checked_step [formed]) (context.homes.writable_at slot)
    0 .word64 low slot rfl (fun _ => .i64 (left * right)) (fun _ => (left * right).toNat)
    (fun _ => rfl) (fun _ _ result => result.2)
  intro final high result updated
  have loaded := updated.snapshots.load (index := 0) (.i64 (left * right)) rfl
    (body := callerBody) (pc := 5)
    (args := [.scalar (.i64 left), .scalar (.i64 right)]) (stack := [])
  cil_contract_steps [loaded]
  exact ⟨(updated.leave setup).1, rfl⟩

#print axioms caller_loads_helper_output

/-- The whole caller allocates an unknown word and an initialized vector, calls the checked
    helper, reloads its private output and returns after the actual frame teardown. -/
theorem caller_invokes (memory : Memory) (formed : memory.WellFormed) (left right : CIL.W64) :
    WP (Execution (fun fuel => invoke [callerBody, multiplyBody] fuel 0
      [.scalar (.i64 left), .scalar (.i64 right)] memory))
      (fun (final, values) => Confined [] memory final ∧
        values = [.scalar (.i64 (left * right))]) := by
  obtain ⟨low, vector, entered, setup⟩ := callerEntry.checked memory left right formed
  have context := setup.frame []
  have suffix := caller_loads_helper_output
    (frame := callerEntry.frame memory low vector) context (by rfl) left right setup.setup
  apply WP.enter (by rfl) (by rfl) setup.setup
  cil_contract_steps [callerEntry.frame] until suffix

#print axioms caller_invokes

/-- Omitting the helper exposes the actual uninitialized local read, at its checked location. -/
theorem uninitialized_output_rejected :
    invoke [{ callerBody with code := [.ldloc 0, .ret] }] 1 0 [] Memory.empty =
      .error ⟨0, 0, .memory .uninitialized (.address ⟨0, 0⟩) 8⟩ := by
  rfl

#print axioms uninitialized_output_rejected

/-- A returned address to a private home is checked after teardown and cannot escape. -/
theorem escaped_home_rejected :
    invoke [{ callerBody with code := [.ldloca 0, .ret] }] 2 0 [] Memory.empty =
      .error ⟨0, 1, .memory .expiredLifetime (.address ⟨0, 0⟩) 0⟩ := by
  rfl

#print axioms escaped_home_rejected

/-- Linking the call to a missing method fails at the actual call instruction. -/
theorem wrong_helper_rejected :
    invoke [{ callerBody with links := [(3, .direct 2)] }, multiplyBody]
      4 0 [.scalar (.i64 2), .scalar (.i64 3)] Memory.empty =
      .error ⟨0, 3, .invalidState⟩ := by
  rfl

#print axioms wrong_helper_rejected

/-- Writing the vector home instead of the selected word leaves the word uninitialized. -/
theorem wrong_output_home_rejected :
    invoke [{ callerBody with code := callerBody.code.set 2 (.ldloca 1) }, multiplyBody]
      10 0 [.scalar (.i64 2), .scalar (.i64 3)] Memory.empty =
      .error ⟨0, 5, .memory .uninitialized (.address ⟨0, 0⟩) 8⟩ := by
  rfl

#print axioms wrong_output_home_rejected

/-- Checked allocation evidence cannot describe two private slots as the same home. -/
theorem aliased_private_homes_rejected {caller current : Memory}
    {known : Nat → Option CIL.Value} (home : Reference) :
    ¬ LoopFrame [] caller current [.word64, .vector256]
      [.bytes .word64 home, .bytes .vector256 home] known := by
  intro context
  exact context.homes.distinct 0 1 .word64 .vector256 home home (by decide) rfl rfl rfl

#print axioms aliased_private_homes_rejected

/-- A vector helper output replaces its whole snapshot while retaining distinct scalar homes. -/
theorem vector_output {caller current after : Memory} {kinds : List CIL.LocalKind}
    {slots : List LocalSlot} {known : Nat → Option CIL.Value} {home : Reference}
    (context : LoopFrame [] caller current kinds slots known) (vector : BitVec 256)
    (slot : slots[1]? = some (.bytes .vector256 home))
    (confined : Confined [(home, 32)] current after) (formed : after.WellFormed)
    (loaded : read after home 32 1 = .ok (numberBytes vector.toNat 32)) :
    LoopFrame [] caller after kinds slots (rememberLocal known 1 (.v256 vector)) :=
  context.after_local_write 1 .vector256 home (.v256 vector) vector.toNat slot confined
    formed rfl loaded

#print axioms vector_output

/-- Updating a snapshot cannot validate the value that an overlapping write replaced. -/
theorem stale_snapshot_rejected {current after : Memory} {home : Reference}
    (written : write current home (numberBytes 6 4) 1 = .ok after) :
    ¬ LocalSnapshots after [.bytes .word32 home] (knownLocals [some (.i32 5)]) :=
  Tests.LoopFrames.overwritten_forgets written

#print axioms stale_snapshot_rejected

/-- The wrapped word of an addition or subtraction helper. -/
def arithmeticWord (subtract : Bool) (left right : CIL.W64) : CIL.W64 :=
  if subtract then left - right else left + right

/-- The exact unsigned carry or borrow bit returned by the scalar helper. -/
def arithmeticFlag (subtract : Bool) (left right : CIL.W64) : CIL.W32 :=
  if (if subtract then left < right else left + right < left) then 1 else 0

/-- Both helpers store their wrapped word before returning the unsigned carry or borrow. -/
@[cil_code] def arithmeticBody (subtract : Bool) : CIL.Method :=
  { locals := [], returnsValue := true,
    code := [.ldarg 2, .ldarg 0, .ldarg 1, if subtract then .sub else .add, .stind .i8] ++
      (if subtract then [.ldarg 0, .ldarg 1] else [.ldarg 0, .ldarg 1, .add, .ldarg 0]) ++
      [.clt_un, .ret] }

/-- Arithmetic output storage needs write authority, while the returned flag remains exact. -/
def arithmeticContract (subtract : Bool) : MethodContract BinaryOutputInput CIL.W32 where
  args := multiplyContract.args
  results value := [.scalar (.i32 value)]
  pre := multiplyContract.pre
  footprint := multiplyContract.footprint
  post input _ final flag := flag = arithmeticFlag subtract input.left input.right ∧
    read final input.low 8 1 =
      .ok (numberBytes (arithmeticWord subtract input.left input.right).toNat 8)

/-- Scalar carry and borrow contracts follow from the checked store and comparison. -/
theorem arithmetic_holds (subtract : Bool) {program : CIL.Program} {callee : Nat}
    (found : program[callee]? = some (arithmeticBody subtract)) :
    (arithmeticContract subtract).Holds program callee := by
  intro input memory writable
  obtain ⟨final, written, _, readback⟩ :=
    store_word64 (arithmeticWord subtract input.left input.right) writable
  have formed := access_reference_valid _ _ _ _ _ writable
  have stored := step_stind_i8_of_write written
  cases subtract <;>
    cil_contract_steps [found, formed, stored, arithmeticBody, arithmeticContract,
      multiplyContract, arithmeticWord, arithmeticFlag]
  all_goals exact ⟨Confined.write written (by simp [numberBytes_length]), _, rfl, rfl, readback⟩

#print axioms arithmetic_holds

/-- Carry and borrow helpers compose with the same mixed-home caller and named frame evidence. -/
theorem arithmetic_caller (subtract : Bool) (memory : Memory) (formed : memory.WellFormed)
    (left right : CIL.W64) :
    WP (Execution (fun fuel => invoke [callerBody, arithmeticBody subtract] fuel 0
      [.scalar (.i64 left), .scalar (.i64 right)] memory))
      (fun (final, values) => Confined [] memory final ∧
        values = [.scalar (.i64 (arithmeticWord subtract left right))]) := by
  obtain ⟨low, vector, entered, setup⟩ := callerEntry.checked memory left right formed
  have context := setup.frame []
  apply WP.enter (by rfl) (by rfl) setup.setup
  cil_contract_steps [callerEntry.frame]
  apply WP.exists_execution
  apply WP.local_call context
    (arithmetic_holds subtract (program := [callerBody, arithmeticBody subtract])
      (callee := 1) rfl) ⟨left, right, low⟩
    rfl rfl (by cil_checked_step [callerEntry.frame, context.form_home 0 (by rfl)])
    setup.storage0.writable 0 .word64 low rfl rfl
    (fun _ => .i64 (arithmeticWord subtract left right))
    (fun _ => (arithmeticWord subtract left right).toNat) (fun _ => rfl)
    (fun _ _ result => result.2)
  intro final flag result updated
  have loaded := updated.snapshots.load (index := 0)
    (.i64 (arithmeticWord subtract left right)) rfl (body := callerBody) (pc := 5)
    (args := [.scalar (.i64 left), .scalar (.i64 right)]) (stack := [])
  cil_contract_steps [loaded, arithmeticContract, callerEntry.frame]
  exact ⟨(updated.leave setup.setup).1, rfl⟩

#print axioms arithmetic_caller

/-- Replacing carry by borrow cannot satisfy the original helper contract. -/
theorem changed_arithmetic_helper_rejected (memory : Memory) (output : Reference)
    (writable : access memory output 8 1 true = .ok ()) :
    ¬ (arithmeticContract false).Holds [arithmeticBody true] 0 := by
  intro wrong
  obtain ⟨actualMemory, actualFlag, actual⟩ :=
    (arithmetic_holds true (program := [arithmeticBody true]) (callee := 0) rfl).result
      ⟨0, 1, output⟩ writable
  obtain ⟨claimedMemory, claimedFlag, claimed⟩ := wrong.result ⟨0, 1, output⟩ writable
  obtain ⟨actualFuel, ran⟩ := actual.invoked
  obtain ⟨claimedFuel, claimedRun⟩ := claimed.invoked
  have equal := congrArg Prod.snd (invoke_ok_unique ran claimedRun)
  have actualResult := actual.post.1
  have claimedResult := claimed.post.1
  change actualFlag = 1 at actualResult
  change claimedFlag = 0 at claimedResult
  rw [actualResult, claimedResult] at equal
  exact (by decide : ([.scalar (.i32 1)] : List Value) ≠ [.scalar (.i32 0)]) equal

#print axioms changed_arithmetic_helper_rejected

/-- Method reference for `FillAggregate(ulong, ulong, out Pair16)`. -/
private def fillAggregateMethod : CIL.Extraction.MethodRef :=
  let word := CIL.Extraction.TypeExpr.primitive .uint64
  { owner := .atom CIL.Extraction.runtimeScope "Sample" .classType, name := name!"FillAggregate",
    hasThis := false, genericArity := 0, parameters := [word, word, .byref word],
    returnType := .void }

/-- A void helper that fills a 16-byte aggregate output with two caller-supplied words. -/
def fillAggregateBody : CIL.Method where
  returnsValue := false
  code := [.ldarg 2, .ldarg 0, .stind .i8, .ldarg 2, .ldc_i4 8, .conv_i, .add, .ldarg 1,
    .stind .i8, .ret]
  locals := []
  localKinds := []

/-- An operator-shaped forwarder that passes a fresh 16-byte aggregate local to `FillAggregate`,
    then loads and returns it. -/
def aggregateForwarderBody : CIL.Method where
  returnsValue := true
  code := outReturnForwarderCode [0, 1] fillAggregateMethod
  locals := [.unmodeled]
  localKinds := [.aggregate 16]
  links := [(3, .direct 1)]

/-- `FillAggregate` writes `left` and `right` as 16 bytes into its output reference. -/
def fillAggregateContract : MethodContract (CIL.W64 × CIL.W64 × Reference) Unit where
  args input := [.scalar (.i64 input.1), .scalar (.i64 input.2.1),
    .reference (.address input.2.2)]
  results _ := []
  pre input memory := memory.WellFormed ∧ access memory input.2.2 16 1 true = .ok ()
  footprint input := [(input.2.2, 16)]
  post input _ final _ := read final input.2.2 16 1 =
    .ok (numberBytes input.1.toNat 8 ++ numberBytes input.2.1.toNat 8)

/-- Returning-aggregate contract whose output carries the 16-byte payload. -/
def aggregateReturnContract : MethodContract (CIL.W64 × CIL.W64) (List (BitVec 8)) where
  args input := [.scalar (.i64 input.1), .scalar (.i64 input.2)]
  results bytes := [.scalar (.aggregate bytes)]
  pre _ memory := memory.WellFormed
  footprint _ := []
  post input _ _ bytes := bytes = numberBytes input.1.toNat 8 ++ numberBytes input.2.1.toNat 8

/-- `localWidth` simplifies on concrete aggregate kinds so readback goals match numeric widths. -/
theorem localWidth_aggregate_simpa (memory : Memory) (home : Reference)
    (bytes : List (BitVec 8)) (readback : read memory home 32 1 = .ok bytes) :
    read memory home (localWidth (.aggregate 32)) 1 = .ok bytes := by
  simpa using readback

#print axioms localWidth_aggregate_simpa

/-- `forward_out_return` lifts any void helper that fills a private aggregate local into a
    returning operator contract with an empty footprint. -/
theorem aggregate_forwarder_holds
    (innerHolds : fillAggregateContract.Holds [aggregateForwarderBody, fillAggregateBody] 1) :
    aggregateReturnContract.Holds [aggregateForwarderBody, fillAggregateBody] 0 :=
  MethodContract.Holds.forward_out_return
    (outer := aggregateReturnContract)
    (inner := { fillAggregateContract with
      results := fun (_ : List (BitVec 8)) => []
      post := fun input _ final out =>
        out = numberBytes input.1.toNat 8 ++ numberBytes input.2.1.toNat 8 ∧
        read final input.2.2 16 1 = .ok out })
    (loads := [0, 1]) (narrow := none) (kind := .aggregate 16) (initial := .unmodeled)
    (fun input home => (input.1, input.2, home))
    (by
      intro input memory pre
      obtain ⟨fuel, res, invoked, framed, _, same, readback⟩ := innerHolds input memory pre
      exact ⟨fuel, res, invoked, framed,
        numberBytes input.1.toNat 8 ++ numberBytes input.2.1.toNat 8, same, rfl, readback⟩)
    rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, nofun, fun _ _ => nofun, fun _ => nofun, fun _ => nofun,
      fun _ => nofun, nofun, .inl rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun _ _ => rfl)
    (fun _ _ formed => ⟨formed, fun value member => by
      simp only [aggregateReturnContract, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> trivial,
      fun value member => by
        simp only [aggregateReturnContract, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> rfl⟩)
    (fun _ _ _ _ => plainLoads_unchanged (by decide) _)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ enteredFormed _ writable _ => ⟨enteredFormed, by simpa using writable⟩)
    (fun _ _ _ _ _ _ _ _ _ ⟨_, readback⟩ => ⟨_, by simpa using readback, rfl⟩)
    (fun _ _ _ _ fresh _ member => Or.inl (List.mem_singleton.mp member ▸ fresh))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨eq, _⟩ => eq)

#print axioms aggregate_forwarder_holds

/-- A 32-byte aggregate value encoding using `numberBytes`, matching consumer value types. -/
private def aggregateValueEncoding (bits : BitVec 256) : CIL.Value :=
  .aggregate (numberBytes bits.toNat 32)

/-- A method whose second parameter is a by-value 32-byte aggregate parameter home. -/
private def byValueAggregateMethod : CIL.Method := {
  code := [.ret]
  locals := []
  localKinds := []
  parameterHomes := [(1, .aggregate 32)]
  returnsValue := false }

bind_entry byValueAggregateEntry (this : Reference) (bits : BitVec 256) (memory : Memory)
    (formed : memory.WellFormed) :=
  byValueAggregateMethod with [.reference (.address this), .scalar (aggregateValueEncoding bits)]
    from memory allocating formed

#print axioms byValueAggregateEntry.checked

/-- A method mixing byte-backed numeric locals with a null managed-reference local. -/
private def mixedReferenceLocalMethod : CIL.Method := {
  code := [.ret]
  locals := [.i64 0, .nullRef, .i64 0]
  localKinds := [.word64, .reference, .word64]
  returnsValue := false }

bind_entry mixedReferenceLocalEntry (memory : Memory) (formed : memory.WellFormed) :=
  mixedReferenceLocalMethod with [] from memory allocating formed

#print axioms mixedReferenceLocalEntry.checked

/-- `bind_entry` emits `Checked.staticWorld` so consumers can carry `StaticWorldValid` across
    entry without hand-invoking `enterFrame_preserves_static_world`. -/
theorem mixedReferenceLocalEntry_carries_static_world (descriptors : List CIL.StaticDescriptor)
    (memory : Memory) (formed : memory.WellFormed)
    (world : StaticWorldValid descriptors memory) :
    ∃ h0 h2 entered, StaticWorldValid descriptors entered ∧
      mixedReferenceLocalEntry.Checked memory formed h0 h2 entered := by
  obtain ⟨h0, h2, entered, enter⟩ := mixedReferenceLocalEntry.checked memory formed
  exact ⟨h0, h2, entered, enter.staticWorld descriptors formed world, enter⟩

#print axioms mixedReferenceLocalEntry_carries_static_world

open Lean Elab Term in
/-- Elaborate a literal `n`-deep `List.cons` spine of `.nop` instructions followed by `.ret`,
    exceeding default `maxRecDepth` (512) if `simp` ever traverses `body.code`. -/
local elab "literal_nop_code " n:num : term => do
  let instTy := Lean.mkConst ``CIL.Instruction
  let mut list := Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) instTy
    (Lean.mkConst ``CIL.Instruction.ret)
    (Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) instTy)
  for _ in [:n.getNat] do
    list := Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) instTy
      (Lean.mkConst ``CIL.Instruction.nop) list
  return list

set_option maxRecDepth 4096 in
private def longBodyMethod : CIL.Method := {
  code := literal_nop_code 750
  locals := [.i64 0, .i64 0]
  localKinds := [.word64, .word64]
  returnsValue := false }

bind_entry longBodyEntry (memory : Memory) (formed : memory.WellFormed) :=
  longBodyMethod with [] from memory allocating formed

#print axioms longBodyEntry.checked

/-- Advancing a caller pointer before a confined call gives the same reference after it, even when
    the call wrote the bytes the pointer names. -/
theorem add_after_confined (before after : Memory) (base next : Reference)
    (framed : Confined [(base, 16)] before after) (formed : before.WellFormed)
    (added : CIL.Safety.add before base 8 1 = .ok next) :
    CIL.Safety.add after base 8 1 = .ok next :=
  framed.add formed added

#print axioms add_after_confined

end Tests.LocalCalls
