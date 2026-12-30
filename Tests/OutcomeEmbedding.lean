import CIL.Embedding.Tactic
import CIL.Safety.Embedding.Outcomes
import CIL.Safety.Embedding.DeadLocals
import CIL.Safety.RuntimeExceptions
import CIL.Safety.SymbolicExecution
import Tests.Support

/-! Outcome contracts proved over literal bodies transfer to an extraction that inserts an
    excluded dead block in the throwing helper and renumbers its throw. -/
namespace Tests.OutcomeEmbedding

open CIL CIL.Safety

def outOfRange : ExceptionType := .argumentOutOfRange

/-- `Outer(v) => Check(v)`: any exception comes from the helper. -/
@[cil_code] def outer : Method :=
  { returnsValue := true, locals := [], code := [.ldarg 0, .call (Tests.callee 1) {}, .ret],
    links := [(1, .direct 1)] }

/-- `Check(v) => v > 100 ? throw new ArgumentOutOfRangeException() : v`, as the proof states it. -/
@[cil_code] def check : Method := { returnsValue := true, locals := [], code :=
  [.ldarg 0, .ldc_i4 100, .conv_i8, .bgt_un 6, .ldarg 0, .ret, .throw outOfRange] }

/-- `check` as the profile-specific extraction emits it: a dead block moves the throw to pc 7. -/
@[cil_code] def extractedCheck : Method := { returnsValue := true, locals := [], code :=
  [.ldarg 0, .ldc_i4 100, .conv_i8, .bgt_un 7, .ldarg 0, .ret,
    .unadmitted 0, .throw outOfRange] }

@[cil_code] def literal : Program := [outer, check]
@[cil_code] def extracted : Program := [outer, extractedCheck]

theorem literal_set : literal = extracted.set 1 check := rfl

theorem check_embeds : MethodEmbeds extracted 1 check := by cil_embed

def raisesAbove (v : W64) : Option ExceptionIdentity :=
  if v ≤ 100 then none else some (.runtime outOfRange)

def checkContract : OutcomeContract W64 W64 where
  args v := [.scalar (.i64 v)]
  results out := [.scalar (.i64 out)]
  pre _ _ := True
  footprint _ := []
  post v _ _ out := out = v
  raises v _ := raisesAbove v

def outerContract : OutcomeContract W64 W64 := checkContract

theorem check_holds : checkContract.Holds literal 1 := by
  rintro v m -
  by_cases within : v ≤ 100
  · have bound : ¬ 100#64 < v := by simpa using within
    simp only [checkContract, raisesAbove, within, ite_true]
    cil_contract_steps [bound]
    exact ⟨Confined.enterActivation _ m, _, rfl, rfl⟩
  · have bound : 100#64 < v := by simpa using within
    simp only [checkContract, raisesAbove, within, ite_false]
    cil_raise_steps [bound]

/-- The in-range half of `Check` as a plain method contract: no throw is named, so `pre` excludes it. -/
def checkInRange : MethodContract W64 W64 where
  args v := [.scalar (.i64 v)]
  results out := [.scalar (.i64 out)]
  pre v _ := v ≤ 100
  footprint _ := []
  post v _ _ out := out = v

theorem check_in_range : checkInRange.Holds literal 1 := by
  rintro v m (within : v ≤ 100)
  have bound : ¬ 100#64 < v := by simpa using within
  refine MethodContract.Holds.intro m.enterActivation _ ?_ (Confined.enterActivation _ m) rfl
  cil_checked_steps [bound]

-- The method contract transfers to the extraction without reading `extractedCheck`.
theorem extracted_in_range : checkInRange.Holds extracted 1 := check_embeds.method_holds (literal_set ▸ check_in_range)

theorem outer_call : outer.code[1]? = some (.call (Tests.callee 1)) := rfl

/-- `Outer` propagates the helper's exception and returns its result, read off the helper's contract. -/
theorem outer_holds (checkHolds : checkContract.Holds literal 1) : outerContract.Holds literal 0 := by
  rintro v m -
  dsimp only [outerContract, checkContract]
  cases raised : raisesAbove v with
  | some exception =>
    cil_raise_steps []
    exact run_call_raises_of_contract checkHolds v rfl outer_call (by cil_checked_step []) rfl
      rfl trivial raised
  | none =>
    apply WP.exists_execution
    apply WP.enter rfl (by rfl) (by rfl)
    apply WP.step rfl (by rfl) (by cil_checked_step [])
    apply WP.call rfl outer_call (by cil_checked_step [])
      ((WP.adequate (post := fun result =>
        Confined [] m.enterActivation result.1 ∧
          checkContract.Returns v m.enterActivation result.1 result.2)).mpr
        (checkHolds.returning (initial := m.enterActivation) trivial raised))
    rintro final values ⟨framed, out, rfl, same⟩
    subst out
    apply WP.returned rfl (by rfl) (by cil_checked_step []) (by rfl)
    exact ⟨(Confined.enterActivation _ m).trans framed, _, rfl, rfl⟩

-- Both contracts transfer to the extraction; neither proof reads `extractedCheck`.
theorem extracted_check : checkContract.Holds extracted 1 := check_embeds.holds (literal_set ▸ check_holds)

theorem extracted_outer : outerContract.Holds extracted 0 :=
  check_embeds.holds (literal_set ▸ outer_holds check_holds)

-- Each branch of the transferred contract is available on the extraction.
example (m : Safety.Memory) : Raises extracted 1 [.scalar (.i64 101)] m (.runtime outOfRange) :=
  extracted_check.raising (input := 101) trivial (by show raisesAbove 101 = _; decide)

example (m : Safety.Memory) : Raises extracted 0 [.scalar (.i64 101)] m (.runtime outOfRange) :=
  extracted_outer.raising (input := 101) trivial (by show raisesAbove 101 = _; decide)

example (m : Safety.Memory) : ∃ fuel final, Safety.invoke extracted fuel 0 [.scalar (.i64 100)] m = .ok (final, [.scalar (.i64 100)]) := by
  obtain ⟨final, out, call⟩ := extracted_outer.result (input := 100) (initial := m)
    trivial (by show raisesAbove 100 = _; decide)
  have same := call.post
  subst out
  exact exists_comm.mpr ⟨final, call.invoked⟩

/-! The relocated fault location: the literal body throws at pc 6 of method 1, the extraction at pc 7. -/

def empty : Safety.Memory := { allocations := fun _ => none, cells := fun _ _ => ⟨0, false⟩, views := [], nextIdentity := 0 }

/-- The pc map `cil_embed` finds, stated so the relocation can be computed. -/
theorem check_embeds_at : Embeds check extractedCheck [0, 1, 2, 3, 4, 5, 7] := by
  constructor <;> rfl

theorem literal_direct : Safety.invoke literal 10 1 [.scalar (.i64 101)] empty = .error ⟨1, 6, .thrown outOfRange⟩ := rfl

theorem literal_propagated : Safety.invoke literal 10 0 [.scalar (.i64 101)] empty = .error ⟨1, 6, .thrown outOfRange⟩ := rfl

theorem extracted_direct : Safety.invoke extracted 10 1 [.scalar (.i64 101)] empty = .error ⟨1, 7, .thrown outOfRange⟩ :=
  Embeds.invoke_raise (program := extracted) (index := 1) (exception := .runtime outOfRange)
    rfl check_embeds_at literal_direct rfl

-- The helper's location is relocated by the helper's map; the caller's method is never blamed.
theorem extracted_propagated : Safety.invoke extracted 10 0 [.scalar (.i64 101)] empty = .error ⟨1, 7, .thrown outOfRange⟩ :=
  Embeds.invoke_raise (program := extracted) (index := 1) (exception := .runtime outOfRange)
    rfl check_embeds_at literal_propagated rfl

-- The relocation is the embedding's map, not the identity.
example : (⟨1, 6, .thrown outOfRange⟩ : LocatedFault).relocate
    (fun j => if j = 1 then Embedding.rename [0, 1, 2, 3, 4, 5, 7] extractedCheck.code.length else id) =
    ⟨1, 7, .thrown outOfRange⟩ := rfl

/-! A changed reachable throw condition or exception type neither embeds nor satisfies the contract. -/

def renamedException : Method :=
  { extractedCheck with code := extractedCheck.code.set 7 (.throw (some .argument)) }
def lowerBound : Method := { extractedCheck with code := extractedCheck.code.set 1 (.ldc_i4 50) }

/--
error: cil_embed: the expected body does not embed into the extracted method
method index 1
expected pc 6 maps to actual pc 7
  expected: CIL.Instruction.throw (some (CIL.ExceptionType.argumentOutOfRange))
  actual:   CIL.Instruction.throw (some (CIL.ExceptionType.argument))
  the instructions differ
-/
#guard_msgs (substring := true) in
example : MethodEmbeds [outer, renamedException] 1 check := by cil_embed

/--
error: cil_embed: the expected body does not embed into the extracted method
method index 1
expected pc 1 maps to actual pc 1
  expected: CIL.Instruction.ldc_i4 0x00000064#32
  actual:   CIL.Instruction.ldc_i4 0x00000032#32
  the instructions differ
-/
#guard_msgs (substring := true) in
example : MethodEmbeds [outer, lowerBound] 1 check := by cil_embed

/-- The renamed build throws `ArgumentException` for 101, so the transferred contract cannot hold for it. -/
example : ¬ checkContract.Holds [outer, renamedException] 1 := by
  intro holds
  obtain ⟨_, fault, ran, named⟩ := holds.raising (input := 101) (initial := empty)
    (exception := .runtime outOfRange) trivial (by decide)
  have thrown : Safety.invoke [outer, renamedException] 10 1 (checkContract.args 101) empty =
      .error ⟨1, 7, .thrown .argument⟩ := rfl
  cases invoke_unique (by simp [Stable, named]) (by simp [Stable]) ran thrown
  simp [outOfRange] at named

/-- The lowered bound throws for 60, which the contract says returns. -/
example : ¬ checkContract.Holds [outer, lowerBound] 1 := by
  intro holds
  obtain ⟨_, _, _, ran, -⟩ := holds.returning (input := 60) (initial := empty) trivial (by decide)
  have thrown : Safety.invoke [outer, lowerBound] 10 1 (checkContract.args 60) empty =
      .error ⟨1, 7, .thrown outOfRange⟩ := rfl
  cases invoke_unique (by trivial) (by simp [Stable]) ran thrown

/-! Only named throws are transported: fuel exhaustion and unsupported execution are not exceptions. -/

/-- A literal body that leaves a hole at the throw still embeds: dead code constrains nothing. -/
def holeThrow : Method := { check with code := check.code.set 6 (.unadmitted 0x7A) }

theorem hole_embeds : MethodEmbeds extracted 1 holeThrow := by cil_embed

theorem hole_faults :
    Safety.invoke (extracted.set 1 holeThrow) 10 1 [.scalar (.i64 101)] empty =
      .error ⟨1, 6, .unsupported "Opcode not admitted"⟩ := rfl

example : ¬ Transported (.error ⟨1, 6, .unsupported "Opcode not admitted"⟩ :
    Except LocatedFault (Safety.Memory × List Safety.Value)) := by
  rintro ⟨exception, thrown⟩
  cases exception <;> cases thrown

/-- The hole gives an unsupported model outcome, which cannot witness a contract refutation. -/
example : ¬ Settled (.error ⟨1, 6, .unsupported "Opcode not admitted"⟩ :
    Except LocatedFault (Safety.Memory × List Safety.Value)) := by decide

theorem literal_exhausted : Safety.invoke literal 0 1 [.scalar (.i64 101)] empty = .error ⟨1, 0, .fuelExhausted⟩ := rfl

example : ¬ Transported (.error ⟨1, 0, .fuelExhausted⟩ : Except LocatedFault (Safety.Memory × List Safety.Value)) := by
  rintro ⟨exception, thrown⟩
  cases exception <;> cases thrown

-- An exhausted run is not a throw, so it cannot be passed to the transport.
/--
but is expected to have type
  { method := 1, instruction := 0, fault := ExecutionFault.fuelExhausted }.fault =
-/
#guard_msgs (substring := true) in
example : Safety.invoke extracted 0 1 [.scalar (.i64 101)] empty = .error ⟨1, 0, .fuelExhausted⟩ :=
  Embeds.invoke_raise (program := extracted) (index := 1) (exception := .runtime outOfRange)
    rfl check_embeds_at literal_exhausted rfl

/--
info: 'Tests.OutcomeEmbedding.extracted_outer' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms extracted_outer

/--
info: 'CIL.Safety.run_outcome_refines' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms run_outcome_refines

/-- info: 'CIL.Safety.step_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_raise

/-- info: 'CIL.MethodEmbeds.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MethodEmbeds.holds

#print axioms check_in_range

/--
info: 'CIL.MethodEmbeds.method_holds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MethodEmbeds.method_holds

/--
info: 'Tests.OutcomeEmbedding.extracted_in_range' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms extracted_in_range

/-- info: 'CIL.MethodEmbeds.raises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MethodEmbeds.raises

/-- An exception class whose identity includes its declaring assembly. -/
private def readerClass : Extraction.TypeExpr := .object "Reader" "Example.ReaderException"

/-- Memory holding one live instance of the reader exception at allocation zero. -/
private def readerMemory : Safety.Memory :=
  { Safety.Memory.empty with
    nextIdentity := 1
    allocations := fun id => if id = 0 then
      some ⟨.object ⟨readerClass, [.object Extraction.coreLibraryScope "System.Exception"]⟩,
        ⟨8, 8, []⟩, true, []⟩ else none }

/-- A method that throws its argument at pc 2. -/
private def throwReader : Method :=
  { code := [.ldarg 0, .br 2, .throw], locals := [], returnsValue := false }

/-- The same throw at pc 3, beyond a dead instruction and with a dead reference local. -/
private def paddedReader : Method :=
  { code := [.ldarg 0, .br 3, .unadmitted 0, .throw], locals := [.nullRef],
    localKinds := [.reference], returnsValue := false }

/-- A contract that requires the reader exception to escape unchanged. -/
private def readerContract : OutcomeContract Unit where
  args _ := [.object (.address ⟨0, 0⟩)]
  pre _ memory := memory = readerMemory
  footprint _ := []
  post _ _ _ _ := False
  raises _ _ := some (.declared readerClass)

/-- The declared runtime class satisfies the contract before relocation. -/
theorem reader_holds : readerContract.Holds [throwReader] 0 := by
  rintro ⟨⟩ memory permitted
  change memory = readerMemory at permitted
  subst memory
  exact ⟨3, ⟨0, 2, .thrownClass readerClass⟩, by cil_kernel_rfl, rfl⟩
#print axioms reader_holds

/-- The protected throw enters a one-instruction finally handler. -/
private def readerFinally (handler : Instruction) : Method :=
  { throwReader with
    code := throwReader.code ++ [handler]
    handlers := [⟨0, 3, 3, 4, .finally⟩] }

/-- A completed finally preserves both the declared class and the original throw site. -/
theorem reader_finally : readerContract.Holds [readerFinally .endfinally] 0 := by
  rintro ⟨⟩ memory permitted
  change memory = readerMemory at permitted
  subst memory
  exact ⟨4, ⟨0, 2, .thrownClass readerClass⟩, by cil_kernel_rfl, rfl⟩
#print axioms reader_finally

/-- A replacing throw in the handler refutes the declared class outcome. -/
theorem reader_replaced :
    readerContract.RefutedCLR [readerFinally (.throw (some .argument))] 0 := by
  refine OutcomeContract.RefutedCLR.of_fault (input := ()) (initial := readerMemory)
    (observed := 4) (fault := ⟨0, 3, .thrown .argument⟩) rfl (by decide) ?_ ?_
  · cil_kernel_rfl
  · change some (ExceptionIdentity.runtime .argument) ≠ some (.declared readerClass)
    decide
#print axioms reader_replaced

/-- Both readings of the same contract survive relocation and dead local padding. -/
theorem reader_embeds :
    readerContract.Holds [paddedReader] 0 ∧ readerContract.HoldsCLR [paddedReader] 0 := by
  have embeds : MethodEmbedsDeadLocals [paddedReader] 0 throwReader := by cil_embed
  have transferred : readerContract.Holds [paddedReader] 0 := embeds.holds reader_holds
  exact ⟨transferred, transferred.clr⟩
#print axioms reader_embeds

/-- A same-named class from another assembly violates both readings of the contract. -/
theorem reader_wrong_scope :
    let other := ExecutionFault.thrownClass (.object "Other" "Example.ReaderException")
    readerContract.Violates () readerMemory (.error ⟨0, 3, other⟩) ∧
    readerContract.ViolatesCLR () readerMemory (.error ⟨0, 3, other⟩) := by
  change ExecutionFault.thrownClass (.object "Other" "Example.ReaderException") ≠
      .thrownClass readerClass ∧
    some (ExceptionIdentity.declared (.object "Other" "Example.ReaderException")) ≠
      some (.declared readerClass)
  decide
#print axioms reader_wrong_scope

/-- A padded local read cannot turn a declared exception into a success. -/
theorem reader_read_kept : ¬ ReadAgrees (.ok ()) (.error (.thrownClass readerClass)) := by
  rintro (same | ⟨fault, failed, unthrown⟩)
  · cases same
  · cases failed
    exact unthrown (.declared readerClass) rfl
#print axioms reader_read_kept

end Tests.OutcomeEmbedding
