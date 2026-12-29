import CIL.MethodIdentity
import CIL.StructuralLabels
import CIL.Safety.OutcomeContract
import Tests.Support

/-! A synthetic extraction with the bodies the C# fixture compiles to:
    `Percent(v) => v <= 100 ? v : throw new ArgumentOutOfRangeException(...)`,
    `Strict(v) => Percent(v) == 0 ? throw new ArgumentException(...) : v`, `Root(v) => Strict(v) + 1`. -/
namespace Tests.OutcomeContract.Extracted

open CIL

def method0Signature : String := "System.UInt64 Outcomes.Calls::Root(System.UInt64)"
def method1Signature : String := "System.UInt64 Outcomes.Calls::Strict(System.UInt64)"
def method2Signature : String := "System.UInt64 Outcomes.Calls::Percent(System.UInt64)"
@[cil_code] def method0 : Method := {
  returnsValue := true, locals := [], links := [(1, .direct 1)], code :=
    [.ldarg 0, .call (Tests.callee 1) {}, .ldc_i4 1, .conv_i8, .add, .ret] }
@[cil_code] def method1 : Method := { links := [(1, .direct 2)], returnsValue := true,
                                      locals := [], code :=
  [.ldarg 0, .call (Tests.callee 1) {}, .brfalse 5, .ldarg 0, .ret, .nop, .nop,
      .throw (some .argument)] }
@[cil_code] def method2 : Method := {
  declared := { parameters := [.primitive .uint64], returnType := .primitive .uint64 }
  returnsValue := true, locals := [], code :=
  [.ldarg 0, .ldc_i4 (BitVec.ofInt 32 100), .conv_i8, .ble_un 7, .nop, .nop,
    .throw (some .argumentOutOfRange), .ldarg 0, .ret] }
@[cil_code] def program : Program := [method0, method1, method2]
def signatures : List String := [method0Signature, method1Signature, method2Signature]

end Tests.OutcomeContract.Extracted

namespace Tests.OutcomeContract

open CIL.Safety

/-- Load the caller's exception reference and throw it at the next instruction. -/
@[cil_code] private def raiseArgument : CIL.Method :=
  { returnsValue := false, locals := [], code := [.ldarg 0, .throw] }

/-- Any live supported exception raises its own type, independently of its fields. -/
theorem raises_argument (memory : Memory) (reference : Reference) (kind : CIL.ExceptionType)
    (object : ExceptionObject memory reference kind) :
    Raises [raiseArgument] 0 [.object (.address reference)] memory (.runtime kind) := by
  have entered : ExceptionObject memory.enterActivation reference kind :=
    ⟨object.start, object.classOf⟩
  cil_raise_steps [object.forms, entered.thrown []]

#print axioms raises_argument

bind_method root rootBody := "System.UInt64 Outcomes.Calls::Root(System.UInt64)"
bind_callee strict strictBody := "System.UInt64 Outcomes.Calls::Strict(System.UInt64)" from rootBody
bind_callee percent percentBody := "System.UInt64 Outcomes.Calls::Percent(System.UInt64)" from strictBody
bind_call strictSite := strict from rootBody
bind_call percentSite := percent from strictBody

def percentContract : OutcomeContract CIL.W64 CIL.W64 where
  args v := [.scalar (.i64 v)]
  results out := [.scalar (.i64 out)]
  pre _ _ := True
  footprint _ := []
  post v _ _ out := out = v
  raises v _ := if v ≤ 100 then none else some (.runtime .argumentOutOfRange)

def strictRaises (v : CIL.W64) : Option ExceptionIdentity :=
  if v ≤ 100 then if v = 0 then some (.runtime .argument) else none
  else some (.runtime .argumentOutOfRange)

def strictContract : OutcomeContract CIL.W64 CIL.W64 where
  args v := [.scalar (.i64 v)]
  results out := [.scalar (.i64 out)]
  pre _ _ := True
  footprint _ := []
  post v _ _ out := out = v
  raises v _ := strictRaises v

def rootContract : OutcomeContract CIL.W64 CIL.W64 where
  args v := [.scalar (.i64 v)]
  results out := [.scalar (.i64 out)]
  pre _ _ := True
  footprint _ := []
  post v _ _ out := out = v + 1
  raises v _ := strictRaises v

theorem percent_holds : percentContract.Holds Extracted.program percent := by
  rintro v m -
  by_cases within : v ≤ 100
  · have bound : v ≤ 100#64 := within
    simp only [percentContract, within, ite_true]
    cil_contract_steps [bound]
    exact ⟨Confined.enterActivation _ m, _, rfl, rfl⟩
  · have bound : ¬ v ≤ 100#64 := within
    simp only [percentContract, within, ite_false]
    cil_raise_steps [bound]

/-- A permitted value reaches the normal return at the inclusive bound. -/
theorem percent_returns : percentContract.HasReturn Extracted.program percent :=
  percent_holds.hasReturn 100 Memory.empty_wellFormed rfl trivial rfl
#print axioms percent_returns

/-- The next value witnesses the actual exception, independently of the normal witness. -/
theorem percent_raises : percentContract.HasException Extracted.program percent :=
  percent_holds.hasException 101 Memory.empty_wellFormed rfl trivial
    (exception := .runtime .argumentOutOfRange) rfl
#print axioms percent_raises

/-- An entry witness cannot silently omit a parameter or supply a word of a different width. -/
theorem witness_signature :
    witnessArguments Extracted.program percent [] = false ∧
    witnessArguments Extracted.program percent [.scalar (.i32 0)] = false ∧
    witnessArguments Extracted.program percent [.scalar (.i64 1), .scalar (.i64 2)] = false ∧
    witnessArguments Extracted.program 3 [.scalar (.i64 1)] = false :=
  ⟨rfl, rfl, rfl, rfl⟩
#print axioms witness_signature

/-- With a contradictory precondition even the real return of Percent supplies no witness. -/
theorem vacuous_has_no_witness :
    let empty := { percentContract with pre := fun _ _ => False }
    empty.Holds Extracted.program percent ∧ ¬ empty.HasReturn Extracted.program percent ∧
      ¬ empty.HasException Extracted.program percent := by
  refine ⟨fun _ _ impossible => False.elim impossible, ?_, ?_⟩
  · rintro ⟨_, _, _, _, impossible, _⟩
    exact impossible
  · rintro ⟨_, _, _, _, impossible, _⟩
    exact impossible
#print axioms vacuous_has_no_witness

/-- All three outcomes come from `Percent`'s contract; its body is not unfolded. Zero returns
    from the callee and then raises in this caller. -/
theorem strict_holds (percentHolds : percentContract.Holds Extracted.program percent) :
    strictContract.Holds Extracted.program strict := by
  rintro v m -
  by_cases within : v ≤ 100
  · by_cases zero : v = 0
    · subst zero
      simp only [strictContract, strictRaises, within, ↓reduceIte]
      cil_raise_steps []
      cil_outcome_call percentHolds 0 at percentSite []
      case precondition => trivial
      case raises => simp only [percentContract, within, ite_true]
      intro m1 out call
      obtain rfl := call.post
      dsimp only [percentContract]
      cil_raise_steps [CIL.truth]
    · simp only [strictContract, strictRaises, within, zero, ite_true, ite_false]
      cil_contract_steps []
      cil_outcome_call percentHolds v at percentSite []
      · trivial
      · simp only [percentContract, within, ite_true]
      intro m1 out call
      have same := call.post
      subst out
      dsimp only [percentContract]
      have truth : CIL.truth (.i64 v) = some true := by simp [CIL.truth]; exact zero
      cil_contract_steps [truth]
      exact MethodContract.Holds.returns ((Confined.enterActivation _ m).trans call.framed) rfl
  · simp only [strictContract, strictRaises, within, ite_false]
    cil_raise_steps []
    cil_outcome_raise percentHolds v at percentSite []
    case precondition => trivial
    case raises => simp only [percentContract, within, ite_false]

/-- `Root` reads `Strict`'s outcome off its contract without restating when it raises. -/
theorem root_holds (strictHolds : strictContract.Holds Extracted.program strict) :
    rootContract.Holds Extracted.program root := by
  rintro v m -
  dsimp only [rootContract]
  cases raised : strictRaises v with
  | some exception =>
    cil_raise_steps []
    cil_outcome_raise strictHolds v at strictSite []
    · trivial
    · exact raised
  | none =>
    cil_contract_steps []
    cil_outcome_call strictHolds v at strictSite []
    · trivial
    · exact raised
    intro m1 out call
    have same := call.post
    subst out
    dsimp only [strictContract]
    cil_contract_steps []
    exact MethodContract.Holds.returns ((Confined.enterActivation _ m).trans call.framed) rfl

theorem root_correct : rootContract.Holds Extracted.program root := root_holds (strict_holds percent_holds)

#print axioms root_correct

def rootFormedContract : OutcomeContract CIL.W64 CIL.W64 where
  args v := [.scalar (.i64 v)]
  results out := [.scalar (.i64 out)]
  pre _ m := m.WellFormed
  footprint _ := []
  post v _ final out := final.WellFormed ∧ out = v + 1
  raises v _ := strictRaises v

/-- The call hands back `WellFormed`, so `post` can state it though `strictContract` does not. -/
theorem root_formed (strictHolds : strictContract.Holds Extracted.program strict) :
    rootFormedContract.Holds Extracted.program root := by
  rintro v m formed
  dsimp only [rootFormedContract]
  cases raised : strictRaises v with
  | some exception =>
    cil_raise_steps []
    cil_outcome_raise strictHolds v at strictSite []
    · trivial
    · exact raised
  | none =>
    cil_contract_steps []
    cil_formed_outcome_call strictHolds v at strictSite []
    case precondition => trivial
    case wellFormed => exact m.enterActivation_setup.wellFormed formed
    case raises => exact raised
    intro m1 out call kept
    have same := call.post
    subst out
    dsimp only [strictContract]
    cil_contract_steps []
    exact MethodContract.Holds.returns ((Confined.enterActivation _ m).trans call.framed)
      ⟨kept.formed, rfl⟩

/-- The raising-after form: zero returns from `Percent` and then raises here. -/
example (percentHolds : percentContract.Holds Extracted.program percent) (m : Memory) (formed : m.WellFormed) :
    Raises Extracted.program strict [.scalar (.i64 0)] m (.runtime .argument) := by
  cil_raise_steps []
  cil_formed_outcome_call percentHolds 0 at percentSite []
  case precondition => trivial
  case wellFormed => exact m.enterActivation_setup.wellFormed formed
  case raises => simp only [percentContract]; decide
  intro m1 out call _
  obtain rfl := call.post
  dsimp only [percentContract]
  cil_raise_steps [CIL.truth]

#print axioms root_formed

/-! Neither unsupported faults nor fuel exhaustion witness a raise. -/

@[cil_code] def stuck : CIL.Method :=
  { returnsValue := false, locals := [], code := [.unadmitted 0] }
@[cil_code] def spin : CIL.Method := { returnsValue := false, locals := [], code := [.br 0] }

/-- A hole gives an unsupported fault and leaves the method's exception behavior unknown. -/
example (m : Memory) :
    invoke [stuck] 1 0 [] m = .error ⟨0, 0, .unsupported "Opcode not admitted"⟩ ∧
      (∀ exception : ExceptionIdentity,
        ExecutionFault.unsupported "Opcode not admitted" ≠ exception.fault) ∧
      ¬ Settled (.error ⟨0, 0, .unsupported "Opcode not admitted"⟩ :
        Except LocatedFault (Memory × List Value)) :=
  ⟨rfl, fun _ => by simp, by decide⟩

theorem spin_exhausts (m : Memory) (frame : Frame) (fuel : Nat) :
    run [spin] fuel 0 0 [] frame [] m = .error ⟨0, 0, .fuelExhausted⟩ := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => exact (show run [spin] (fuel + 1) 0 0 [] frame [] m = run [spin] fuel 0 0 [] frame [] m from rfl).trans ih

example (m : Memory) : ¬ Raises [spin] 0 [] m (.runtime .baseException) := by
  rintro ⟨fuel, fault, ran, thrown⟩
  have exhausted : invoke [spin] fuel 0 [] m = .error ⟨0, 0, .fuelExhausted⟩ :=
    invoke_of_run_fault (body := spin) rfl rfl rfl (spin_exhausts m.enterActivation _ fuel)
  rw [exhausted] at ran
  cases ran
  simp at thrown

end Tests.OutcomeContract
