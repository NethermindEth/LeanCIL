import CIL.Safety.MethodContract
import CIL.Safety.Certificate
import Tests.Support

/-! Contract stepping composes opaque child invocations with independent fuel. -/
namespace Tests.ContractCalls
open CIL CIL.Safety

/-- The caller has no access to the helper body. -/
@[cil_code] def caller : Method := {
  returnsValue := true, locals := [], code := [.call (Tests.callee 0) {},
    .ret], links := [(0, .direct 1)] }

/-- A separately proved child run supplies the result without unfolding the helper. -/
theorem child_exists (program : Program) (memory final : Safety.Memory) (value : W32)
    (found : program[0]? = some caller)
    (child : ∃ fuel, Safety.invoke program fuel 1 [] memory =
      .ok (final, [.scalar (.i32 value)])) :
    ∃ fuel result returned,
      Safety.run program fuel 0 0 [] ⟨0, [], [], 0, []⟩ [] memory = .ok (result, returned) ∧
        result = final ∧ returned = [.scalar (.i32 value)] := by
  cil_contract_steps [found, child]
  exact ⟨rfl, rfl⟩
#print axioms child_exists

/-- A certificate is also sufficient; its additional lifetime facts remain available. -/
theorem child_certificate (program : Program) (memory final : Safety.Memory) (value : W32)
    (fuel : Nat) (found : program[0]? = some caller)
    (child : InvocationCertificate program 1 [] memory fuel final [.scalar (.i32 value)]) :
    ∃ fuel result returned,
      Safety.run program fuel 0 0 [] ⟨0, [], [], 0, []⟩ [] memory = .ok (result, returned) ∧
        result = final ∧ returned = [.scalar (.i32 value)] := by
  cil_contract_steps [found, child]
  exact ⟨rfl, rfl⟩
#print axioms child_certificate

/-- Fixed child fuel is independent of the fuel selected for the caller. -/
theorem child_fixed (program : Program) (memory final : Safety.Memory) (value : W32)
    (fuel : Nat) (found : program[0]? = some caller)
    (child : Safety.invoke program fuel 1 [] memory = .ok (final, [.scalar (.i32 value)])) :
    ∃ fuel result returned,
      Safety.run program fuel 0 0 [] ⟨0, [], [], 0, []⟩ [] memory = .ok (result, returned) ∧
        result = final ∧ returned = [.scalar (.i32 value)] := by
  cil_contract_steps [found, child]
  exact ⟨rfl, rfl⟩
#print axioms child_fixed

/-- Exact-fuel stepping reuses a matching child proof without discovering its body. -/
theorem checked_child (program : Program) (memory final : Safety.Memory) (value : W32)
    (found : program[0]? = some caller)
    (child : Safety.invoke program 2 1 [] memory = .ok (final, [.scalar (.i32 value)])) :
    Safety.run program 3 0 0 [] ⟨0, [], [], 0, []⟩ [] memory =
      .ok (final, [.scalar (.i32 value)]) := by
  cil_checked_steps [found, child]
#print axioms checked_child

/-- A proof at a larger child budget cannot justify a smaller fixed caller budget. -/
theorem insufficient_fuel (program : Program) (memory final : Safety.Memory) (value : W32)
    (child : Safety.invoke program 9 1 [] memory = .ok (final, [.scalar (.i32 value)]))
    (remaining : Safety.invoke program 2 1 [] memory =
      .ok (final, [.scalar (.i32 value)])) :
    Safety.invoke program 2 1 [] memory = .ok (final, [.scalar (.i32 value)]) := by
  fail_if_success (clear remaining; cil_checked_child [child])
  exact remaining
#print axioms insufficient_fuel

-- Above the 240 it needs by less than the cost of stepping the call once.
set_option maxHeartbeats 300 in
/-- Evidence for another callee cannot discharge the fetched call, which is not stepped to find
    that out. -/
theorem wrong_callee (program : Program) (memory final : Safety.Memory) (value : W32)
    (found : program[0]? = some caller)
    (wrong : ∃ fuel, Safety.invoke program fuel 2 [] memory =
      .ok (final, [.scalar (.i32 value)]))
    (remaining : ∃ fuel result returned,
      Safety.run program fuel 0 0 [] ⟨0, [], [], 0, []⟩ [] memory = .ok (result, returned) ∧
        result = final ∧ returned = [.scalar (.i32 value)]) :
    ∃ fuel result returned,
      Safety.run program fuel 0 0 [] ⟨0, [], [], 0, []⟩ [] memory = .ok (result, returned) ∧
        result = final ∧ returned = [.scalar (.i32 value)] := by
  fail_if_success cil_contract_step [found, wrong]
  exact remaining
#print axioms wrong_callee

/-- The helper's public interface exposes only its scalar result. -/
def seven : MethodContract Unit W32 where
  args _ := []
  results value := [.scalar (.i32 value)]
  pre _ _ := True
  footprint _ := []
  post _ _ _ value := value = 7

/-- A caller consumes the contract without a helper body or instruction budget. -/
theorem supplied_contract (program : Program) (memory : Safety.Memory)
    (found : program[0]? = some caller) (holds : seven.Holds program 1) :
    ∃ fuel result returned,
      Safety.run program fuel 0 0 [] ⟨0, [], [], 0, []⟩ [] memory = .ok (result, returned) ∧
        returned = [.scalar (.i32 7)] := by
  cil_contract_steps [found, holds, seven]
  obtain rfl := call.post
  rfl
#print axioms supplied_contract

/-- A caller that passes its argument to the helper and returns the helper's result. -/
@[cil_code] def forwarder : Method := {
  returnsValue := true, locals := [], code := [.ldarg 0, .call (Tests.callee 1) {},
    .ret], links := [(1, .direct 1)] }

-- Above the 440 it needs by less than the cost of stepping the call again.
set_option maxHeartbeats 550 in
/-- Evidence for another argument cannot discharge the fetched call. The step is attempted once,
    though the evidence is both supplied and in scope. -/
theorem wrong_argument (program : Program) (memory final : Safety.Memory)
    (value other result : W32) (found : program[0]? = some forwarder)
    (wrong : ∃ fuel, Safety.invoke program fuel 1 [.scalar (.i32 other)] memory =
      .ok (final, [.scalar (.i32 result)]))
    (remaining : ∃ fuel after returned,
      Safety.run program fuel 0 1 [.scalar (.i32 value)] ⟨0, [], [], 0, []⟩
        [.scalar (.i32 value)] memory = .ok (after, returned) ∧
        after = final ∧ returned = [.scalar (.i32 result)]) :
    ∃ fuel after returned,
      Safety.run program fuel 0 1 [.scalar (.i32 value)] ⟨0, [], [], 0, []⟩
        [.scalar (.i32 value)] memory = .ok (after, returned) ∧
        after = final ∧ returned = [.scalar (.i32 result)] := by
  fail_if_success cil_contract_step [found, wrong]
  exact remaining
#print axioms wrong_argument

/-- error: The call enters method 1 by its link, not method 2 -/
#guard_msgs in
example (memory : Safety.Memory) (frame : Safety.Frame) :
    Safety.step caller (.call (Tests.callee 0) {}) 0 [] frame [] memory =
      .ok (.call 2 [] [] memory) := by
  cil_checked_step []

/-- A helper over one word, which returns its successor. -/
def successor : MethodContract W32 W32 where
  args value := [.scalar (.i32 value)]
  results value := [.scalar (.i32 value)]
  pre _ _ := True
  footprint _ := []
  post value _ _ result := result = value + 1

/-- A contract input that is one word is the argument as the caller wrote it in the
    `CallResult` the continuation takes, not the word's constructor over its projection. -/
theorem word_input (program : Program) (memory : Safety.Memory) (value : W32)
    (found : program[0]? = some forwarder) (holds : successor.Holds program 1) :
    ∃ fuel result returned,
      Safety.run program fuel 0 0 [.scalar (.i32 value)] ⟨0, [], [], 0, []⟩ [] memory =
          .ok (result, returned) ∧
        returned = [.scalar (.i32 (value + 1))] := by
  cil_contract_steps [found, holds, successor]
  guard_hyp call :ₐ CallResult successor program 1 value memory called output
  obtain rfl := call.post
  rfl
#print axioms word_input

/-- A concrete helper used only to establish its registered public contract. -/
@[cil_code] def helper : Method := {
  returnsValue := true, locals := [], code := [.ldc_i4 7, .ret] }

/-- A method binding fixes the callee index used by the registered theorem. -/
@[cil_code] def boundProgram : Program := [caller, helper]

/-- Registration retains a checked theorem, not an unchecked interface adapter. -/
@[cil_contract] theorem registered_seven : seven.Holds boundProgram 1 := by
  intro input memory _
  refine MethodContract.Holds.intro memory.enterActivation 7 ?_
    (Confined.enterActivation _ memory) rfl
  cil_checked_steps [seven]
#print axioms registered_seven

/-- The stepper opens `∃ fuel, invoke ..` with the method's execution bound and unfolds the
    contract it proves, so the proof states neither. -/
theorem supplied_fuel : seven.Holds boundProgram 1 := by
  intro input memory _
  refine MethodContract.Holds.intro memory.enterActivation 7 ?_
    (Confined.enterActivation _ memory) rfl
  cil_checked_steps []
#print axioms supplied_fuel

/-- The supplied fuel is the execution bound; an author's own witness is left as written. -/
example (memory : Safety.Memory) :
    ∃ fuel, Safety.invoke boundProgram fuel 1 [] memory =
      .ok (memory.enterActivation, [.scalar (.i32 7)]) := by
  cil_supply_fuel
  show Safety.invoke boundProgram (CIL.executionBound boundProgram 1) 1 [] memory = _
  cil_checked_steps []

example (memory : Safety.Memory) :
    ∃ fuel, Safety.invoke boundProgram fuel 1 [] memory =
      .ok (memory.enterActivation, [.scalar (.i32 7)]) := by
  refine ⟨3, ?_⟩
  cil_supply_fuel
  show Safety.invoke boundProgram 3 1 [] memory = _
  cil_checked_steps []

/-- A fuel too small for the method is not replaced: the proof fails as it did. -/
example (memory : Safety.Memory) (rest : Safety.invoke boundProgram 1 1 [] memory =
    .ok (memory.enterActivation, [.scalar (.i32 7)])) :
    Safety.invoke boundProgram 1 1 [] memory =
      .ok (memory.enterActivation, [.scalar (.i32 7)]) := by
  fail_if_success (cil_checked_steps []; done)
  exact rest

/-- Only projections of a defined contract unfold: one over a contract variable stays folded,
    as does `Returns`. -/
example {Input Output : Type} (c : MethodContract Input Output) (input : Input)
    (memory : Safety.Memory) (holds : c.pre input memory ∧ seven.pre () memory) :
    c.pre input memory ∧ True := by
  cil_unfold_contracts
  exact ⟨holds.1, trivial⟩

example (memory final : Safety.Memory) (returned : seven.Returns () memory final []) :
    seven.Returns () memory final [] ∧ seven.footprint () = [] := by
  cil_unfold_contracts
  show seven.Returns () memory final [] ∧ ([] : List (Safety.Reference × Nat)) = []
  exact ⟨returned, rfl⟩

/-- Leaving a literal frame that owns nothing is stated as the memory it left; a frame that
    owns an allocation, or is a variable, keeps `leaveFrame`. -/
example (memory : Safety.Memory) (frame : Safety.Frame)
    (kept : memory.WellFormed ∧ (Safety.leaveFrame ⟨0, [], [3], 0, []⟩ memory).WellFormed ∧
      (Safety.leaveFrame frame memory).WellFormed) :
    (Safety.leaveFrame ⟨0, [], [], 0, []⟩ memory).WellFormed ∧
      (Safety.leaveFrame ⟨0, [], [3], 0, []⟩ memory).WellFormed ∧
      (Safety.leaveFrame frame memory).WellFormed := by
  cil_frame_exit
  show memory.WellFormed ∧ (Safety.leaveFrame ⟨0, [], [3], 0, []⟩ memory).WellFormed ∧
    (Safety.leaveFrame frame memory).WellFormed
  exact kept

/-- Registration supplies the callee contract without an explicit holds fact. -/
theorem registered_caller (memory : Safety.Memory) :
    ∃ fuel result returned,
      Safety.run boundProgram fuel 0 0 [] ⟨0, [], [], 0, []⟩ [] memory =
        .ok (result, returned) ∧ returned = [.scalar (.i32 7)] := by
  cil_contract_steps [seven]
  obtain rfl := call.post
  rfl
#print axioms registered_caller

/-- A child fact about a concrete program closes the call; the helper body, which returns 7,
    is never stepped, so only the fact can give `value`. -/
theorem checked_child_concrete (memory final : Safety.Memory) (value : W32)
    (child : Safety.invoke boundProgram 2 1 [] memory = .ok (final, [.scalar (.i32 value)])) :
    Safety.run boundProgram 3 0 0 [] ⟨0, [], [], 0, []⟩ [] memory =
      .ok (final, [.scalar (.i32 value)]) := by
  cil_checked_steps [child]
#print axioms checked_child_concrete

/-- A caller forwards two scalar arguments to a separately contracted helper. -/
@[cil_code] def pairCaller : Method := {
  returnsValue := true, locals := [], code := [.ldarg 0, .ldarg 1, .call (Tests.callee 2) {},
    .ret], links := [(2, .direct 1)] }

/-- A tuple input exposes both argument inference and a nontrivial precondition. -/
def orderedPair : MethodContract (W32 × W32) W32 where
  args input := [.scalar (.i32 input.1), .scalar (.i32 input.2)]
  results value := [.scalar (.i32 value)]
  pre input _ := input.1 < input.2
  footprint _ := []
  post input _ _ value := value = input.1 + input.2

/-- Tuple fields are inferred from the actual call arguments and supplied facts prove pre. -/
theorem tuple_input (program : Program) (memory : Safety.Memory) (left right : W32)
    (found : program[0]? = some pairCaller) (holds : orderedPair.Holds program 1)
    (ordered : left < right) :
    ∃ fuel result returned,
      Safety.run program fuel 0 0 [.scalar (.i32 left), .scalar (.i32 right)]
        ⟨0, [], [], 0, []⟩ [] memory = .ok (result, returned) ∧
        returned = [.scalar (.i32 (left + right))] := by
  cil_contract_steps [found, holds, orderedPair, ordered]
  obtain rfl := call.post
  rfl
#print axioms tuple_input

/-- A missing precondition stays a tagged obligation while stepping continues to the return. -/
theorem explicit_precondition (program : Program) (memory : Safety.Memory) (left right : W32)
    (found : program[0]? = some pairCaller) (holds : orderedPair.Holds program 1)
    (later : Unit → left < right) :
    ∃ fuel result returned,
      Safety.run program fuel 0 0 [.scalar (.i32 left), .scalar (.i32 right)]
        ⟨0, [], [], 0, []⟩ [] memory = .ok (result, returned) ∧
        returned = [.scalar (.i32 (left + right))] := by
  cil_contract_steps [found, holds, orderedPair]
  case postcondition =>
    obtain rfl := call.post
    rfl
  case precondition =>
    change left < right
    exact later ()
#print axioms explicit_precondition

/-- A registered interface may depend on an explicitly checked method binding. -/
@[cil_contract] theorem bound_seven (program : Program)
    (found : program[1]? = some helper) : seven.Holds program 1 := by
  intro input memory _
  apply WP.enter found (by rfl) (by rfl)
  apply WP.step found (by rfl) (by cil_checked_step [])
  apply WP.returned found (by rfl) (by cil_checked_step []) (by rfl)
  exact ⟨Confined.enterActivation _ memory, 7, rfl, rfl⟩
#print axioms bound_seven

/-- The registry instantiates program parameters and proves the required callee binding. -/
theorem parameterized_registration (program : Program) (memory : Safety.Memory)
    (found : program[0]? = some caller) (helperFound : program[1]? = some helper) :
    ∃ fuel result returned,
      Safety.run program fuel 0 0 [] ⟨0, [], [], 0, []⟩ [] memory =
        .ok (result, returned) ∧ returned = [.scalar (.i32 7)] := by
  cil_contract_steps [found, helperFound, seven]
  obtain rfl := call.post
  rfl
#print axioms parameterized_registration

/-- Automatic call composition preserves an unrelated sibling obligation. -/
theorem sibling_goal (memory : Safety.Memory) :
    (∃ fuel result returned,
      Safety.run boundProgram fuel 0 0 [] ⟨0, [], [], 0, []⟩ [] memory =
        .ok (result, returned) ∧ returned = [.scalar (.i32 7)]) ∧ (7 : Nat) = 7 := by
  constructor
  cil_contract_steps [seven]
  · obtain rfl := call.post
    rfl
  · rfl
#print axioms sibling_goal

/-- A registered theorem cannot be used without proving its callee-binding premise. -/
theorem missing_binding (program : Program) (memory : Safety.Memory)
    (found : program[0]? = some caller)
    (remaining : ∃ fuel result returned,
      Safety.run program fuel 0 0 [] ⟨0, [], [], 0, []⟩ [] memory =
        .ok (result, returned) ∧ returned = [.scalar (.i32 7)]) :
    ∃ fuel result returned,
      Safety.run program fuel 0 0 [] ⟨0, [], [], 0, []⟩ [] memory =
        .ok (result, returned) ∧ returned = [.scalar (.i32 7)] := by
  fail_if_success cil_contract_step [found, seven]
  exact remaining
#print axioms missing_binding

/-- Malformed evidence fails cleanly, allowing the independently proved invocation fallback. -/
theorem malformed_candidate (program : Program) (memory final : Safety.Memory) (value : W32)
    (child : Safety.invoke program 2 1 [] memory = .ok (final, [.scalar (.i32 value)])) :
    Safety.invoke program 2 1 [] memory = .ok (final, [.scalar (.i32 value)]) := by
  cil_checked_child [(by exact False.elim (by assumption)), child]
#print axioms malformed_candidate

/-- Definitionally equal symbolic budgets still use exact invocation evidence. -/
theorem symbolic_budget (program : Program) (memory final : Safety.Memory) (fuel : Nat)
    (child : Safety.invoke program fuel 1 [] memory = .ok (final, [])) :
    Safety.invoke program (fuel + 0) 1 [] memory = .ok (final, []) := by
  cil_checked_child [child]
#print axioms symbolic_budget

/-- A specification-only field cannot be guessed from an empty runtime argument list. -/
structure GhostInput where
  witness : Nat

/-- The unused specification field deliberately cannot be inferred from this interface. -/
def ghostContract : MethodContract GhostInput W32 where
  args _ := []
  results value := [.scalar (.i32 value)]
  pre _ _ := True
  footprint _ := []
  post _ _ _ value := value = 7

/-- Ambiguous inputs reject automatic selection without leaking an unassigned metavariable. -/
theorem ambiguous_input (program : Program) (memory : Safety.Memory)
    (found : program[0]? = some caller) (holds : ghostContract.Holds program 1)
    (remaining : ∃ fuel result returned,
      Safety.run program fuel 0 0 [] ⟨0, [], [], 0, []⟩ [] memory =
        .ok (result, returned) ∧ returned = [.scalar (.i32 7)]) :
    ∃ fuel result returned,
      Safety.run program fuel 0 0 [] ⟨0, [], [], 0, []⟩ [] memory =
        .ok (result, returned) ∧ returned = [.scalar (.i32 7)] := by
  fail_if_success cil_contract_step [found, holds, ghostContract]
  exact remaining
#print axioms ambiguous_input
end Tests.ContractCalls
