import CIL.Safety.ExternalExecution

/-!
# Agreement with ordinary checked execution

Without external declarations, the extension delegates each instruction to the ordinary
checked step. Handler-free executions with local control flow preserve ordinary normal
results, including memory. Managed-call, exception and constructor equivalence is not claimed.
-/

namespace CIL.Safety.External

/-- A checked action continues or returns within the current activation. -/
def LocalAction : FrameAction → Prop
  | .next .. | .returned .. => True
  | _ => False

/-- Successful steps at the body's code locations never transfer control to another driver. -/
def LocalBody (body : CIL.Method) : Prop :=
  ∀ pc instruction args frame stack memory action,
    body.code[pc]? = some instruction →
    CIL.Safety.step body instruction pc args frame stack memory = .ok action → LocalAction action

/-- A body without declarations uses exactly the ordinary checked action at each instruction. -/
theorem step_without_external (program : CIL.Program) (handler : Handler World)
    (activation : Activation) (memory : Memory) (world : World)
    (body : CIL.Method) (instruction : CIL.Instruction)
    (found : program[activation.method]? = some body)
    (atCode : body.code[activation.pc]? = some instruction)
    (undeclared : body.externalCalls = []) :
    step program handler ⟨memory, world, .running [activation]⟩ =
      step.ordinary program ⟨memory, world, .running [activation]⟩ activation [] body
        instruction := by
  cases instruction <;> simp [step, found, atCode, undeclared, step.fieldReference]

#print axioms step_without_external

/-- Local handler-free normal execution agrees with the original checked interpreter.
    The extra step observes settlement after recording the method return. -/
theorem run_local_agrees (program : CIL.Program) (handler : Handler World) (method : Nat)
    (body : CIL.Method) (found : program[method]? = some body)
    (undeclared : body.externalCalls = []) (handlers : body.handlers = [])
    (localSteps : LocalBody body) (fuel pc : Nat) (args : List Value) (frame : Frame)
    (stack : List Value) (memory final : Memory) (values : List Value) (world : World)
    (finished : CIL.Safety.runFaulting (program[·]?) fuel method pc args frame stack memory =
      .ok (final, values)) :
    run program handler (fuel + 1)
      ⟨memory, world, .running [⟨method, pc, args, frame, stack.map Argument.value⟩]⟩ =
      .settled ⟨final, world, .returned values⟩ := by
  induction fuel generalizing pc frame stack memory final values with
  | zero => simp [CIL.Safety.runFaulting] at finished
  | succ fuel ih =>
    have unprotected : body.unprotectedAt pc = true := by
      simp [CIL.Method.unprotectedAt, handlers]
    cases atCode : body.code[pc]? with
    | none => simp [CIL.Safety.runFaulting, found, atCode] at finished
    | some instruction =>
      have ordinary := step_without_external program handler
        ⟨method, pc, args, frame, stack.map Argument.value⟩ memory world body instruction
        found atCode undeclared
      cases checked : CIL.Safety.step body instruction pc args frame stack memory with
      | error failure =>
        simp [CIL.Safety.runFaulting, found, atCode, checked,
          recover_of_unprotected unprotected] at finished
      | ok action =>
        have localControl := localSteps pc instruction args frame stack memory action atCode
          checked
        cases action with
        | next nextPc nextStack nextFrame nextMemory =>
          simp only [CIL.Safety.runFaulting, found, atCode, checked] at finished
          have later := ih nextPc nextFrame nextStack nextMemory final values finished
          simp only [run, ordinary, step.ordinary, Argument.splitValues_map,
            List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
            checked, List.append_nil]
          exact later
        | returned result returnedMemory =>
          cases returned : result.mapM (checkedValue (leaveFrame frame returnedMemory)) with
          | error failure =>
            simp only [CIL.Safety.runFaulting, found, atCode, checked, returned] at finished
            change Except.error _ = Except.ok _ at finished
            cases finished
          | ok result =>
            simp [CIL.Safety.runFaulting, found, atCode, checked, returned] at finished
            obtain ⟨rfl, rfl⟩ := finished
            rw [run, ordinary]
            simp only [step.ordinary, Argument.splitValues_map, List.isEmpty_nil, Bool.not_true,
              Bool.false_and, Bool.false_eq_true, ite_false, checked, returned]
            rfl
        | call | tailCall | construct | raise => simp [LocalAction] at localControl

#print axioms run_local_agrees
end CIL.Safety.External
