import CIL.Safety.OperandSteps
import CIL.Safety.StepComposition

/-!
# Relocating active finally handlers

When linking moves a method, its faults move with it. A finally handler can carry a fault
from another method until `endfinally` raises it again. The checked step commutes with
renaming these stored method indices independently of the body's call targets.
-/

namespace CIL.Safety

/-- A fault at `method` is reported at `f method`, with the same pc and fault. -/
def LocatedFault.relocateMethod (f : Nat → Nat) (fault : LocatedFault) : LocatedFault :=
  ⟨f fault.method, fault.instruction, fault.fault⟩

/-- A pending exception keeps its object and moves its location. A leave target is a local pc. -/
def Resumption.relocate (f : Nat → Nat) : Resumption → Resumption
  | .leave target => .leave target
  | .raise location object => .raise (location.relocateMethod f) object

/-- Each pending exception moves with the method that first raised it. -/
def Frame.relocate (f : Nat → Nat) (frame : Frame) : Frame :=
  { frame with resumptions := frame.resumptions.map (Prod.map id (Resumption.relocate f)) }

/-- Relocate only the pending handlers and their exceptions, keeping call targets fixed. -/
def FrameAction.relocateHandlers (f : Nat → Nat) : FrameAction → FrameAction
  | .next pc stack frame memory => .next pc stack (frame.relocate f) memory
  | .construct callee args rest frame temporary kind memory =>
    .construct callee args rest (frame.relocate f) temporary kind memory
  | .raise location object frame memory =>
    .raise (location.relocateMethod f) object (frame.relocate f) memory
  | action => action

/-- Reading a span home depends only on the local slots. -/
private theorem spanView_relocate (f : Nat → Nat) (frame : Frame) (memory : Memory) :
    spanView (frame.relocate f) memory = spanView frame memory := by
  funext value
  cases value <;> rfl

#print axioms spanView_relocate

/-- A call reads the same arguments in a relocated frame. -/
private theorem callArgument_relocate (f : Nat → Nat) (frame : Frame) (memory : Memory) :
    callArgument (frame.relocate f) memory = callArgument frame memory := by
  funext value
  unfold callArgument
  rw [spanView_relocate]

#print axioms callArgument_relocate

/-- Relocating pending handlers preserves all span operands. -/
private theorem viewOperands_relocate (f : Nat → Nat) (frame : Frame) (memory : Memory)
    (count : Nat) (stack : List Value) :
    viewOperands (frame.relocate f) memory count stack =
      viewOperands frame memory count stack := by
  induction count generalizing stack with
  | zero => rfl
  | succ count ih =>
    cases stack with
    | nil => rfl
    | cons => simp only [viewOperands, ih, spanView_relocate]

#print axioms viewOperands_relocate

/-- An unchanged operand check passes the same value to each continuation. -/
private theorem bind_relocate {α : Type} {f : Nat → Nat}
    {source : ExecutionResult α} {left right : α → ExecutionResult FrameAction}
    (same : ∀ value, left value = (right value).map (FrameAction.relocateHandlers f)) :
    (source >>= left) = (source >>= right).map (FrameAction.relocateHandlers f) := by
  cases source with
  | error => rfl
  | ok value => exact same value

#print axioms bind_relocate

local macro "relocate_actions" : tactic => `(tactic|
  repeat' first
    | with_reducible rfl
    | refine bind_relocate fun _ => ?_
    | split
    | rfl)

/-- Runtime models preserve the handler stack, including when they update a local slot. -/
private theorem modelStep_relocateHandlers (f : Nat → Nat) (model : Option RuntimeModel)
    (body : Method) (pc : Nat) (frame : Frame) (stack : List Value) (memory : Memory) :
    modelStep model body pc (frame.relocate f) stack memory =
      (modelStep model body pc frame stack memory).map (FrameAction.relocateHandlers f) := by
  cases model with
  | none => rfl
  | some model =>
    simp only [modelStep, observedCall]
    split
    · rfl
    cases model <;> simp only [runModel, intrinsicCall, referenceCompareCall,
      referenceSubtractCall, typedTransferCall, skipInitCall, spanInPlaceCall,
      viewOperands_relocate] <;> dsimp only [Frame.relocate] <;> relocate_actions

#print axioms modelStep_relocateHandlers

/-- The shared instruction tail neither inspects nor changes pending handlers. -/
private theorem sharedTail_relocate (f : Nat → Nat) (profile : FeatureProfile)
    (op : Instruction) (pc : Nat) (frame : Frame) (stack : List Value) (memory : Memory) :
    Dispatch.sharedTail profile op pc (frame.relocate f) stack memory =
      (Dispatch.sharedTail profile op pc frame stack memory).map
        (FrameAction.relocateHandlers f) := by
  unfold Dispatch.sharedTail
  relocate_actions

#print axioms sharedTail_relocate

/-- Ending a finally handler resumes the same leave or raises the relocated fault. -/
private theorem endFinallyStep_relocate (f : Nat → Nat) (body : Method) (pc : Nat)
    (frame : Frame) (memory : Memory) :
    endFinallyStep body pc (frame.relocate f) memory =
      (endFinallyStep body pc frame memory).map (FrameAction.relocateHandlers f) := by
  unfold endFinallyStep
  rcases findClause (fun clause => clause.isFinally && clause.handles pc) 0 body.handlers
    with _ | ⟨index, clause⟩
  · rfl
  cases frame with
  | mk activation locals owned bytes resumptions =>
    rcases resumptions with _ | ⟨⟨pending, how⟩, rest⟩
    · rfl
    cases how <;> simp only [Frame.relocate, List.map_cons, Prod.map, id,
      Resumption.relocate, leaveFrom] <;> relocate_actions

#print axioms endFinallyStep_relocate


/-- The stack guard observes the same operands before and after relocation. -/
private theorem guarded_relocate {f : Nat → Nat} {observed : Bool}
    {left right : ExecutionResult FrameAction}
    (moved : left = right.map (FrameAction.relocateHandlers f)) :
    (if observed then .error (.unsupported "Instruction observes unspecified vector bits")
      else left) =
    (if observed then .error (.unsupported "Instruction observes unspecified vector bits")
      else right).map (FrameAction.relocateHandlers f) := by
  cases observed
  · exact moved
  · rfl

#print axioms guarded_relocate

/-- Stack allocation updates ownership and the byte count while keeping pending handlers. -/
private theorem allocateStack_relocate (f : Nat → Nat) (frame : Frame) (memory : Memory)
    (bytes : Nat) (init : Bool) :
    allocateStack memory (frame.relocate f) bytes init =
      (allocateStack memory frame bytes init).map
        (fun (reference, owner, updated) => (reference, owner.relocate f, updated)) := by
  simp only [allocateStack, Frame.relocate, Bind.bind, Except.bind, Pure.pure, Except.pure]
  repeat' first | rfl | contradiction | split

#print axioms allocateStack_relocate

set_option maxHeartbeats 650000 in
/-- The checked step commutes with relocation of pending exceptions in an active frame. -/
theorem step_relocateHandlers (f : Nat → Nat) (body : CIL.Method) (op : CIL.Instruction)
    (pc : Nat) (args : List Value) (frame : Frame) (stack : List Value) (memory : Memory) :
    step body op pc args (frame.relocate f) stack memory =
      (step body op pc args frame stack memory).map (FrameAction.relocateHandlers f) := by
  by_cases shared : Dispatch.runsInTail op = true
  · simp only [Dispatch.step_tail _ _ _ _ _ _ shared, Dispatch.specified]
    split
    · rfl
    exact sharedTail_relocate ..
  cases pair : Dispatch.faultingPair? op with
  | some operate =>
    simp only [Dispatch.step_faultingPair _ _ _ _ _ _ pair, Dispatch.specified,
      Dispatch.arithmeticPair, Dispatch.pushArithmetic]
    repeat' first | exact sharedTail_relocate .. | refine bind_relocate fun _ => ?_ | split | rfl
  | none =>
  cases conversion : Dispatch.faultingConversion? op with
  | some convert =>
    simp only [Dispatch.step_faultingConversion _ _ _ _ _ _ conversion, Dispatch.specified,
      Dispatch.convertedNumber, Dispatch.pushArithmetic]
    repeat' first | exact sharedTail_relocate .. | refine bind_relocate fun _ => ?_ | split | rfl
  | none =>
  by_cases tests : Dispatch.testsOperands op = true
  · cases op <;> first | (cases tests; done) | skip
    all_goals operand_tests
    case stloc => dsimp only [Frame.relocate]; repeat' first
        | exact sharedTail_relocate .. | refine bind_relocate fun _ => ?_ | split | rfl
    case starg =>
      split
      · rfl
      split
      · simp only [storeArgument, Frame.relocate]
        cases body.argumentAccess _ with
        | value => rfl
        | home slot =>
          dsimp only
          cases frame.locals[slot]? with
          | none => rfl
          | some home =>
            simp only [bind_assoc, pure_bind]
            relocate_actions
      · exact sharedTail_relocate ..
    all_goals repeat' first
      | with_reducible exact sharedTail_relocate ..
      | refine bind_relocate fun _ => ?_
      | unfold referenceCompareCall
      | unfold referenceSubtractCall
      | split
      | rfl
  cases op <;> first
    | exact absurd rfl shared
    | exact absurd rfl tests
    | (cases pair; done)
    | (cases conversion; done)
    | skip
  case' ldtoken operand => cases operand
  all_goals
    unfold step
    refine guarded_relocate (observed := unspecifiedOperands _ _) ?_
    dsimp only
  case neg.endfinally => exact endFinallyStep_relocate ..
  case neg.leave => unfold leaveStep leaveFrom; relocate_actions
  case neg.call =>
    simp only [observedCall, callbackCall, stringCreateStep, callArgument_relocate]
    repeat' first | with_reducible exact modelStep_relocateHandlers .. |
      refine bind_relocate fun _ => ?_ | split | rfl
  case neg.callvirt =>
    simp only [callArgument_relocate]
    repeat' first | with_reducible exact modelStep_relocateHandlers .. |
      refine bind_relocate fun _ => ?_ | split | rfl
  case neg.newobj =>
    simp only [newobjStep, constructAggregate, constructHolder, constructObject,
      callArgument_relocate]
    repeat' first | with_reducible exact modelStep_relocateHandlers .. |
      refine bind_relocate fun _ => ?_ | split | rfl
  case neg.calli =>
    simp only [calliStep, callArgument_relocate]
    relocate_actions
  case neg.localloc =>
    unfold localAllocation
    split
    · split <;> try rfl
      all_goals
        simp only [allocateStack_relocate, pure_bind]
        cases allocateStack memory frame _ _ <;> rfl
    · rfl
  case neg.initobj =>
    simp only [initializeSpanHome, Frame.relocate]
    relocate_actions
  case neg.ret => unfold returnFrom; relocate_actions
  case neg.ldobj => rw [viewOperands_relocate]; relocate_actions
  all_goals try dsimp only [Frame.relocate]
  all_goals relocate_actions

#print axioms step_relocateHandlers

end CIL.Safety
