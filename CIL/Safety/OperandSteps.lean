import CIL.Safety.Execution

/-!
# Operand cases of the step dispatcher

`step` chooses the case of an arithmetic instruction, a comparison or a branch by the kinds of its
operands, in two matches over every instruction. The equations here state each such instruction as
a chain of small tests over its operand stack that ends in `Dispatch.sharedTail`, the computation
`step` applies to every instruction without a case of its own. A theorem about both sides of a
simulation relates the tests one at a time and never splits the matches of `step`.
-/

namespace CIL.Safety.Dispatch

/-- The unspecified-bits guard of `step` before what `op` does with its operands. -/
def specified (op : CIL.Instruction) (stack : List Value) (result : ExecutionResult FrameAction) :
    ExecutionResult FrameAction :=
  if unspecifiedOperands (observerCount op) stack then
    .error (.unsupported "Instruction observes unspecified vector bits")
  else result

/-- What `step` does with an instruction whose operands reach none of its own cases. -/
def sharedTail (profile : FeatureProfile) (op : CIL.Instruction) (pc : Nat)
    (frame : Frame) (stack : List Value) (memory : Memory) : ExecutionResult FrameAction :=
  match pureArity op with
  | some argc =>
    if stack.length < argc then .error .invalidState else do
      let values ← scalars (stack.take argc)
      let some (.next target result _) := CIL.step op false none pc values (fun _ => none) profile
        | .error .invalidState
      let result ← (result.map Value.scalar).mapM (checkedValue memory)
      return .next target (result ++ stack.drop argc) frame memory
  | none => do
    let (memory, values) ← instruction op stack memory
    return .next (pc + 1) values frame memory

/-- Resumes at `first` when a branch's test holds and at `second` when it fails. -/
def branchTo (frame : Frame) (memory : Memory) (first second : Nat) (holds : Bool)
    (rest : List Value) : ExecutionResult FrameAction :=
  return .next (if holds then first else second) rest frame memory

/-- Resumes at `next` with the outcome of a test pushed as 1 or 0. -/
def pushTest (frame : Frame) (memory : Memory) (next : Nat) (holds : Bool)
    (rest : List Value) : ExecutionResult FrameAction :=
  return .next next (.scalar (.i32 (if holds then 1 else 0)) :: rest) frame memory

/-- Compares type identities, object references or a value array and null.
    Other operands run `tail`. -/
def comparedValues
    (types : Extraction.TypeExpr → Extraction.TypeExpr → ExecutionResult Bool)
    (objects : ManagedReference → ManagedReference → ExecutionResult Bool)
    (arrays : ArrayView → ManagedReference → ExecutionResult Bool)
    (resume : Bool → List Value → ExecutionResult FrameAction)
    (tail : ExecutionResult FrameAction) : List Value → ExecutionResult FrameAction
  | .runtimeType right :: .runtimeType left :: rest => do resume (← types left right) rest
  | .object right :: .object left :: rest => do resume (← objects left right) rest
  | .object other :: .array view :: rest
  | .array view :: .object other :: rest => do resume (← arrays view other) rest
  | _ => tail

/-- Compares two objects or tests an array against null. Other operands run `tail`. -/
def comparedObjects (objects : ManagedReference → ManagedReference → ExecutionResult Bool)
    (arrays : ArrayView → ManagedReference → ExecutionResult Bool)
    (resume : Bool → List Value → ExecutionResult FrameAction)
    (tail : ExecutionResult FrameAction) : List Value → ExecutionResult FrameAction
  | .object right :: .object left :: rest => do resume (← objects left right) rest
  | .object other :: .array view :: rest => do resume (← arrays view other) rest
  | _ => tail

/-- Resumes with the comparison of two references, deepest first, readonly or not; other
    operands run `tail`. -/
def comparedReferences
    (references : ManagedReference → ManagedReference → ExecutionResult Bool)
    (resume : Bool → List Value → ExecutionResult FrameAction)
    (tail : ExecutionResult FrameAction) : List Value → ExecutionResult FrameAction
  | .reference right :: .reference left :: rest
  | .reference right :: .readOnlyReference left :: rest
  | .readOnlyReference right :: .reference left :: rest
  | .readOnlyReference right :: .readOnlyReference left :: rest => do
    resume (← references left right) rest
  | _ => tail

/-- Resumes with what a test of an object answers; another operand runs `tail`. -/
def testedObject {α : Type} (objects : ManagedReference → ExecutionResult α)
    (resume : α → List Value → ExecutionResult FrameAction)
    (tail : ExecutionResult FrameAction) : List Value → ExecutionResult FrameAction
  | .object value :: rest => do resume (← objects value) rest
  | _ => tail

/-- Resumes with the null test of a value array or a reference, readonly or not. -/
def testedReference (references : ManagedReference → ExecutionResult Bool)
    (arrays : ArrayView → ManagedReference → ExecutionResult Bool)
    (resume : Bool → List Value → ExecutionResult FrameAction)
    (tail : ExecutionResult FrameAction) : List Value → ExecutionResult FrameAction
  | .array view :: rest => do resume (← arrays view .null) rest
  | .reference value :: rest | .readOnlyReference value :: rest => do
    resume (← references value) rest
  | _ => tail

/-- `pair` over two references, readonly or not; other operands run `tail`. -/
def referencePair (pair tail : ExecutionResult FrameAction) :
    List Value → ExecutionResult FrameAction
  | .reference _ :: .reference _ :: _
  | .reference _ :: .readOnlyReference _ :: _
  | .readOnlyReference _ :: .reference _ :: _
  | .readOnlyReference _ :: .readOnlyReference _ :: _ => pair
  | _ => tail

/-- `offset` over a reference and a number in either order; other operands run `tail`. -/
def referenceOffset (offset tail : ExecutionResult FrameAction) :
    List Value → ExecutionResult FrameAction
  | .scalar _ :: .reference _ :: _
  | .reference _ :: .scalar _ :: _
  | .scalar _ :: .readOnlyReference _ :: _
  | .readOnlyReference _ :: .scalar _ :: _ => offset
  | _ => tail

/-- `offset` over a reference below a number and `difference` over two references, deepest
    first; other operands run `tail`. -/
def referenceSubtraction (offset : ExecutionResult FrameAction)
    (difference : ManagedReference → ManagedReference → List Value → ExecutionResult FrameAction)
    (tail : ExecutionResult FrameAction) : List Value → ExecutionResult FrameAction
  | .scalar _ :: .reference _ :: _ | .scalar _ :: .readOnlyReference _ :: _ => offset
  | .reference right :: .reference left :: rest
  | .reference right :: .readOnlyReference left :: rest
  | .readOnlyReference right :: .reference left :: rest
  | .readOnlyReference right :: .readOnlyReference left :: rest => difference left right rest
  | _ => tail

/-- `advance` over a native table and a number in either order; other operands run `tail`. -/
def tableOffset
    (advance : CIL.Value → CIL.MethodTable → List Value → ExecutionResult FrameAction)
    (tail : ExecutionResult FrameAction) : List Value → ExecutionResult FrameAction
  | .scalar offset :: .methodTable table :: rest
  | .methodTable table :: .scalar offset :: rest => advance offset table rest
  | _ => tail

/-- A native table cursor moved by a byte count, keeping the table's identities. -/
def advanceTable (pc : Nat) (frame : Frame) (memory : Memory) (offset : CIL.Value)
    (table : CIL.MethodTable) (rest : List Value) : ExecutionResult FrameAction := do
  let offset ← match offset with
    | .i32 bits => .ok (bits.signExtend 64)
    | .i64 bits => .ok bits
    | _ => .error .invalidState
  let selected ← checkedAt .null nativeMethodWidth (addNativeTable table memory offset)
  return .next (pc + 1) (.methodTable selected :: rest) frame memory

/-- Pushes the checked result of an arithmetic operation, or raises its fault. -/
def pushArithmetic (pc : Nat) (frame : Frame) (memory : Memory)
    (result : Except CIL.ArithmeticFault CIL.Value) (rest : List Value) :
    ExecutionResult FrameAction := do
  let value ← result.mapError ExecutionFault.arithmetic
  return .next (pc + 1) ((← checkedValue memory (.scalar value)) :: rest) frame memory

/-- `operate` over two numbers, deepest first; other operands run `tail`. -/
def arithmeticPair (operate : CIL.Value → CIL.Value → Except CIL.ArithmeticFault CIL.Value)
    (push : Except CIL.ArithmeticFault CIL.Value → List Value → ExecutionResult FrameAction)
    (tail : ExecutionResult FrameAction) : List Value → ExecutionResult FrameAction
  | .scalar right :: .scalar left :: rest => push (operate left right) rest
  | _ => tail

/-- `convert` over one number; another operand runs `tail`. -/
def convertedNumber (convert : CIL.Value → Except CIL.ArithmeticFault CIL.Value)
    (push : Except CIL.ArithmeticFault CIL.Value → List Value → ExecutionResult FrameAction)
    (tail : ExecutionResult FrameAction) : List Value → ExecutionResult FrameAction
  | .scalar value :: rest => push (convert value) rest
  | _ => tail

/-- `use` over the top operand; an empty stack runs `tail`. -/
def topOperand (use : Value → List Value → ExecutionResult FrameAction)
    (tail : ExecutionResult FrameAction) : List Value → ExecutionResult FrameAction
  | value :: rest => use value rest
  | _ => tail

/-- `use` over a number; another operand runs `tail`. -/
def topNumber (use : CIL.Value → List Value → ExecutionResult FrameAction)
    (tail : ExecutionResult FrameAction) : List Value → ExecutionResult FrameAction
  | .scalar value :: rest => use value rest
  | _ => tail

/-- The faulting operation of an instruction over two numbers, deepest first. -/
def faultingPair? :
    CIL.Instruction → Option (CIL.Value → CIL.Value → Except CIL.ArithmeticFault CIL.Value)
  | .add_ovf => some (CIL.checkedValues .add true)
  | .add_ovf_un => some (CIL.checkedValues .add false)
  | .sub_ovf => some (CIL.checkedValues .sub true)
  | .sub_ovf_un => some (CIL.checkedValues .sub false)
  | .mul_ovf => some (CIL.checkedValues .mul true)
  | .mul_ovf_un => some (CIL.checkedValues .mul false)
  | .div => some (CIL.divideValues true false)
  | .div_un => some (CIL.divideValues false false)
  | .rem => some (CIL.divideValues true true)
  | .rem_un => some (CIL.divideValues false true)
  | _ => none

/-- The range-checked conversion of an instruction over one number. -/
def faultingConversion? :
    CIL.Instruction → Option (CIL.Value → Except CIL.ArithmeticFault CIL.Value)
  | .conv_ovf target => some (CIL.convertInteger target.width target.signed false)
  | .conv_ovf_un target => some (CIL.convertInteger target.width target.signed true)
  | _ => none

/-- The instructions `step` handles only in its shared tail. -/
def runsInTail : CIL.Instruction → Bool
  | .nop | .dup | .pop | .ldc_i4 _ | .ldc_i8 _ | .ldnull
  | .neg | .not | .mul | .and | .or | .xor | .shl | .shr | .shr_un | .clt | .cgt
  | .conv_i1 | .conv_i2 | .conv_i4 | .conv_i8 | .conv_i
  | .conv_u1 | .conv_u2 | .conv_u4 | .conv_u8 | .conv_u
  | .br _ | .bge _ | .blt _ | .bgt _ | .ble _ | .switch _
  | .ldind _ | .stind _ | .ldlen | .ldelem _ | .ldelem_ref | .stelem _ | .stelem_ref => true
  | _ => false

section Equations

variable (body : CIL.Method) (target pc : Nat) (args : List Value) (frame : Frame)
  (stack : List Value) (memory : Memory)

-- The tests nest as the matches of `step` do, so the kernel can compare the two sides.

/-- An instruction of the shared tail runs it behind the guard. -/
theorem step_tail {op : CIL.Instruction} (tail : runsInTail op = true) :
    step body op pc args frame stack memory =
      specified op stack (sharedTail body.profile op pc frame stack memory) := by
  cases op <;> first | (cases tail; done) | cil_kernel_rfl

/-- Faulting arithmetic operates on two numbers. -/
theorem step_faultingPair {op : CIL.Instruction}
    {operate : CIL.Value → CIL.Value → Except CIL.ArithmeticFault CIL.Value}
    (faulting : faultingPair? op = some operate) :
    step body op pc args frame stack memory = specified op stack
      (arithmeticPair operate (pushArithmetic pc frame memory)
        (sharedTail body.profile op pc frame stack memory) stack) := by
  cases op <;> cases faulting <;> cil_kernel_rfl

/-- A range-checked conversion reads one number. -/
theorem step_faultingConversion {op : CIL.Instruction}
    {convert : CIL.Value → Except CIL.ArithmeticFault CIL.Value}
    (faulting : faultingConversion? op = some convert) :
    step body op pc args frame stack memory = specified op stack
      (convertedNumber convert (pushArithmetic pc frame memory)
        (sharedTail body.profile op pc frame stack memory) stack) := by
  cases op <;> cases faulting <;> cil_kernel_rfl

/-- `add` offsets a native table or a reference. -/
theorem step_add : step body .add pc args frame stack memory = specified .add stack
    (tableOffset (advanceTable pc frame memory)
      (referenceOffset
        (do
          let (memory, values) ← referenceAddInstruction 1 true stack memory
          return .next (pc + 1) values frame memory)
        (sharedTail body.profile .add pc frame stack memory) stack) stack) := by
  cil_kernel_rfl

/-- `sub` offsets a reference or takes the difference of two. -/
theorem step_sub : step body .sub pc args frame stack memory = specified .sub stack
    (referenceSubtraction (referenceSubtractCall pc frame stack memory)
      (fun left right rest => do
        let result ← referenceDifference memory left right
        return .next (pc + 1) (.scalar (.i64 result) :: rest) frame memory)
      (sharedTail body.profile .sub pc frame stack memory) stack) := by
  cil_kernel_rfl

/-- `ceq` compares types, objects or references, or tests a value array against null. -/
theorem step_ceq : step body .ceq pc args frame stack memory = specified .ceq stack
    (comparedValues runtimeTypeEqual (objectEqual memory) (arrayNullTest memory false)
      (pushTest frame memory (pc + 1))
      (referencePair (referenceCompareCall .same pc frame stack memory)
        (sharedTail body.profile .ceq pc frame stack memory) stack) stack) := by
  cil_kernel_rfl

/-- `cgt_un` tests an object or array against null or compares two references. -/
theorem step_cgt_un : step body .cgt_un pc args frame stack memory = specified .cgt_un stack
    (comparedObjects (objectAboveNull memory) (arrayNullTest memory true)
      (pushTest frame memory (pc + 1))
      (referencePair (referenceCompareCall .greater pc frame stack memory)
        (sharedTail body.profile .cgt_un pc frame stack memory) stack) stack) := by
  cil_kernel_rfl

/-- `clt_un` compares two references. -/
theorem step_clt_un : step body .clt_un pc args frame stack memory = specified .clt_un stack
    (referencePair (referenceCompareCall .less pc frame stack memory)
      (sharedTail body.profile .clt_un pc frame stack memory) stack) := by
  cil_kernel_rfl

/-- `castclass` keeps an object of the class and raises on another. -/
theorem step_castclass (type : Extraction.TypeExpr) :
    step body (.castclass type) pc args frame stack memory = specified (.castclass type) stack
      (testedObject (objectTest memory type true)
        (fun result rest => return .next (pc + 1) (.object result :: rest) frame memory)
        (sharedTail body.profile (.castclass type) pc frame stack memory) stack) := by
  cil_kernel_rfl

/-- `isinst` keeps an object of the class and pushes null for another. -/
theorem step_isinst (type : Extraction.TypeExpr) :
    step body (.isinst type) pc args frame stack memory = specified (.isinst type) stack
      (testedObject (objectTest memory type false)
        (fun result rest => return .next (pc + 1) (.object result :: rest) frame memory)
        (sharedTail body.profile (.isinst type) pc frame stack memory) stack) := by
  cil_kernel_rfl

/-- `starg` stores the top operand in the argument's home. -/
theorem step_starg (index : Nat) :
    step body (.starg index) pc args frame stack memory = specified (.starg index) stack
      (topOperand
        (fun value rest => do
          let (frame, memory) ← storeArgument body index value frame memory
          return .next (pc + 1) rest frame memory)
        (sharedTail body.profile (.starg index) pc frame stack memory) stack) := by
  cil_kernel_rfl

/-- `stloc` stores the top operand in the local's slot. -/
theorem step_stloc (index : Nat) :
    step body (.stloc index) pc args frame stack memory = specified (.stloc index) stack
      (topOperand
        (fun value rest => do
          let some slot := frame.locals[index]? | .error .invalidState
          let (slot, memory) ← storeLocal memory slot value
          return .next (pc + 1) rest { frame with locals := frame.locals.set index slot } memory)
        (sharedTail body.profile (.stloc index) pc frame stack memory) stack) := by
  cil_kernel_rfl

/-- `newarr` allocates as many elements as its operand counts. -/
theorem step_newarr (element : Extraction.TypeExpr) :
    step body (.newarr element) pc args frame stack memory = specified (.newarr element) stack
      (topNumber
        (fun length rest => do
          let (array, memory) ← allocateElements (body.elementShape element) length memory
          return .next (pc + 1) (array :: rest) frame memory)
        (sharedTail body.profile (.newarr element) pc frame stack memory) stack) := by
  cil_kernel_rfl

/-- `beq` compares two operands and jumps when they are equal. -/
theorem step_beq :
    step body (.beq target) pc args frame stack memory = specified (.beq target) stack
      (comparedValues runtimeTypeEqual (objectEqual memory) (arrayNullTest memory false)
        (branchTo frame memory target (pc + 1))
        (comparedReferences (referenceEqual memory) (branchTo frame memory target (pc + 1))
          (sharedTail body.profile (.beq target) pc frame stack memory) stack) stack) := by
  cil_kernel_rfl

/-- `bne_un` compares two operands and jumps when they differ. -/
theorem step_bne_un :
    step body (.bne_un target) pc args frame stack memory = specified (.bne_un target) stack
      (comparedValues runtimeTypeEqual (objectEqual memory) (arrayNullTest memory false)
        (branchTo frame memory (pc + 1) target)
        (comparedReferences (referenceEqual memory) (branchTo frame memory (pc + 1) target)
          (sharedTail body.profile (.bne_un target) pc frame stack memory) stack) stack) := by
  cil_kernel_rfl

/-- `blt_un` jumps when the deeper reference is below the other. -/
theorem step_blt_un :
    step body (.blt_un target) pc args frame stack memory = specified (.blt_un target) stack
      (comparedReferences (referenceLess memory) (branchTo frame memory target (pc + 1))
        (sharedTail body.profile (.blt_un target) pc frame stack memory) stack) := by
  cil_kernel_rfl

/-- `bge_un` jumps unless the deeper reference is below the other. -/
theorem step_bge_un :
    step body (.bge_un target) pc args frame stack memory = specified (.bge_un target) stack
      (comparedReferences (referenceLess memory) (branchTo frame memory (pc + 1) target)
        (sharedTail body.profile (.bge_un target) pc frame stack memory) stack) := by
  cil_kernel_rfl

/-- `bgt_un` jumps when the deeper reference is above the other. -/
theorem step_bgt_un :
    step body (.bgt_un target) pc args frame stack memory = specified (.bgt_un target) stack
      (comparedReferences (fun left right => referenceLess memory right left)
        (branchTo frame memory target (pc + 1))
        (sharedTail body.profile (.bgt_un target) pc frame stack memory) stack) := by
  cil_kernel_rfl

/-- `ble_un` jumps unless the deeper reference is above the other. -/
theorem step_ble_un :
    step body (.ble_un target) pc args frame stack memory = specified (.ble_un target) stack
      (comparedReferences (fun left right => referenceLess memory right left)
        (branchTo frame memory (pc + 1) target)
        (sharedTail body.profile (.ble_un target) pc frame stack memory) stack) := by
  cil_kernel_rfl

/-- `brfalse` jumps when its operand is null. -/
theorem step_brfalse :
    step body (.brfalse target) pc args frame stack memory = specified (.brfalse target) stack
      (testedObject (objectNonNull memory) (branchTo frame memory (pc + 1) target)
        (testedReference (referenceNonNull memory) (arrayNullTest memory true)
          (branchTo frame memory (pc + 1) target)
          (sharedTail body.profile (.brfalse target) pc frame stack memory) stack) stack) := by
  cil_kernel_rfl

/-- `brtrue` jumps when its operand is not null. -/
theorem step_brtrue :
    step body (.brtrue target) pc args frame stack memory = specified (.brtrue target) stack
      (testedObject (objectNonNull memory) (branchTo frame memory target (pc + 1))
        (testedReference (referenceNonNull memory) (arrayNullTest memory true)
          (branchTo frame memory target (pc + 1))
          (sharedTail body.profile (.brtrue target) pc frame stack memory) stack) stack) := by
  cil_kernel_rfl

end Equations

#print axioms step_tail
#print axioms step_faultingPair
#print axioms step_faultingConversion
#print axioms step_add
#print axioms step_sub
#print axioms step_ceq
#print axioms step_cgt_un
#print axioms step_clt_un
#print axioms step_castclass
#print axioms step_isinst
#print axioms step_starg
#print axioms step_stloc
#print axioms step_newarr
#print axioms step_beq
#print axioms step_bne_un
#print axioms step_blt_un
#print axioms step_bge_un
#print axioms step_bgt_un
#print axioms step_ble_un
#print axioms step_brfalse
#print axioms step_brtrue

/-- Whether an instruction chooses its case by operands other than two numbers. -/
def testsOperands : CIL.Instruction → Bool
  | .add | .sub | .ceq | .cgt_un | .clt_un | .castclass _ | .isinst _ | .starg _ | .stloc _
  | .newarr _ | .beq _ | .bne_un _ | .blt_un _ | .bge_un _ | .bgt_un _ | .ble_un _ | .brfalse _
  | .brtrue _ => true
  | _ => false

/-- Rewrites each step of an instruction that `testsOperands` by the equation that names its
    tests, then opens the tests. A shared tail stays folded as `sharedTail`. -/
macro "operand_tests" at_:(Lean.Parser.Tactic.location)? : tactic => `(tactic| (
  simp only [
    CIL.Safety.Dispatch.step_add, CIL.Safety.Dispatch.step_sub, CIL.Safety.Dispatch.step_ceq,
    CIL.Safety.Dispatch.step_cgt_un, CIL.Safety.Dispatch.step_clt_un,
    CIL.Safety.Dispatch.step_castclass, CIL.Safety.Dispatch.step_isinst,
    CIL.Safety.Dispatch.step_starg, CIL.Safety.Dispatch.step_stloc,
    CIL.Safety.Dispatch.step_newarr, CIL.Safety.Dispatch.step_beq,
    CIL.Safety.Dispatch.step_bne_un, CIL.Safety.Dispatch.step_blt_un,
    CIL.Safety.Dispatch.step_bge_un, CIL.Safety.Dispatch.step_bgt_un,
    CIL.Safety.Dispatch.step_ble_un, CIL.Safety.Dispatch.step_brfalse,
    CIL.Safety.Dispatch.step_brtrue] $[$at_]?
  try unfold CIL.Safety.Dispatch.specified $[$at_]?
  try unfold CIL.Safety.Dispatch.comparedValues $[$at_]?
  try unfold CIL.Safety.Dispatch.comparedObjects $[$at_]?
  try unfold CIL.Safety.Dispatch.comparedReferences $[$at_]?
  try unfold CIL.Safety.Dispatch.testedObject $[$at_]?
  try unfold CIL.Safety.Dispatch.testedReference $[$at_]?
  try unfold CIL.Safety.Dispatch.referencePair $[$at_]?
  try unfold CIL.Safety.Dispatch.referenceOffset $[$at_]?
  try unfold CIL.Safety.Dispatch.referenceSubtraction $[$at_]?
  try unfold CIL.Safety.Dispatch.tableOffset $[$at_]?
  try unfold CIL.Safety.Dispatch.advanceTable $[$at_]?
  try unfold CIL.Safety.Dispatch.arithmeticPair $[$at_]?
  try unfold CIL.Safety.Dispatch.convertedNumber $[$at_]?
  try unfold CIL.Safety.Dispatch.pushArithmetic $[$at_]?
  try unfold CIL.Safety.Dispatch.topOperand $[$at_]?
  try unfold CIL.Safety.Dispatch.topNumber $[$at_]?
  try unfold CIL.Safety.Dispatch.branchTo $[$at_]?
  try unfold CIL.Safety.Dispatch.pushTest $[$at_]?))

end CIL.Safety.Dispatch
