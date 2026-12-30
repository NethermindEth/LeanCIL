import CIL.InstructionEquations
import CIL.Safety.SymbolicExecution
import Tests.Support

/-!
# Instruction equations for a parametric body

`cil_instruction_equations` on a hand-written body over two feature flags and a callee index,
shaped like `if (Avx2.IsSupported) { ... } else { ... }`. The equations keep each
feature-dependent instruction as an `if`, fetch instructions from a body that cannot be
unfolded, and decide the `if` from facts about symbolic flags or from literal flags. A run
proved once over the flags is then bound to concrete profiles without restating the body.
-/

namespace Tests.InstructionEquations

/-- The instruction a profile extraction emits for code its feature tests exclude. -/
abbrev unreachable : CIL.Instruction := .unadmitted 0

/-- `if (Avx2.IsSupported) return Callee(a, b); return Sse42.IsSupported ? b : a;` with the
    paths of the other profile padded as `unreachable`, so every profile has the same pcs. -/
def dispatchBody (sse42 avx2 : Bool) (callee : Nat) : CIL.Method :=
  { profile := { sse42, avx2 }, returnsValue := true, locals := [], links := [(4, .direct callee)],
    code := [
    .call (Tests.supportedGetter "X86.Avx2"),
    .brfalse 6,
    if avx2 then .ldarg 0 else unreachable,
    if avx2 then .ldarg 1 else unreachable,
    if avx2 then .call (Tests.callee 2) else unreachable,
    if avx2 then .ret else unreachable,
    if avx2 then unreachable else if sse42 then .ldarg 1 else .ldarg 0,
    if avx2 then unreachable else .ret] }

cil_instruction_equations dispatchBody

-- The statement keeps the feature test and the called method as the body writes them.
/--
info: Tests.InstructionEquations.dispatchBody_instruction4 (sse42 avx2 : Bool) (callee : Nat) :
  (dispatchBody sse42 avx2 callee).code[4]? =
    some (if avx2 = true then CIL.Instruction.call (Tests.callee 2) else unreachable)
-/
#guard_msgs (whitespace := lax) in #check dispatchBody_instruction4

-- Both axioms come from the list lookup instance, as for the extractor's equations.
/--
info: 'Tests.InstructionEquations.dispatchBody_instruction4' depends on axioms:
  [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in #print axioms dispatchBody_instruction4

open Lean in
/-- Fails unless `body` has an equation for each of its `length` pcs, each using only the
    axioms of the list lookup itself. -/
def auditEquations (body : Name) (length : Nat) : CoreM Unit := do
  for pc in [0:length] do
    let name := body.appendAfter s!"_instruction{pc}"
    unless (← getEnv).contains name do throwError "missing {name}"
    let axioms ← collectAxioms name
    unless axioms.all [``propext, ``Classical.choice].contains do throwError "{name} depends on {axioms}"

run_cmd Lean.Elab.Command.liftCoreM (auditEquations ``dispatchBody 8)

-- One equation per pc and no more: pc 7 is the last instruction.
example : ∀ sse42 avx2 callee, (dispatchBody sse42 avx2 callee).code[7]? =
    some (if avx2 then unreachable else .ret) := dispatchBody_instruction7
/-- error: Unknown identifier `dispatchBody_instruction8` -/
#guard_msgs in #check dispatchBody_instruction8

section Sealed

-- With the body sealed, reduction cannot fetch an instruction; only the equations can.
attribute [local irreducible] dispatchBody

-- `cil_lookup` closes a lookup through the `@[cil_code]` equations where `rfl` cannot.
example (sse42 avx2 : Bool) (callee : Nat) :
    ∃ op, (dispatchBody sse42 avx2 callee).code[1]? = some op ∧ op = .brfalse 6 :=
  ⟨_, by (fail_if_success rfl); cil_lookup [], by with_reducible rfl⟩

-- Symbolic flags: a fact about each flag decides the fetched instruction's feature test.
example (sse42 avx2 : Bool) (callee : Nat) (wide : avx2 = true) :
    ∃ op, (dispatchBody sse42 avx2 callee).code[4]? = some op ∧ op = .call (Tests.callee 2) :=
  ⟨_, by cil_lookup [wide], by with_reducible rfl⟩

example (sse42 avx2 : Bool) (callee : Nat) (scalar : avx2 = false) (narrow : sse42 = true) :
    ∃ op, (dispatchBody sse42 avx2 callee).code[6]? = some op ∧ op = .ldarg 1 :=
  ⟨_, by cil_lookup [scalar, narrow], by with_reducible rfl⟩

-- Concrete profiles: literal flags decide the test with no fact.
example : ∃ op, (dispatchBody true false 3).code[6]? = some op ∧ op = .ldarg 1 :=
  ⟨_, by cil_lookup [], by with_reducible rfl⟩

example : ∃ op, (dispatchBody false false 3).code[6]? = some op ∧ op = .ldarg 0 :=
  ⟨_, by cil_lookup [], by with_reducible rfl⟩

example : ∃ op, (dispatchBody false true 3).code[4]? = some op ∧ op = .call (Tests.callee 2) :=
  ⟨_, by cil_lookup [], by with_reducible rfl⟩

end Sealed

/-- The scalar path from a fact about a symbolic AVX2 flag: the `.ret` at pc 7 is fetched
    decided, so the run returns instead of stopping on an undecided `if`. -/
theorem sse42_returns (program : CIL.Program) (index callee : Nat) (avx2 : Bool)
    (scalar : avx2 = false) (found : program[index]? = some (dispatchBody true avx2 callee))
    (memory : CIL.Safety.Memory) (left right : CIL.W32) :
    CIL.Safety.invoke program 5 index [.scalar (.i32 left), .scalar (.i32 right)] memory =
      .ok (memory.enterActivation, [.scalar (.i32 right)]) := by
  cil_checked_steps [scalar]

/--
info: 'Tests.InstructionEquations.sse42_returns' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sse42_returns

/-- The scalar path over both flags and the callee index; only the result's own `if` on the
    SSE4.2 flag is split. -/
theorem scalar_returns (program : CIL.Program) (index callee : Nat) (sse42 avx2 : Bool)
    (scalar : avx2 = false) (found : program[index]? = some (dispatchBody sse42 avx2 callee))
    (memory : CIL.Safety.Memory) (left right : CIL.W32) :
    CIL.Safety.invoke program 5 index [.scalar (.i32 left), .scalar (.i32 right)] memory =
      .ok (memory.enterActivation, [.scalar (.i32 (if sse42 then right else left))]) := by
  cases sse42 <;> cil_checked_steps [scalar]

/--
info: 'Tests.InstructionEquations.scalar_returns' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms scalar_returns

-- The same theorem binds the scalar and SSE4.2 profiles without restating the body.
example (memory : CIL.Safety.Memory) (left right : CIL.W32) :
    CIL.Safety.invoke [dispatchBody false false 0] 5 0
      [.scalar (.i32 left), .scalar (.i32 right)] memory =
      .ok (memory.enterActivation, [.scalar (.i32 left)]) :=
  scalar_returns _ 0 0 false false rfl rfl memory left right

example (memory : CIL.Safety.Memory) (left right : CIL.W32) :
    CIL.Safety.invoke [dispatchBody true false 0] 5 0
      [.scalar (.i32 left), .scalar (.i32 right)] memory =
      .ok (memory.enterActivation, [.scalar (.i32 right)]) :=
  scalar_returns _ 0 0 true false rfl rfl memory left right

/-- `return Callee(a);` with the callee index as a parameter: its call site's link is a table
    entry, so the command states it. -/
def callingBody (callee : Nat) : CIL.Method :=
  { returnsValue := true, locals := [], code := [.ldarg 0, .call (Tests.callee 1) {}, .ret],
    links := [(1, .direct callee)] }

cil_instruction_equations callingBody

/--
info: Tests.InstructionEquations.callingBody_link1 (callee : Nat) :
  (callingBody callee).linkAt 1 = some (CIL.Link.direct callee)
-/
#guard_msgs (whitespace := lax) in #check callingBody_link1

-- A pc that is not a call site gets no link fact; a call a feature flag decides gets the one its
-- table entry states.
/-- error: Unknown identifier `callingBody_link0` -/
#guard_msgs in #check callingBody_link0
example (sse42 avx2 : Bool) (callee : Nat) :
    (dispatchBody sse42 avx2 callee).linkAt 4 = some (.direct callee) :=
  dispatchBody_link4 sse42 avx2 callee

section SealedCall

attribute [local irreducible] callingBody

/-- With the body sealed, the call enters its parameter callee by the link fact alone. -/
theorem sealed_call (callee : Nat) (args : List CIL.Safety.Value) (frame : CIL.Safety.Frame)
    (memory : CIL.Safety.Memory) (argument : CIL.W64) :
    CIL.Safety.step (callingBody callee) (.call (Tests.callee 1)) 1 args frame
        [.scalar (.i64 argument)] memory =
      .ok (.call callee [.scalar (.i64 argument)] [] memory) := by
  cil_checked_step []

/--
info: 'Tests.InstructionEquations.sealed_call' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sealed_call

end SealedCall

section ExtractedLinks

/-- The links of an extraction's call sites, named and tagged as the extractor writes them. -/
@[cil_code] def namedDirect : CIL.Link := .direct 1
/-- The link of a constructor call site, as the extractor writes it. -/
@[cil_code] def namedAggregate : CIL.Link := .aggregate 1 8

/-- An extracted body: an explicit table and one generated fact per call site. -/
def linkedBody : CIL.Method :=
  { returnsValue := true, locals := [],
    code := [.ldarg 0, .call (Tests.callee 1) {}, .newobj (.arity 0), .ret],
    links := [(1, namedDirect), (2, namedAggregate)] }

@[cil_code] theorem linkedBody_link1 : linkedBody.linkAt 1 = some namedDirect := rfl
@[cil_code] theorem linkedBody_link2 : linkedBody.linkAt 2 = some namedAggregate := rfl

-- Sealed, so each step below reads its link from the facts and not by evaluating the table.
attribute [local irreducible] linkedBody

/-- A call enters the method its site's fact and tagged link name. -/
theorem linked_call (args : List CIL.Safety.Value) (frame : CIL.Safety.Frame)
    (memory : CIL.Safety.Memory) (argument : CIL.W64) :
    CIL.Safety.step linkedBody (.call (Tests.callee 1)) 1 args frame [.scalar (.i64 argument)]
      memory =
      .ok (.call 1 [.scalar (.i64 argument)] [] memory) := by
  cil_checked_step []

/-- A call at a site linked to a constructor faults, which needs the link's constructor form. -/
theorem constructor_link_faults (args : List CIL.Safety.Value) (frame : CIL.Safety.Frame)
    (memory : CIL.Safety.Memory) (argument : CIL.W64) :
    CIL.Safety.step linkedBody (.call (Tests.callee 1)) 2 args frame [.scalar (.i64 argument)]
      memory =
      .error CIL.Safety.unlinkedCall := by
  cil_checked_step []

/--
info: 'Tests.InstructionEquations.linked_call' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms linked_call
/--
info: 'Tests.InstructionEquations.constructor_link_faults' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms constructor_link_faults

end ExtractedLinks

/-- Thirty-two linked calls in two full blocks of the table, with calls the table omits before,
    inside and after them. -/
def sparseBody : CIL.Method :=
  { returnsValue := true, locals := [],
    links := [(1, .direct 0), (4, .direct 0), (7, .direct 0), (10, .direct 0), (13, .direct 0),
      (19, .direct 0), (22, .direct 0), (25, .direct 0), (28, .direct 0), (31, .direct 0),
      (34, .direct 0), (37, .direct 0), (40, .direct 0), (43, .direct 0), (46, .direct 0),
      (49, .direct 0), (52, .direct 0), (55, .direct 0), (58, .direct 0), (64, .direct 0),
      (67, .direct 0), (70, .direct 0), (73, .direct 0), (76, .direct 0), (79, .direct 0),
      (82, .direct 0), (85, .direct 0), (88, .direct 0), (91, .direct 0), (94, .direct 0),
      (97, .direct 0), (100, .direct 0)],
    code := [.ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldarg 0, .call (Tests.callee 1) {}, .pop,
      .ldc_i4 0, .ret] }

cil_instruction_equations sparseBody

-- An omitted call reads its `none` from the block where its pc would sit, before the first block,
-- between keys of the second block, and after the last key of a full last block.
example : sparseBody.linkAt 16 = none := sparseBody_link16
example : sparseBody.linkAt 61 = none := sparseBody_link61
example : sparseBody.linkAt 103 = none := sparseBody_link103
example : sparseBody.linkAt 4 = some (.direct 0) := sparseBody_link4

/-- A call site its table omits. -/
def unlinkedBody : CIL.Method :=
  { returnsValue := true, locals := [], code := [.ldarg 0, .call (Tests.callee 1) {}, .ret],
    links := [] }

cil_instruction_equations unlinkedBody

/-- The run faults at the call's pc, before any callee runs. -/
theorem unlinked_call_faults (memory : CIL.Safety.Memory) (argument : CIL.W64) :
    CIL.Safety.invoke [unlinkedBody] 4 0 [.scalar (.i64 argument)] memory =
      .error ⟨0, 1, CIL.Safety.unlinkedCall⟩ := by
  cil_checked_steps []

/--
info: 'Tests.InstructionEquations.unlinked_call_faults' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms unlinked_call_faults

/-- A body composed from a padding block and a helper list, as transcriptions are written. -/
def composedBody (avx2 : Bool) : CIL.Method :=
  { returnsValue := false, locals := [],
    code := List.replicate 2 unreachable ++ tailCode avx2 }
where
  /-- The instructions after the padding. -/
  tailCode (avx2 : Bool) : List CIL.Instruction := [if avx2 then .nop else unreachable, .ret]

cil_instruction_equations composedBody

example (avx2 : Bool) :
    (composedBody avx2).code[2]? = some (if avx2 then .nop else unreachable) :=
  composedBody_instruction2 avx2
example (avx2 : Bool) : (composedBody avx2).code[3]? = some .ret :=
  composedBody_instruction3 avx2
run_cmd Lean.Elab.Command.liftCoreM (auditEquations ``composedBody 4)
/-- error: Unknown identifier `composedBody_instruction4` -/
#guard_msgs in #check composedBody_instruction4

/-- Not a method, so it has no instructions. -/
def notMethod (_avx2 : Bool) : Nat := 0

/-- error: cil_instruction_equations: Tests.InstructionEquations.notMethod does not define a
CIL.Method -/
#guard_msgs (whitespace := lax) in cil_instruction_equations notMethod

/-- A body whose code length depends on a parameter, which has no per-pc equations. -/
def lengthDependsBody (avx2 : Bool) : CIL.Method :=
  { returnsValue := false, locals := [], code := if avx2 then [.ret] else [.nop, .ret] }

/--
error: cil_instruction_equations: the instruction at pc 0 of
Tests.InstructionEquations.lengthDependsBody is not determined by its parameters, or the body
does not unfold; state each feature-dependent instruction as an `if` on the instruction,
padding the shorter side with `.unadmitted`, so every profile has the same pcs
-/
#guard_msgs (whitespace := lax) in cil_instruction_equations lengthDependsBody

/-- A body that agrees on its first instruction but not on its length. -/
def tailDependsBody (avx2 : Bool) : CIL.Method :=
  { returnsValue := false, locals := [], code := .nop :: if avx2 then [.ret] else [.nop, .ret] }

-- The walk fails at pc 1, and the command declares nothing, not even pc 0.
/--
error: cil_instruction_equations: the instruction at pc 1 of
Tests.InstructionEquations.tailDependsBody is not determined by its parameters, or the body
does not unfold; state each feature-dependent instruction as an `if` on the instruction,
padding the shorter side with `.unadmitted`, so every profile has the same pcs
-/
#guard_msgs (whitespace := lax) in cil_instruction_equations tailDependsBody
/-- error: Unknown identifier `tailDependsBody_instruction0` -/
#guard_msgs in #check tailDependsBody_instruction0

/-- A body with no parameters, as the extractor's own methods are. -/
def fixedBody : CIL.Method := { returnsValue := false, locals := [], code := [.nop, .ret] }

cil_instruction_equations fixedBody

example : fixedBody.code[1]? = some .ret := fixedBody_instruction1
example : ∃ op, fixedBody.code[0]? = some op ∧ op = .nop :=
  ⟨_, by cil_lookup [], by with_reducible rfl⟩

/-- A body with an implicit width and a hypothesis about it, both kept as parameters. -/
def guardedBody {width : Nat} (_wide : 32 < width) : CIL.Method :=
  { returnsValue := true, locals := [], code := [.ldc_i4 (BitVec.ofNat 32 width), .ret] }

cil_instruction_equations guardedBody

/--
info: Tests.InstructionEquations.guardedBody_instruction0 {width : Nat} (_wide : 32 < width) :
  (guardedBody _wide).code[0]? = some (CIL.Instruction.ldc_i4 (BitVec.ofNat 32 width))
-/
#guard_msgs (whitespace := lax) in #check guardedBody_instruction0

example (wide : 32 < 40) :
    ∃ op, (guardedBody wide).code[0]? = some op ∧ op = .ldc_i4 (BitVec.ofNat 32 40) :=
  ⟨_, by cil_lookup [], by with_reducible rfl⟩

/-- This instance constructor consumes an int32 array and produces a writable span. -/
private def arrayConstructor : CIL.Extraction.MethodRef :=
  let int := CIL.Extraction.TypeExpr.primitive .int32
  { owner := .apply (CIL.Extraction.spanHead true) int, name := name!".ctor",
    genericArity := 0, hasThis := true, returnType := .void, parameters := [.array int] }

/-- The body constructs an empty view from a null array without a managed constructor link. -/
def arrayConstruction : CIL.Method :=
  { code := [.newobj arrayConstructor], locals := [], returnsValue := true }

cil_instruction_equations arrayConstruction
cil_runtime_models arrayConstruction

/-- The checked stepper uses the constructor's lookup fact to push the view. -/
theorem step_array_constructor (frame : CIL.Safety.Frame) (memory : CIL.Safety.Memory) :
    CIL.Safety.step arrayConstruction (.newobj arrayConstructor) 0 [] frame [.object .null] memory =
      .ok (.next 1 [.bufferSpan ⟨.null, 0, 4, true⟩] frame memory) := by
  cil_checked_step []
#print axioms step_array_constructor

open Lean in
run_meta do
  let info ← getConstInfo ``step_array_constructor
  let some proof := info.value? (allowOpaque := true) | throwError "Missing constructor proof"
  unless proof.getUsedConstants.contains ``CIL.Safety.step_newobj_memory do
    throwError "The stepper did not use the constructor's memory equation"

end Tests.InstructionEquations
