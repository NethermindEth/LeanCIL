import Tests.LoopScaffold
import CIL.StructuralLabels
import Tests.Support

/-! A synthetic extraction: `Root` calls `Step` before two loops and again after them. -/
namespace Tests.StructuralLabels.Extracted

open CIL

def method0Signature : String := "System.UInt32 Labels.Calls::Root(System.UInt32)"
def method1Signature : String := "System.UInt32 Labels.Calls::Step(System.UInt32)"
def method0 : Method :=
  { code := [.ldarg 0, .call (Tests.callee 1) {}, .stloc 0,
      .ldloc 0, .brfalse 6, .br 3,
      .ldloc 0, .brtrue 6,
      .ldarg 0, .call (Tests.callee 1) {}, .ret], links := [(1, .direct 1), (9, .direct 1)],
    locals := [.i32 0], returnsValue := true }
def method1 : Method := { code := [.ldarg 0, .ret], locals := [], returnsValue := true }
def program : Program := [method0, method1]
def signatures : List String := [method0Signature, method1Signature]

end Tests.StructuralLabels.Extracted

namespace Tests.StructuralLabels

open CIL

/-- `n` nops, a one-argument call and a back edge to the call's argument, as one list literal. -/
macro "long_code% " n:num : term => do
  let nops ← (List.range n.getNat).toArray.mapM fun _ => `(Instruction.nop)
  let tail ← #[`(Instruction.ldarg 0), `(Instruction.call (Tests.callee 1)),
      `(Instruction.br $(Lean.quote n.getNat))].mapM id
  `([$(nops ++ tail),*])

bind_method root rootBody := "System.UInt32 Labels.Calls::Root(System.UInt32)"

-- Two loops: an unselected label is an error listing both, never the first.
/--
error: rootBody has 2 loops; select one with [i]:
  [0] head pc 3, back edge from pc 5
  [1] head pc 6, back edge from pc 7
-/
#guard_msgs in
bind_loop loop := rootBody

bind_loop outer := rootBody [0]
bind_loop inner := rootBody [1]

example : outer = 3 ∧ outer.latch = 5 ∧ inner = 6 ∧ inner.latch = 7 := ⟨rfl, rfl, rfl, rfl⟩
example : rootBody.code[inner.latch]? = some (.brtrue inner) := rfl
example := inner.backEdge

/--
error: rootBody has 2 loops; [2] is out of range:
  [0] head pc 3, back edge from pc 5
  [1] head pc 6, back edge from pc 7
-/
#guard_msgs in
bind_loop third := rootBody [2]

-- A forward branch alone is not a loop.
/-- error: Extracted.method1 has no loops: no branch targets the same or an earlier pc -/
#guard_msgs in
bind_loop none := Extracted.method1

-- Two calls to the same method: the site must be selected.
/--
error: rootBody calls
  System.UInt32 Labels.Calls::Step(System.UInt32)
at 2 sites; select one with [i]:
  [0] pc 1
  [1] pc 9
-/
#guard_msgs in
bind_callee step stepBody := "System.UInt32 Labels.Calls::Step(System.UInt32)" from rootBody

bind_callee step stepBody := "System.UInt32 Labels.Calls::Step(System.UInt32)" from rootBody [1]
bind_call before := step from rootBody [0]
bind_call after := step from rootBody [1]

example : rootBody.code[9]? = some (.call (Tests.callee 1)) := step.call
example : before = 1 ∧ after = 9 := ⟨rfl, rfl⟩
example : rootBody.code[before]? = some (.call (Tests.callee 1)) := before.call

/--
error: rootBody calls
  System.UInt32 Labels.Calls::Step(System.UInt32)
at 2 sites; select one with [i]:
  [0] pc 1
  [1] pc 9
-/
#guard_msgs in
bind_call either := step from rootBody

-- `relabel` and `targets` agree, so loop detection sees every branch `cil_embed` maps.
example : (Instruction.switch [3, 0, 7]).targets = [3, 0, 7] ∧
    (Instruction.blt 2).targets = [2] ∧ (Instruction.call (Tests.callee 1)).targets = [] :=
  ⟨rfl, rfl, rfl⟩

-- Extracted bodies run to thousands of ops; labels past the default recursion depth still bind.
def longBody : Method :=
  { code := long_code% 800, links := [(801, .direct 1)], locals := [], returnsValue := false }

bind_callee late lateBody := call 1 from longBody
/-- The call to the late helper. -/
bind_call lateCall := late from longBody
/-- The loop of the long body. -/
bind_loop tail := longBody

example : lateCall = 801 ∧ tail = 800 ∧ tail.latch = 802 ∧ lateBody = stepBody := ⟨rfl, rfl, rfl, rfl⟩
example : longBody.code[lateCall]? = some (.call (Tests.callee 1)) := lateCall.call
example := late.call
example := tail.backEdge

-- A docstring before a binding command documents the bound label.
/-- info: [some "The loop of the long body. ", some "The call to the late helper. "] -/
#guard_msgs in
open Lean in
#eval show MetaM _ from do
  let env ← getEnv
  [``tail, ``lateCall].mapM fun name => liftM (findDocString? env name : IO _)

end Tests.StructuralLabels
