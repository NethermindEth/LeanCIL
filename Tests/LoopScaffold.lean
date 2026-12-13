import CIL.Safety.LoopScaffold
import Tests.Support.SpanMethods
import CIL.Safety.LoopVC
import CIL.Safety.Execution
import CIL.StructuralLabels

/-! Kernel-checked frame and cutpoint generation, including rejected ambiguous scaffolds. -/

namespace Tests.LoopScaffold
open CIL.Safety

/-- A numeric local with a single conditional loop edge. -/
def body : CIL.Method := {
  locals := [.i32 0], localKinds := [.word32], returnsValue := true
  code := [.ldloc 0, .brtrue 0, .ret] }

bind_entry entry := body with [] from Memory.empty
bind_cutpoint header := body matching
  (fun op => match op with | .brtrue _ => true | _ => false) with entry.frame

/-- Generated homes come from checked allocation and the cutpoint follows compiled instructions. -/
theorem generated_state :
    entry.frame.locals = [.bytes .word32 entry.home0] ∧
    (header [] entry.memory).pc = 1 := by exact ⟨rfl, rfl⟩
#print axioms generated_state

/-- error: Cutpoint must match exactly one instruction -/
#guard_msgs in
bind_cutpoint absent := body matching (fun _ => false) with entry.frame

/-- error: Cutpoint must match exactly one instruction -/
#guard_msgs in
bind_cutpoint ambiguous := body matching (fun _ => true) with entry.frame

/-- A parameter home with no matching argument cannot supply a frame witness. -/
def missingArgument : CIL.Method := {
  code := [.ret], locals := [], returnsValue := false, parameterHomes := [(0, .word32)] }

/-- error: Frame entry must reduce to a successful checked allocation -/
#guard_msgs in
bind_entry invalid := missingArgument with [] from Memory.empty

end Tests.LoopScaffold

namespace Tests.RepeatedCutpoints
open CIL.Safety

/-- Both nested loop latches have the same opcode, so instruction shape is ambiguous. -/
def body : CIL.Method := {
  code := [.nop, .ldc_i4 0, .brtrue 1, .ldc_i4 0, .brtrue 0, .ret]
  locals := [], returnsValue := false }

bind_loop outer := body [0]
bind_loop inner := body [1]
bind_cutpoint outerExit (frame : Frame) := body at outer.latch matching
  (fun op => match op with | .brtrue _ => true | _ => false) with frame
bind_cutpoint innerExit (frame : Frame) := body at inner.latch matching
  (fun op => match op with | .brtrue _ => true | _ => false) with frame

/-- Structural labels select distinct checked latches despite identical instruction shapes. -/
theorem distinct_latches : outerExit.pc = 4 ∧ innerExit.pc = 2 := by exact ⟨rfl, rfl⟩
#print axioms distinct_latches

/-- error: Selected cutpoint must exist and match the instruction predicate -/
#guard_msgs in
bind_cutpoint outside (frame : Frame) := body at 99 matching (fun _ => true) with frame

/-- error: Selected cutpoint must exist and match the instruction predicate -/
#guard_msgs in
bind_cutpoint wrongShape (frame : Frame) := body at outer.latch matching
  (fun op => match op with | .ret => true | _ => false) with frame

end Tests.RepeatedCutpoints

namespace Tests.SymbolicLoopScaffold
open CIL.Safety

/-- An addressed parameter has a private numeric home in the entry memory. -/
def addressed : CIL.Method := {
  code := [.ret], locals := [], returnsValue := false, parameterHomes := [(0, .word32)] }

bind_entry parameter (value : CIL.W32) := addressed
  with [.scalar (.i32 value)] from Memory.empty

/-- The generated frame equation holds for every parameter value, not just a sample. -/
theorem parameter_entry (value : CIL.W32) :
    enterFrame addressed [.scalar (.i32 value)] Memory.empty =
      .ok (parameter.frame value, parameter.memory value) := parameter.checked value
#print axioms parameter_entry

end Tests.SymbolicLoopScaffold

namespace Tests.SymbolicStorageEntry
open CIL.Safety

/-- Assigned byref and span parameters keep their typed roots in the frame. -/
def body : CIL.Method := {
  code := [.ret], locals := [], returnsValue := false
  parameterHomes := [(0, .reference), (1, .span 4 true)] }

bind_entry entry (memory : Memory) (reference : ManagedReference) (view : SpanView)
    (wellFormed : memory.WellFormed)
    (valid : ValuesValid memory [.reference reference, .bufferSpan view])
    (fits : FrameSetupFits body [.reference reference, .bufferSpan view]) := body
  with [.reference reference, .bufferSpan view] from memory
  using (enterFrame_isSome body _ memory wellFormed valid fits)

/-- Symbolic caller storage remains subject to its validity and frame-shape premises. -/
theorem checked (memory : Memory) (reference : ManagedReference) (view : SpanView)
    (wellFormed : memory.WellFormed)
    (valid : ValuesValid memory [.reference reference, .bufferSpan view])
    (fits : FrameSetupFits body [.reference reference, .bufferSpan view]) :
    enterFrame body [.reference reference, .bufferSpan view] memory =
      .ok (entry.frame memory reference view wellFormed valid fits,
        entry.memory memory reference view wellFormed valid fits) :=
  entry.checked memory reference view wellFormed valid fits
#print axioms checked

end Tests.SymbolicStorageEntry

namespace Tests.ReferenceParameterHome
open CIL.Safety

/-- An addressed byref parameter ahead of an addressed scalar parameter, as a method that passes
    one of its `ref` parameters on by address. -/
def body : CIL.Method := {
  code := [.ret], locals := [], returnsValue := false
  parameterHomes := [(0, .reference), (1, .word32)] }

/-- A null byref argument's root reduces first, so the scalar home after it allocates in
    symbolic memory with no `simplifying` facts. -/
bind_entry entry (memory : Memory) (value : CIL.W32) (wellFormed : memory.WellFormed) := body
  with [.reference .null, .scalar (.i32 value)] from memory allocating wellFormed

/-- The entered frame keeps the null root ahead of the scalar's home. -/
theorem null_root_then_home (memory : Memory) (value : CIL.W32) (wellFormed : memory.WellFormed) :
    ∃ home entered, enterFrame body [.reference .null, .scalar (.i32 value)] memory =
      .ok (entry.frame memory home, entered) := by
  obtain ⟨home, entered, enter⟩ := entry.checked memory value wellFormed
  exact ⟨home, entered, enter.setup⟩
#print axioms null_root_then_home

/-- A byref parameter after an allocating local and ahead of a numeric home: its argument is
    stored in the memory after the local's home, where the caller's `formed` fact is transported. -/
def afterLocal : CIL.Method := {
  code := [.ret], locals := [.i64 7], returnsValue := false
  localKinds := [.word64], parameterHomes := [(0, .reference), (1, .word32)] }

bind_entry afterLocalEntry (memory : Memory) (r : Reference) (wellFormed : memory.WellFormed)
    (formed : form memory r = .ok r) := afterLocal
  with [.reference (.address r), .scalar (.i32 9)] from memory allocating wellFormed
  simplifying [formed]

/-- The frame holds the local's home, the formed root and the numeric home, in that order. -/
theorem formed_root_after_local (memory : Memory) (r : Reference)
    (wellFormed : memory.WellFormed) (formed : form memory r = .ok r) :
    ∃ first second entered,
      enterFrame afterLocal [.reference (.address r), .scalar (.i32 9)] memory =
        .ok (afterLocalEntry.frame memory r first second, entered) ∧
      (afterLocalEntry.frame memory r first second).locals =
        [.bytes .word64 first, .root (some (.address r)), .bytes .word32 second] := by
  obtain ⟨first, second, entered, enter⟩ :=
    afterLocalEntry.checked memory r wellFormed formed
  exact ⟨first, second, entered, enter.setup, rfl⟩
#print axioms formed_root_after_local

end Tests.ReferenceParameterHome

namespace Tests.TypedHomeFacts
open CIL.Safety

/-- Typed root and span homes require a value before they can be loaded. -/
def body : CIL.Method := {
  code := [.ret], locals := [.unmodeled, .unmodeled], returnsValue := false
  localKinds := [.reference, .span 4 false] }

bind_entry entry := body with [] from Memory.empty

/-- The generated slot aliases expose the exact uninitialized storage from frame entry. -/
theorem initial_slots : entry.slot0 = .root none ∧ entry.slot1 = .span 4 false none :=
  ⟨rfl, rfl⟩
#print axioms initial_slots

/-- Generated span store facts accept a replacement only with its validity and exact mode. -/
theorem replacement (memory : Memory) (view : SpanView)
    (valid : view.validate memory = .ok ()) (width : view.width = 4)
    (readOnly : view.writable = false) :
    storeLocal memory entry.slot1 (.bufferSpan view) =
      .ok (.span 4 false (some view), memory) ∧
    loadLocal memory (.span 4 false (some view)) = .ok (.bufferSpan view) :=
  ⟨entry.store1 memory none view valid width readOnly, entry.load1 memory view valid width readOnly⟩
#print axioms replacement

/-- Generated root facts reuse formation checks and preserve the stored reference. -/
theorem root_replacement (memory : Memory) (reference : ManagedReference)
    (formed : formValue memory reference = .ok (.reference reference)) :
    storeLocal memory entry.slot0 (.reference reference) =
      .ok (.root (some reference), memory) ∧
    loadLocal memory (.root (some reference)) = .ok (.reference reference) :=
  ⟨entry.store0 memory none reference formed, entry.load0 memory reference formed⟩
#print axioms root_replacement

/-- Home facts do not initialize empty slots or permit a different width or capability. -/
theorem rejected_homes :
    loadLocal Memory.empty entry.slot1 = .error .invalidState ∧
    storeLocal Memory.empty entry.slot1 (.bufferSpan ⟨.null, 0, 8, false⟩) =
      .error .invalidState ∧
    storeLocal Memory.empty entry.slot1 (.bufferSpan ⟨.null, 0, 4, true⟩) =
      .error .invalidState := ⟨rfl, rfl, rfl⟩
#print axioms rejected_homes

end Tests.TypedHomeFacts

namespace Tests.ObjectHomeFacts
open CIL.Safety

/-- An object local starts null and is replaced at each store, as a list walk moves its node. -/
def body : CIL.Method := {
  code := [.ret], locals := [.nullRef], returnsValue := false, localKinds := [.object] }

bind_entry entry := body with [] from Memory.empty

/-- The generated object facts load null from entry and store only a reference that forms,
    keeping memory: a walk's slot changes while the caller's memory does not. -/
theorem object_replacement (memory : Memory) (reference : ManagedReference)
    (formed : formObject memory reference = .ok (.object reference)) :
    entry.slot0 = .object (some .null) ∧
    loadLocal memory entry.slot0 = .ok (.object .null) ∧
    storeLocal memory entry.slot0 (.object reference) =
      .ok (.object (some reference), memory) ∧
    loadLocal memory (.object (some reference)) = .ok (.object reference) :=
  ⟨rfl, entry.load0 memory .null rfl, entry.store0 memory (some .null) reference formed,
    entry.load0 memory reference formed⟩
#print axioms object_replacement

/-- A store of an object that does not form, such as one in an expired allocation, fails. -/
theorem dangling_rejected (memory : Memory) (reference : ManagedReference) (fault : ExecutionFault)
    (dangling : formObject memory reference = .error fault) :
    storeLocal memory entry.slot0 (.object reference) = .error fault := by
  simp [storeLocal, Value.hasUnspecified, dangling, Bind.bind, Except.bind]
#print axioms dangling_rejected

end Tests.ObjectHomeFacts

namespace Tests.SymbolicHomeKinds
open CIL.Safety

/-- A span local's storage kind can depend on explicit proof parameters. -/
def body (width : Nat) (writable : Bool) : CIL.Method := {
  code := [.ret], locals := [.unmodeled], returnsValue := false
  localKinds := [.span width writable] }

bind_entry entry (width : Nat) (writable : Bool) (bounded : 0 < width ∧ width < 2^64) :=
  (body width writable) with [] from Memory.empty simplifying [body, bounded]

/-- Parameterized home facts retain their storage-kind binders and replacement checks. -/
theorem generated (width : Nat) (writable : Bool) (bounded : 0 < width ∧ width < 2^64)
    (memory : Memory) (view : SpanView) (valid : view.validate memory = .ok ())
    (sameWidth : view.width = width) (sameMode : view.writable = writable) :
    entry.slot0 width writable bounded = .span width writable none ∧
    loadLocal memory (.span width writable (some view)) = .ok (.bufferSpan view) ∧
    storeLocal memory (entry.slot0 width writable bounded) (.bufferSpan view) =
      .ok (.span width writable (some view), memory) :=
  ⟨rfl, entry.load0 width writable bounded memory view valid sameWidth sameMode,
    entry.store0 width writable bounded memory none view valid sameWidth sameMode⟩
#print axioms generated

end Tests.SymbolicHomeKinds

namespace Tests.AllocatingEntry
open CIL.Safety

/-- Two numeric locals allocate homes in symbolic memory before an assigned span parameter. -/
def body : CIL.Method := {
  code := [.ret], locals := [.i64 7, .i32 5], returnsValue := false
  localKinds := [.word64, .word32], parameterHomes := [(0, .span 4 false)] }

bind_entry entry (memory : Memory) (view : SpanView) (wellFormed : memory.WellFormed)
    (valid : view.validate memory = .ok ()) (width : view.width = 4)
    (readOnly : view.writable = false) := body
  with [.bufferSpan view] from memory allocating wellFormed
  simplifying [valid, width, readOnly]

/-- The frame names both homes, and the span parameter's validity carries past their
    allocation; each home keeps its initializer and authority in the entered memory. -/
theorem homes (memory : Memory) (view : SpanView) (wellFormed : memory.WellFormed)
    (valid : view.validate memory = .ok ()) (width : view.width = 4)
    (readOnly : view.writable = false) :
    ∃ first second entered,
      enterFrame body [.bufferSpan view] memory = .ok (entry.frame memory view first second,
        entered) ∧
      (entry.frame memory view first second).locals =
        [.bytes .word64 first, .bytes .word32 second, .span 4 false (some view)] ∧
      read entered first 8 1 = .ok (numberBytes 7 8) ∧
      read entered second 4 1 = .ok (numberBytes 5 4) ∧
      memory.nextIdentity ≤ first.allocation ∧ second.allocation < entered.nextIdentity ∧
      MemoryBelow memory.nextIdentity memory entered ∧ entered.WellFormed := by
  obtain ⟨first, second, entered, enter⟩ :=
    entry.checked memory view wellFormed valid width readOnly
  exact ⟨first, second, entered, enter.setup, rfl, enter.numeric0.loaded, enter.numeric1.loaded,
    enter.numeric0.fresh, enter.numeric1.bounded, enter.entryMemory.kept,
    enter.entryMemory.wellFormed⟩
#print axioms homes

/-- An uninitialized numeric local allocates without a checked initializer. -/
def unmodeled : CIL.Method := {
  code := [.ret], locals := [.unmodeled], returnsValue := false, localKinds := [.word32] }

bind_entry unknownEntry (memory : Memory) (wellFormed : memory.WellFormed) := unmodeled
  with [] from memory allocating wellFormed

/-- An unknown home has checked write authority without claiming initialized bytes. -/
theorem unknown_storage (memory : Memory) (wellFormed : memory.WellFormed) :
    ∃ home entered, enterFrame unmodeled [] memory =
      .ok (unknownEntry.frame memory home, entered) ∧ access entered home 4 1 true = .ok () := by
  obtain ⟨home, entered, setup⟩ := unknownEntry.checked memory wellFormed
  exact ⟨home, entered, setup.setup, setup.storage0.writable⟩

#print axioms unknown_storage

/-- A span parameter whose home precedes a numeric one, as in `(ReadOnlySpan<byte>, ulong)`:
    the span is stored in the memory after the local's home, before the numeric home exists. -/
def spanFirst : CIL.Method := {
  code := [.ret], locals := [.i64 7], returnsValue := false
  localKinds := [.word64], parameterHomes := [(0, .span 4 false), (1, .word64)] }

bind_entry spanFirstEntry (memory : Memory) (view : SpanView) (wellFormed : memory.WellFormed)
    (valid : view.validate memory = .ok ()) (width : view.width = 4)
    (readOnly : view.writable = false) := spanFirst
  with [.bufferSpan view, .scalar (.i64 9)] from memory allocating wellFormed
  simplifying [valid, width, readOnly]

/-- The frame orders the local, the span and the numeric parameter home as `enterFrame` does,
    and the numeric home holds its argument. -/
theorem span_first_homes (memory : Memory) (view : SpanView) (wellFormed : memory.WellFormed)
    (valid : view.validate memory = .ok ()) (width : view.width = 4)
    (readOnly : view.writable = false) :
    ∃ first second entered,
      enterFrame spanFirst [.bufferSpan view, .scalar (.i64 9)] memory =
        .ok (spanFirstEntry.frame memory view first second, entered) ∧
      (spanFirstEntry.frame memory view first second).locals =
        [.bytes .word64 first, .span 4 false (some view), .bytes .word64 second] ∧
      read entered second 8 1 = .ok (numberBytes 9 8) ∧ entered.WellFormed := by
  obtain ⟨first, second, entered, enter⟩ :=
    spanFirstEntry.checked memory view wellFormed valid width readOnly
  exact ⟨first, second, entered, enter.setup, rfl, enter.numeric2.loaded,
    enter.entryMemory.wellFormed⟩
#print axioms span_first_homes

end Tests.AllocatingEntry

namespace Tests.LoopVC
open CIL.Safety

/-- `while (remaining != 0) remaining--; return remaining;` with `remaining` in a frame home. -/
@[cil_code] def countdown : CIL.Method := {
  locals := [.i32 0], localKinds := [.word32], returnsValue := true
  code := [.ldarg 0, .stloc 0, .ldloc 0, .brtrue 6, .ldloc 0, .ret, .ldloc 0, .ldc_i4 1,
    .sub, .stloc 0, .br 2] }

/-- The program holding only `countdown`. -/
@[cil_code] def program : CIL.Program := [countdown]

bind_entry entry (memory : Memory) (input : CIL.W32) (wellFormed : memory.WellFormed) :=
  countdown with [.scalar (.i32 input)] from memory allocating wellFormed

/-- The remaining count, held in the frame home, with the frame facts of the current memory. -/
abbrev State (memory : Memory) (home : Reference) :=
  FrameState [] memory [.word32] CIL.W32 (fun _ => [.bytes .word32 home])
    fun remaining => [some (.i32 remaining)]

-- The guard sees the remaining count.
bind_cutpoint header (memory : Memory) (home : Reference) (state : State memory home) :=
  countdown at 3 matching (fun op => match op with | .brtrue _ => true | _ => false)
  with (entry.frame memory home), [.scalar (.i32 state.values)], state.memory

/-- The store and exit rules carry the frame part of the state, and the loop tactics read the
    home's load and the frame exit from it, so the proof states only its measure and branch;
    every input terminates with zero and keeps the caller's memory. -/
theorem countdown_returns_zero (memory : Memory) (input : CIL.W32)
    (wellFormed : memory.WellFormed) :
    ∃ fuel final, invoke program fuel 0 [.scalar (.i32 input)] memory =
      .ok (final, [.scalar (.i32 0)]) ∧ MemoryBelow memory.nextIdentity memory final := by
  obtain ⟨home, entered, enter⟩ := entry.checked memory input wellFormed
  obtain ⟨started, stored, frame, -⟩ := (enter.frame []).store 0 (.i32 input) rfl
  refine invoke_loop_results (by rfl) (by rfl) enter.setup (header memory home) (fun _ => True)
    (·.values.toNat) ⟨input, started, frame⟩
    (by cil_loop_steps) trivial ?_
  rintro ⟨remaining, current, frame⟩ -
  by_cases zero : remaining = 0
  · subst zero
    left
    cil_loop_finish
  · obtain ⟨updated, stored, nextFrame, -⟩ := frame.store 0 (.i32 (remaining - 1)) rfl
    cil_loop_continue ⟨remaining - 1, updated, nextFrame⟩ [zero]
    · trivial
    · have positive : remaining.toNat ≠ 0 := fun same => zero (BitVec.eq_of_toNat_eq same)
      have one : (1 : CIL.W32).toNat = 1 := rfl
      show (remaining - 1).toNat < remaining.toNat
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
#print axioms countdown_returns_zero

/-- error: Tactic `decide` proved that the proposition
  0 < 0
is false -/
#guard_msgs (error) in
/-- A measure that does not decrease leaves a false decrease obligation once the checked path
    and the preservation goal have closed. -/
theorem constant_measure (memory : Memory) (input : CIL.W32) (wellFormed : memory.WellFormed) :
    ∃ fuel final, invoke program fuel 0 [.scalar (.i32 input)] memory =
      .ok (final, [.scalar (.i32 0)]) ∧ MemoryBelow memory.nextIdentity memory final := by
  obtain ⟨home, entered, enter⟩ := entry.checked memory input wellFormed
  obtain ⟨started, stored, frame, -⟩ := (enter.frame []).store 0 (.i32 input) rfl
  refine invoke_loop_results (by rfl) (by rfl) enter.setup (header memory home) (fun _ => True)
    (fun _ => 0) ⟨input, started, frame⟩
    (by cil_loop_steps) trivial ?_
  rintro ⟨remaining, current, frame⟩ -
  by_cases zero : remaining = 0
  · subst zero
    left
    cil_loop_finish
  · obtain ⟨updated, stored, nextFrame, -⟩ := frame.store 0 (.i32 (remaining - 1)) rfl
    cil_loop_continue ⟨remaining - 1, updated, nextFrame⟩ [zero]
    · trivial
    · decide

/-- error: Tactic `decide` proved that the proposition
  2 - 1 = 2
is false -/
#guard_msgs (error) in
/-- An invariant that holds at entry but is not preserved fails exactly at its preservation
    obligation: from two, the next count is one. -/
theorem stale_invariant (memory : Memory) (wellFormed : memory.WellFormed) :
    ∃ fuel final, invoke program fuel 0 [.scalar (.i32 2)] memory =
      .ok (final, [.scalar (.i32 0)]) ∧ MemoryBelow memory.nextIdentity memory final := by
  obtain ⟨home, entered, enter⟩ := entry.checked memory 2 wellFormed
  obtain ⟨started, stored, frame, -⟩ := (enter.frame []).store 0 (.i32 2) rfl
  refine invoke_loop_results (by rfl) (by rfl) enter.setup (header memory home)
    (fun state => state.values = 2) (·.values.toNat) ⟨2, started, frame⟩
    (by cil_loop_steps) rfl ?_
  rintro ⟨remaining, current, frame⟩ (invariant : remaining = 2)
  subst invariant
  obtain ⟨updated, stored, nextFrame, -⟩ := frame.store 0 (.i32 (2 - 1)) rfl
  cil_loop_continue ⟨2 - 1, updated, nextFrame⟩
  · show (2 - 1 : CIL.W32) = 2
    decide
  · show (2 - 1 : CIL.W32).toNat < (2 : CIL.W32).toNat
    decide

end Tests.LoopVC

namespace Tests.LoopFacts
open CIL.Safety

/-- `ulong total = 0; while (span.Length != 0) { total += span[0]; span = span.Slice(1); }
    return total;` over a readonly span, with `total` in a frame home. -/
@[cil_code] def sum : CIL.Method := {
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  parameterHomes := [(0, .span 8 false)]
  code := [.ldc_i4 0, .conv_i8, .stloc 0, .br 15, .ldloc 0, .ldarg 0, .ldc_i4 0,
    .call (SpanMethods.item SpanMethods.uint64), .ldind .i8, .add, .stloc 0, .ldarg 0, .ldc_i4 1,
    .call (SpanMethods.slice SpanMethods.uint64 false), .starg 0, .ldarg 0, .call (SpanMethods.length SpanMethods.uint64), .brtrue 4,
    .ldloc 0, .ret] }

cil_runtime_models sum

/-- The program holding only `sum`. -/
@[cil_code] def program : CIL.Program := [sum]

bind_entry entry (memory : Memory) (view : SpanView) (wellFormed : memory.WellFormed)
    (valid : view.validate memory = .ok ()) (width : view.width = 8)
    (readOnly : view.writable = false) := sum
  with [.bufferSpan view] from memory allocating wellFormed
  simplifying [valid, width, readOnly]

/-- The unconsumed suffix, checked in caller memory, and the consumed total in the frame home,
    with the frame facts of the current memory. -/
abbrev State (memory : Memory) (home : Reference) :=
  FrameState [] memory [.word64, .span 8 false] (SpanSuffix memory 8 false × CIL.W64)
    (fun state => [.bytes .word64 home, .span 8 false (some state.1.view)])
    fun state => [some (.i64 state.2), none]

-- The guard sees the remaining length.
bind_cutpoint header (memory : Memory) (home : Reference) (state : State memory home) :=
  sum at 17 matching (· matches .brtrue _)
  with entry.frame memory state.values.1.view home,
    [.scalar (.i32 (BitVec.ofNat 32 state.values.1.view.length))], state.memory

/-- Every step, exit and frame fact comes from the context: the span checks in frame memory
    follow from the caller-memory `CheckedSpan`, `LoopFrame` and well-formedness, the element
    load is normalised at its literal width, and the exit keeps the caller's memory. -/
theorem sum_returns (memory : Memory) (view : SpanView) (values : List CIL.W64)
    (wellFormed : memory.WellFormed) (span : CheckedSpan memory view 8 false values) :
    ∃ fuel final, invoke program fuel 0 [.bufferSpan view] memory =
      .ok (final, [.scalar (.i64 values.sum)]) ∧ MemoryBelow memory.nextIdentity memory final := by
  obtain ⟨home, entered, enter⟩ :=
    entry.checked memory view wellFormed span.valid span.elementWidth span.mode
  obtain ⟨started, stored, frame, -⟩ := (enter.frame []).store 0 (.i64 0) rfl
  refine invoke_loop_results (by rfl) (by simp [cil_checked, span.valid]) enter.setup
    (header memory home) (fun state => state.values.2 + state.values.1.values.sum = values.sum)
    (·.values.1.values.length) ⟨(⟨view, values, span⟩, 0), started, frame⟩
    (by cil_loop_steps) (by simp) ?_
  rintro ⟨⟨⟨view, remaining, span⟩, total⟩, current, frame⟩ invariant
  cases remaining with
  | nil => exact .inl (by cil_loop_finish [invariant.symm])
  | cons value remaining =>
    obtain ⟨item, -, found, element⟩ := (span.within wellFormed frame).head (by decide)
    obtain ⟨updated, stored, nextFrame, -⟩ := frame.store 0 (.i64 (total + value)) rfl
    obtain ⟨sliced, slicedOK, next, -⟩ := span.tail_below wellFormed nextFrame.kept
    cil_loop_continue ⟨(⟨sliced, remaining, next⟩, total + value), updated,
      nextFrame.set_local 1 (.span 8 false (some sliced))⟩
    · simpa [BitVec.add_assoc] using invariant
    · simp
#print axioms sum_returns

/-- error: Type mismatch
  zero
has type
  total = 0
but is expected to have type
  total + value = 0 -/
#guard_msgs (error) in
/-- The gathered facts do not discharge preservation: with a total claimed to stay zero,
    the path and exit close and the false goal `total + value = 0` remains. -/
theorem zero_total (memory : Memory) (view : SpanView) (values : List CIL.W64)
    (wellFormed : memory.WellFormed) (span : CheckedSpan memory view 8 false values) :
    ∃ fuel final, invoke program fuel 0 [.bufferSpan view] memory =
      .ok (final, [.scalar (.i64 values.sum)]) ∧ MemoryBelow memory.nextIdentity memory final := by
  obtain ⟨home, entered, enter⟩ :=
    entry.checked memory view wellFormed span.valid span.elementWidth span.mode
  obtain ⟨started, stored, frame, -⟩ := (enter.frame []).store 0 (.i64 0) rfl
  refine invoke_loop_results (by rfl) (by simp [cil_checked, span.valid]) enter.setup
    (header memory home)
    (fun state => state.values.2 + state.values.1.values.sum = values.sum ∧ state.values.2 = 0)
    (·.values.1.values.length) ⟨(⟨view, values, span⟩, 0), started, frame⟩
    (by cil_loop_steps) ⟨by simp, rfl⟩ ?_
  rintro ⟨⟨⟨view, remaining, span⟩, total⟩, current, frame⟩
    ⟨invariant, (zero : total = 0)⟩
  cases remaining with
  | nil => exact .inl (by cil_loop_finish [invariant.symm])
  | cons value remaining =>
    obtain ⟨item, -, found, element⟩ := (span.within wellFormed frame).head (by decide)
    obtain ⟨updated, stored, nextFrame, -⟩ := frame.store 0 (.i64 (total + value)) rfl
    obtain ⟨sliced, slicedOK, next, -⟩ := span.tail_below wellFormed nextFrame.kept
    cil_loop_continue ⟨(⟨sliced, remaining, next⟩, total + value), updated,
      nextFrame.set_local 1 (.span 8 false (some sliced))⟩
    · refine ⟨by simpa [BitVec.add_assoc] using invariant, ?_⟩
      show total + value = 0
      exact zero
    · simp

/-- error: Tactic `decide` proved that the proposition
  0 < 0
is false -/
#guard_msgs (error) in
/-- A constant measure leaves a false decrease goal once the gathered facts close the path
    and the exit. -/
theorem constant_measure (memory : Memory) (view : SpanView) (values : List CIL.W64)
    (wellFormed : memory.WellFormed) (span : CheckedSpan memory view 8 false values) :
    ∃ fuel final, invoke program fuel 0 [.bufferSpan view] memory =
      .ok (final, [.scalar (.i64 values.sum)]) ∧ MemoryBelow memory.nextIdentity memory final := by
  obtain ⟨home, entered, enter⟩ :=
    entry.checked memory view wellFormed span.valid span.elementWidth span.mode
  obtain ⟨started, stored, frame, -⟩ := (enter.frame []).store 0 (.i64 0) rfl
  refine invoke_loop_results (by rfl) (by simp [cil_checked, span.valid]) enter.setup
    (header memory home) (fun state => state.values.2 + state.values.1.values.sum = values.sum)
    (fun _ => 0) ⟨(⟨view, values, span⟩, 0), started, frame⟩
    (by cil_loop_steps) (by simp) ?_
  rintro ⟨⟨⟨view, remaining, span⟩, total⟩, current, frame⟩ invariant
  cases remaining with
  | nil => exact .inl (by cil_loop_finish [invariant.symm])
  | cons value remaining =>
    obtain ⟨item, -, found, element⟩ := (span.within wellFormed frame).head (by decide)
    obtain ⟨updated, stored, nextFrame, -⟩ := frame.store 0 (.i64 (total + value)) rfl
    obtain ⟨sliced, slicedOK, next, -⟩ := span.tail_below wellFormed nextFrame.kept
    cil_loop_continue ⟨(⟨sliced, remaining, next⟩, total + value), updated,
      nextFrame.set_local 1 (.span 8 false (some sliced))⟩
    · simpa [BitVec.add_assoc] using invariant
    · decide

/-- `sum` as the extractor emits it: `span[0]`, `span.Slice(1)` and `span.Length` take the span
    parameter's address with `ldarga`, which pushes the view its home holds. -/
@[cil_code] def sumByAddress : CIL.Method := {
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  parameterHomes := [(0, .span 8 false)]
  code := [.ldc_i4 0, .conv_i8, .stloc 0, .br 15, .ldloc 0, .ldarga 0, .ldc_i4 0,
    .call (SpanMethods.item SpanMethods.uint64), .ldind .i8, .add, .stloc 0, .ldarga 0, .ldc_i4 1,
    .call (SpanMethods.slice SpanMethods.uint64 false), .starg 0, .ldarga 0, .call (SpanMethods.length SpanMethods.uint64), .brtrue 4,
    .ldloc 0, .ret] }

cil_runtime_models sumByAddress

/-- The program holding only `sumByAddress`. -/
@[cil_code] def addressProgram : CIL.Program := [sumByAddress]

bind_entry addressEntry (memory : Memory) (view : SpanView) (wellFormed : memory.WellFormed)
    (valid : view.validate memory = .ok ()) (width : view.width = 8)
    (readOnly : view.writable = false) := sumByAddress
  with [.bufferSpan view] from memory allocating wellFormed
  simplifying [valid, width, readOnly]

-- The guard sees the remaining length.
bind_cutpoint addressHeader (memory : Memory) (home : Reference) (state : State memory home) :=
  sumByAddress at 17 matching (· matches .brtrue _)
  with addressEntry.frame memory state.values.1.view home,
    [.scalar (.i32 (BitVec.ofNat 32 state.values.1.view.length))], state.memory

/-- Taking the span home's address checks the view it holds, so the loop tactics give that step
    the span's facts, including those of a slice an earlier iteration stored. -/
theorem sum_by_address_returns (memory : Memory) (view : SpanView) (values : List CIL.W64)
    (wellFormed : memory.WellFormed) (span : CheckedSpan memory view 8 false values) :
    ∃ fuel final, invoke addressProgram fuel 0 [.bufferSpan view] memory =
      .ok (final, [.scalar (.i64 values.sum)]) ∧ MemoryBelow memory.nextIdentity memory final := by
  obtain ⟨home, entered, enter⟩ :=
    addressEntry.checked memory view wellFormed span.valid span.elementWidth span.mode
  obtain ⟨started, stored, frame, -⟩ := (enter.frame []).store 0 (.i64 0) rfl
  refine invoke_loop_results (by rfl) (by simp [cil_checked, span.valid]) enter.setup
    (addressHeader memory home)
    (fun state => state.values.2 + state.values.1.values.sum = values.sum)
    (·.values.1.values.length) ⟨(⟨view, values, span⟩, 0), started, frame⟩
    (by cil_loop_steps) (by simp) ?_
  rintro ⟨⟨⟨view, remaining, span⟩, total⟩, current, frame⟩ invariant
  cases remaining with
  | nil => exact .inl (by cil_loop_finish [invariant.symm])
  | cons value remaining =>
    obtain ⟨item, -, found, element⟩ := (span.within wellFormed frame).head (by decide)
    obtain ⟨updated, stored, nextFrame, -⟩ := frame.store 0 (.i64 (total + value)) rfl
    obtain ⟨sliced, slicedOK, next, -⟩ := span.tail_below wellFormed nextFrame.kept
    cil_loop_continue ⟨(⟨sliced, remaining, next⟩, total + value), updated,
      nextFrame.set_local 1 (.span 8 false (some sliced))⟩
    · simpa [BitVec.add_assoc] using invariant
    · simp
#print axioms sum_by_address_returns

/-- `return span.Length;` read straight from the argument, with no parameter home. -/
@[cil_code] def length : CIL.Method :=
  { locals := [], returnsValue := true, code := [.ldarg 0, .call (SpanMethods.length SpanMethods.uint64), .ret] }

cil_runtime_models length

/-- The program holding only `length`. -/
@[cil_code] def lengthProgram : CIL.Program := [length]

/-- A span that only the method arguments hold keeps its checks, since the program reads an
    argument: `spanLength` needs `valid`, which only rewriting can apply, though neither the
    state nor the postcondition mentions `view`. -/
theorem argument_length (memory : Memory) (view : SpanView) (frame : Frame)
    (valid : ∀ memory, view.validate memory = .ok ()) :
    LoopTerminates lengthProgram 0 [.bufferSpan view]
      (fun _ results => results.length = 1) ⟨0, frame, [], memory⟩ := by
  cil_loop_finish
#print axioms argument_length

end Tests.LoopFacts
