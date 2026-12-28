import Tests.Support
import CIL.Extraction.RuntimeModels
import CIL.Safety.ModelledCalls
import CIL.Safety.LoopScaffold

/-!
# Frames across pool rentals

A method rents a byte array from the shared pool, returns it and then stores and returns a local.
Given the pool operations' results, the loop tactics step the pool calls and carry the frame
across the rent and the return, so the store after the return takes the frame lemmas and the
exit keeps the caller's memory. A second method keeps the rental in a default array local of its
generated entry frame. A third resumes at a linked call that is also a loop head. The rental's
obligation is gone once it is returned.
-/

namespace Tests.PoolFrames

open CIL CIL.Extraction CIL.Safety

/-- The closed reference of a byte pool operation. -/
def method (operation : ArrayPoolOperation) : MethodRef :=
  let signature := operation.signature (.primitive .byte)
  { owner := .apply arrayPoolHead (.primitive .byte)
    name := operation.name
    hasThis := operation != .shared
    genericArity := 0
    returnType := signature.returnType
    parameters := signature.parameters }

/-- `ArrayPool<byte>.Shared.Return(ArrayPool<byte>.Shared.Rent(16)); count = 5; return count;`,
    with the shared pool loaded once for each call. -/
@[cil_code] def pooled : CIL.Method := {
  code := [.call (method .shared) {}, .call (method .shared) {}, .ldc_i4 16,
    .callvirt (method .rent), .ldc_i4 0, .callvirt (method .release), .ldc_i4 5, .stloc 0,
    .ldloc 0, .ret]
  locals := [.i32 0], localKinds := [.word32], returnsValue := true }

cil_instruction_equations pooled
cil_runtime_models pooled

bind_entry pooledEntry (memory : Safety.Memory) (wellFormed : memory.WellFormed) := pooled
  with [] from memory allocating wellFormed

/-- The rent and the return, as the runtime supplies them, carry the frame: the store after the
    return takes the frame lemmas and the exit keeps all of the caller's memory. The return's
    clearing flag is written in its simp-normal form, as the step leaves it. -/
theorem pooled_returns (memory : Safety.Memory) (wellFormed : memory.WellFormed)
    (receiver : ManagedReference) (view : ArrayView) (rented returned : Safety.Memory) :
    ∀ home entered, pooledEntry.Checked memory wellFormed home entered →
      sharedPool entered .unsigned8 = .ok receiver →
      rentArray entered .unsigned8 receiver 16 = .ok (view, rented) →
      returnArray rented .unsigned8 receiver view (0#8 != 0) = .ok returned →
      LoopTerminates [pooled] 0 []
        (fun final values => values = [.scalar (.i32 5)] ∧ Confined [] memory final)
        ⟨0, pooledEntry.frame memory home, [], entered⟩ := by
  intro home entered enter bound rent release
  cil_loop_finish
#print axioms pooled_returns

/-- `var rental = ArrayPool<byte>.Shared.Rent(16); ArrayPool<byte>.Shared.Return(rental);
    count = 5; return count;`, with the rental in an array local. -/
@[cil_code] def pooledLocal : CIL.Method := {
  code := [.call (method .shared) {}, .ldc_i4 16, .callvirt (method .rent), .stloc 0,
    .call (method .shared) {}, .ldloc 0, .ldc_i4 0, .callvirt (method .release), .ldc_i4 5,
    .stloc 1, .ldloc 1, .ret]
  locals := [.nullRef, .i32 0], localKinds := [.array .unsigned8, .word32], returnsValue := true }

cil_instruction_equations pooledLocal
cil_runtime_models pooledLocal

bind_entry pooledLocalEntry (memory : Safety.Memory) (wellFormed : memory.WellFormed) :=
  pooledLocal with [] from memory allocating wellFormed

/-- The rental stored in an array local, as `rentalValid` and `rentalElement` let the store take
    it, and returned from there, as `rentalAt`, `rentalFresh` and `rentalAbove` let the return take
    the frame. -/
theorem pooled_local_returns (memory : Safety.Memory) (wellFormed : memory.WellFormed)
    (receiver : ManagedReference) (view : ArrayView) (rented returned : Safety.Memory) :
    ∀ home entered, pooledLocalEntry.Checked memory wellFormed home entered →
      sharedPool entered .unsigned8 = .ok receiver →
      rentArray entered .unsigned8 receiver 16 = .ok (view, rented) →
      sharedPool rented .unsigned8 = .ok receiver →
      returnArray rented .unsigned8 receiver view (0#8 != 0) = .ok returned →
      LoopTerminates [pooledLocal] 0 []
        (fun final values => values = [.scalar (.i32 5)] ∧ Confined [] memory final)
        ⟨0, pooledLocalEntry.frame memory home, [], entered⟩ := by
  intro home entered enter bound rent boundAfter release
  cil_loop_finish
#print axioms pooled_local_returns

/-- A pool return followed immediately by the method return. -/
@[cil_code] def releaseOnly : CIL.Method := {
  code := [.ldc_i4 0, .callvirt (method .release), .ret]
  locals := [], returnsValue := false }

cil_instruction_equations releaseOnly
cil_runtime_models releaseOnly

bind_entry releaseEntry (memory : Safety.Memory) (wellFormed : memory.WellFormed) := releaseOnly
  with [] from memory allocating wellFormed

/-- A walk stopping at the return hands the next tactic the frame after the release. -/
theorem release_stop (memory : Safety.Memory) (wellFormed : memory.WellFormed)
    (receiver : ManagedReference) (view : ArrayView) (rented returned : Safety.Memory) :
    ∀ entered, releaseEntry.Checked memory wellFormed entered →
      rentArray entered .unsigned8 receiver 16 = .ok (view, rented) →
      returnArray rented .unsigned8 receiver view (0#8 != 0) = .ok returned →
      LoopTerminates [releaseOnly] 0 [] (fun final _ => Confined [] memory final)
        ⟨0, releaseEntry.frame memory, [.array view, .object receiver], rented⟩ := by
  intro entered enter rent release
  cil_loop_advance
  have kept := returnedFrame.wellFormed
  cil_loop_finish
#print axioms release_stop

/-- The private rental is returned immediately before the loop's call to a helper. -/
@[cil_code] def beforeCall : CIL.Method := {
  code := [.call (method .shared) {}, .call (method .shared) {}, .ldc_i4 16,
    .callvirt (method .rent), .ldc_i4 0, .callvirt (method .release),
    .call (Tests.callee 0) {}, .ldc_i4 5, .stloc 0, .ldloc 0, .brfalse 6, .ldloc 0, .ret]
  locals := [.i32 0], localKinds := [.word32], returnsValue := true
  links := [(6, .direct 1)] }

cil_instruction_equations beforeCall
cil_runtime_models beforeCall

/-- The helper returns without writing caller memory. -/
@[cil_code] def helper : CIL.Method := { code := [.ret], locals := [], returnsValue := false }

/-- The loop and the helper it calls at the head. -/
@[cil_code] def program : CIL.Program := [beforeCall, helper]

/-- The helper has an empty footprint. -/
def helperContract : MethodContract Unit Unit where
  args _ := []
  results _ := []
  pre _ _ := True
  footprint _ := []
  post _ _ _ _ := True

/-- The linked method really does satisfy the contract used at the call. -/
theorem helper_holds : helperContract.Holds program 1 := by
  intro _ initial _
  exact MethodContract.Holds.intro initial.enterActivation () ⟨1, rfl⟩
    (Confined.enterActivation _ _) trivial
#print axioms helper_holds

bind_entry callEntry (memory : Safety.Memory) (wellFormed : memory.WellFormed) := beforeCall
  with [] from memory allocating wellFormed

/-- Stopping at the linked call carries the release frame across the helper to the local store. -/
theorem release_at_call (memory : Safety.Memory) (wellFormed : memory.WellFormed)
    (receiver : ManagedReference) (view : ArrayView) (rented returned : Safety.Memory) :
    ∀ home entered, callEntry.Checked memory wellFormed home entered →
      sharedPool entered .unsigned8 = .ok receiver →
      rentArray entered .unsigned8 receiver 16 = .ok (view, rented) →
      returnArray rented .unsigned8 receiver view (0#8 != 0) = .ok returned →
      LoopTerminates program 0 []
        (fun final values => values = [.scalar (.i32 5)] ∧ Confined [] memory final)
        ⟨0, callEntry.frame memory home, [], entered⟩ := by
  intro home entered enter bound rent release
  cil_loop_advance
  show LoopTerminates program 0 [] _ ⟨6, _, [], returned⟩
  cil_loop_call helper_holds ()
  cil_loop_finish
#print axioms release_at_call

/-- The loop header remembers the integer local in its original home. -/
abbrev AtCall (memory : Safety.Memory) (home : Reference) :=
  FrameState [] memory [.word32] W32 (fun _ => [.bytes .word32 home])
    fun value => [some (.i32 value)]

/-- At the back edge's target the evaluation stack is empty. -/
bind_cutpoint header (memory : Safety.Memory) (home : Reference)
    (state : AtCall memory home) :=
  beforeCall at 6 matching (fun op => op matches .call _ _) with callEntry.frame memory home,
    [], state.memory

/-- Resuming at the head needs both the frame and the caller's write authority at the memory
    produced by the release, before stepping the call or storing to the local. -/
theorem release_at_head (memory : Safety.Memory) (wellFormed : memory.WellFormed)
    (buffer : Reference) (formed : form memory buffer = .ok buffer)
    (writable : Writable memory buffer 4 0 1) (receiver : ManagedReference) (view : ArrayView)
    (rented returned : Safety.Memory) :
    ∀ home entered, callEntry.Checked memory wellFormed home entered →
      sharedPool entered .unsigned8 = .ok receiver →
      rentArray entered .unsigned8 receiver 16 = .ok (view, rented) →
      returnArray rented .unsigned8 receiver view (0#8 != 0) = .ok returned →
      LoopTerminates program 0 []
        (fun final values => values = [.scalar (.i32 5)] ∧ Writable final buffer 4 0 1)
        ⟨0, callEntry.frame memory home, [], entered⟩ := by
  intro home entered enter bound rent release
  have resume : ∀ state : AtCall memory home, Writable state.memory buffer 4 0 1 →
      LoopTerminates program 0 []
        (fun final values => values = [.scalar (.i32 5)] ∧ Writable final buffer 4 0 1)
        (header memory home state) := by
    rintro ⟨value, current, frame⟩ owned
    dsimp only at owned
    cil_loop_call helper_holds ()
    cil_loop_finish
  have enteredBuffer := writable.after_below enter.entryMemory.kept (wellFormed.form_bound formed)
  cil_loop_recurse resume 0
  show Writable returned buffer 4 0 1
  assumption
#print axioms release_at_head

/-- A caller-owned rental has no freshness evidence in this frame. -/
theorem release_caller (memory : Safety.Memory) (wellFormed : memory.WellFormed)
    (receiver : ManagedReference) (view : ArrayView) (returned : Safety.Memory)
    (after : Safety.Memory → Prop) :
    ∀ entered, releaseEntry.Checked memory wellFormed entered →
      returnArray entered .unsigned8 receiver view (0#8 != 0) = .ok returned →
      (∀ final, final = leaveFrame (releaseEntry.frame memory) returned → after final) →
      LoopTerminates [releaseOnly] 0 [] (fun final _ => after final)
        ⟨0, releaseEntry.frame memory, [.array view, .object receiver], entered⟩ := by
  intro entered enter release post
  cil_loop_finish
  case postcondition => exact post _ rfl
#print axioms release_caller

/-- Returning the rental leaves the obligations as they were before the rent. -/
theorem pooled_balanced (current rented returned : Safety.Memory) (receiver : ManagedReference)
    (view : ArrayView) (formed : current.WellFormed)
    (rent : rentArray current .unsigned8 receiver 16 = .ok (view, rented))
    (release : returnArray rented .unsigned8 receiver view false = .ok returned) :
    returned.pools.obligations = current.pools.obligations := by
  rw [returnArray_obligations release (rentArray_obligation rent).1, rentArray_obligations rent]
  exact formed.obligations_returned
#print axioms pooled_balanced

end Tests.PoolFrames
