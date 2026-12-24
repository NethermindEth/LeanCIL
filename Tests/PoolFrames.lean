import Tests.Support
import CIL.Extraction.RuntimeModels
import CIL.Safety.ModelledCalls
import CIL.Safety.LoopScaffold

/-!
# Frames across pool rentals

A method rents a byte array from the shared pool, returns it and then stores and returns a local.
Given the pool operations' results, the loop tactics step the pool calls and carry the frame
across the rent and the return, so the store after the return takes the frame lemmas and the
exit keeps the caller's memory. The rental's obligation is gone once it is returned.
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
