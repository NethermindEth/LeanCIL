import Tests.SpanFieldSteps
import Tests.PoolFrames
import CIL.Safety.LoopScaffold

/-!
# Struct homes with span fields

A method keeps a `ref struct Holder { ReadOnlySpan<byte> Buffer; int Tag; }` in a local.
`bind_entry` enters it zeroed, as `InitLocals` leaves it.
Its `struct0` evidence offsets to `Buffer` and accepts the argument's view there.
It also grants access to `Tag`.
With those facts the loop tactics walk a method that assigns the argument to `Buffer`.
The method loads the field back, and the walk carries the frame across the assignment.
So the exit keeps the caller's memory.
A second method keeps int locals around the struct, and its `apart1` evidence separates them.
Its stores after the assignment take the frame carried across it.
A call confined to its struct home keeps its frame too.
An unknown `Holder` local enters too, without zeroed bytes.
-/

namespace Tests.StructHomes

open CIL CIL.Extraction CIL.Safety
open Tests.SpanFieldSteps (environment buffer)

/-- The span field of `Holder`: a read-only byte span at offset 0. -/
abbrev bufferField : SpanField := ⟨0, 1, false⟩

/-- `Holder holder = default; holder.Buffer = argument; _ = holder.Buffer;` -/
@[cil_code] def roundTrip : Method := {
  code := [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0, .ldfld buffer, .pop, .ret],
  environment, returnsValue := false, locals := [.aggregate (List.replicate 24 0)],
  localKinds := [.structWithSpans 24 [bufferField]] }

bind_entry roundTripEntry (memory : Safety.Memory) (view : SpanView)
    (wellFormed : memory.WellFormed) := roundTrip
  with [.bufferSpan view] from memory allocating wellFormed

/-- The zeroed home holds zero in `Tag`, and `Tag` is writable. -/
theorem tag_zeroed (memory : Safety.Memory) (view : SpanView) (wellFormed : memory.WellFormed) :
    ∀ home entered, roundTripEntry.Checked memory view wellFormed home entered →
      entered.cells home.allocation 16 = ⟨0, true⟩ ∧
        access entered (home.element 1 16) 4 1 true = .ok () := by
  intro home entered enter
  refine ⟨?_, enter.struct0.access (by decide) (by decide)⟩
  rw [enter.struct0.zeroed rfl 16 (by decide)]
  rfl
#print axioms tag_zeroed

/-- The argument's view, assigned to `Buffer` and loaded back, keeps the caller's memory.
    The field accepts the view once `spanFieldLifetime` shows it outlives the home.
    The walk carries the frame across the assignment, as `struct0` places the field in the frame.
-/
theorem round_trip_returns (memory : Safety.Memory) (view : SpanView)
    (wellFormed : memory.WellFormed) (width : view.width = 1) (readOnly : view.writable = false) :
    ∀ home entered, roundTripEntry.Checked memory view wellFormed home entered →
      spanFieldLifetime (structAllocation memory.nextIdentity 24 [bufferField]) entered view =
        .ok () →
      LoopTerminates [roundTrip] 0 [.bufferSpan view]
        (fun final values => values = [] ∧ Confined [] memory final)
        ⟨0, roundTripEntry.frame memory home, [], entered⟩ := by
  intro home entered enter lifetime
  have located := enter.struct0.add (offset := 0) (by decide)
  simp only [Reference.element_zero] at located
  have assigned := enter.struct0.assignable (field := bufferField) (by simp) (by decide)
    (by decide) (by decide) (by decide) width readOnly lifetime
  simp only [Reference.element_zero] at assigned
  have stored : storeSpanField entered home view = .ok (spanFieldWrite entered home view) := by
    simp only [storeSpanField, assigned, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have reloaded := storeSpanField_load stored
  have relocated : add (spanFieldWrite entered home view) home 1 (BitVec.ofNat 64 0) =
      .ok home := (add_congr (before := entered) rfl).trans located
  have argument := spanFieldLifetime_validate lifetime
  cil_loop_finish [argument, located, stored, reloaded, relocated, width, readOnly]
#print axioms round_trip_returns

/-- A rent may use the memory left by a span assignment before a walk asks for either frame. -/
theorem field_then_pool (memory : Safety.Memory) (view : SpanView)
    (wellFormed : memory.WellFormed) (receiver : ManagedReference) (rental : ArrayView)
    (stored rented returned : Safety.Memory) :
    ∀ home entered, roundTripEntry.Checked memory view wellFormed home entered →
      storeSpanField entered home view = .ok stored →
      rentArray stored .unsigned8 receiver 16 = .ok (rental, rented) →
      returnArray rented .unsigned8 receiver rental (0#8 != 0) = .ok returned →
      LoopTerminates [Tests.PoolFrames.releaseOnly] 0 [] (fun final _ => Confined [] memory final)
        ⟨0, roundTripEntry.frame memory home, [.array rental, .object receiver], rented⟩ := by
  intro home entered enter assigned rent release
  cil_loop_advance
  have kept := returnedFrame.wellFormed
  cil_loop_finish
#print axioms field_then_pool

/-- Finishing directly must carry the caller's bytes through the assignment, rent and return
    before carrying them out of the frame. Only the entry memory has a contents hypothesis. -/
theorem field_then_pool_exit (memory : Safety.Memory) (view : SpanView)
    (wellFormed : memory.WellFormed) (receiver : ManagedReference) (rental : ArrayView)
    (stored rented returned : Safety.Memory) (base : Reference) (bytes : List (BitVec 8))
    (old : base.allocation < memory.nextIdentity) :
    ∀ home entered, roundTripEntry.Checked memory view wellFormed home entered →
      Contents entered base 1 bytes →
      storeSpanField entered home view = .ok stored →
      rentArray stored .unsigned8 receiver 16 = .ok (rental, rented) →
      returnArray rented .unsigned8 receiver rental (0#8 != 0) = .ok returned →
      LoopTerminates [Tests.PoolFrames.releaseOnly] 0 []
        (fun final _ => Confined [] memory final ∧ Contents final base 1 bytes)
        ⟨0, roundTripEntry.frame memory home, [.array rental, .object receiver], rented⟩ := by
  intro home entered enter contents assigned rent release
  cil_loop_finish
#print axioms field_then_pool_exit

/-- An assignment through the caller's struct leaves the exit predicate for its own proof. -/
theorem caller_field_exit (memory : Safety.Memory) (view : SpanView)
    (wellFormed : memory.WellFormed) (field : Reference) (stored : Safety.Memory)
    (after : Safety.Memory → Prop) :
    ∀ home entered, roundTripEntry.Checked memory view wellFormed home entered →
      storeSpanField entered field view = .ok stored →
      (∀ final, final = leaveFrame (roundTripEntry.frame memory home) stored → after final) →
      LoopTerminates [roundTrip] 0 [.bufferSpan view] (fun final _ => after final)
        ⟨6, roundTripEntry.frame memory home, [], stored⟩ := by
  intro home entered enter assigned post
  cil_loop_finish
  case postcondition => exact post _ rfl
#print axioms caller_field_exit

/-- `int first = 0; Holder holder = default; int last = 0; holder.Buffer = argument; first = 5;
    last = 7; return first;` -/
@[cil_code] def counted : Method := {
  code := [.ldloca 1, .ldarg 0, .stfld buffer, .ldc_i4 5, .stloc 0, .ldc_i4 7, .stloc 2,
    .ldloc 0, .ret],
  environment, returnsValue := true,
  locals := [.i32 0, .aggregate (List.replicate 24 0), .i32 0],
  localKinds := [.word32, .structWithSpans 24 [bufferField], .word32] }

bind_entry countedEntry (memory : Safety.Memory) (view : SpanView)
    (wellFormed : memory.WellFormed) := counted
  with [.bufferSpan view] from memory allocating wellFormed

/-- The struct home lies apart from the int homes before and after it. -/
example (memory : Safety.Memory) (view : SpanView) (wellFormed : memory.WellFormed)
    (first holder last : Reference) (entered : Safety.Memory)
    (enter : countedEntry.Checked memory view wellFormed first holder last entered) :
    first.allocation ≠ holder.allocation ∧ last.allocation ≠ holder.allocation :=
  enter.apart1

/-- The stores after the assignment take the frame the walk carries across it. -/
theorem counted_returns (memory : Safety.Memory) (view : SpanView)
    (wellFormed : memory.WellFormed) (width : view.width = 1) (readOnly : view.writable = false) :
    ∀ first holder last entered,
      countedEntry.Checked memory view wellFormed first holder last entered →
      spanFieldLifetime (structAllocation memory.nextIdentity 24 [bufferField]) entered view =
        .ok () →
      LoopTerminates [counted] 0 [.bufferSpan view]
        (fun final values => values = [.scalar (.i32 5)] ∧ Confined [] memory final)
        ⟨0, countedEntry.frame memory first holder last, [], entered⟩ := by
  intro first holder last entered enter lifetime
  have located := enter.struct1.add (offset := 0) (by decide)
  simp only [Reference.element_zero] at located
  have assigned := enter.struct1.assignable (field := bufferField) (by simp) (by decide)
    (by decide) (by decide) (by decide) width readOnly lifetime
  simp only [Reference.element_zero] at assigned
  have stored : storeSpanField entered holder view =
      .ok (spanFieldWrite entered holder view) := by
    simp only [storeSpanField, assigned, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have argument := spanFieldLifetime_validate lifetime
  cil_loop_finish [argument, located, stored, width, readOnly]
#print axioms counted_returns

/-- A call confined to the struct home keeps the frame, since `apart1` separates the int homes. -/
example (memory : Safety.Memory) (view : SpanView) (wellFormed : memory.WellFormed)
    (first holder last : Reference) (entered after : Safety.Memory)
    (enter : countedEntry.Checked memory view wellFormed first holder last entered)
    (called : Confined [(holder, 24)] entered after) (formed : after.WellFormed) :
    LoopFrame [] memory after [.word32, .structWithSpans 24 [bufferField], .word32]
      [.bytes .word32 first, .structWithSpans 24 [bufferField] holder, .bytes .word32 last]
      (knownLocals [some (.i32 0), none, some (.i32 0)]) := by
  refine (enter.frame []).after_fresh called formed (fresh := [(holder, 24)])
    (fun entry member => ⟨entry, by simp_all, rfl, Nat.le_refl _, Nat.le_refl _⟩)
    (fun entry member => by
      rw [List.mem_singleton.mp member]
      exact enter.struct1.fresh) ?_
  intro index _ _ home _ slot entry member
  rw [List.mem_singleton.mp member]
  have listed := List.mem_of_getElem? slot
  simp at listed
  rcases listed with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inl enter.apart1.1
  · exact Or.inl enter.apart1.2

/-- `Holder holder; return;` with `holder` unknown. -/
def unknown : Method := {
  code := [.ret], environment, returnsValue := false, locals := [.unmodeled],
  localKinds := [.structWithSpans 24 [bufferField]] }

bind_entry unknownEntry (memory : Safety.Memory) (wellFormed : memory.WellFormed) := unknown
  with [] from memory allocating wellFormed

/-- An unknown home still records the span field's type, so `ldflda` of it succeeds. -/
theorem unknown_typed (memory : Safety.Memory) (wellFormed : memory.WellFormed) :
    ∀ home entered, unknownEntry.Checked memory wellFormed home entered →
      spanFieldTyped entered home 1 false = .ok () := by
  intro home entered enter
  simpa using enter.struct0.typed_field (field := bufferField) (by simp) (by decide) (by decide)
    (by decide) (by decide)
#print axioms unknown_typed

/-- A span field assignment followed immediately by a linked call. -/
@[cil_code] def storeAndCall : Method := {
  code := [.ldloca 0, .ldarg 0, .stfld buffer, .call (Tests.callee 0) {}, .ret],
  links := [(3, .direct 1)], environment, returnsValue := false,
  locals := [.aggregate (List.replicate 24 0)], localKinds := [.structWithSpans 24 [bufferField]] }

/-- At the linked call the continuation needs both the frame and the caller's bytes after a
    rent and a span assignment. Neither fact is supplied at the intermediate memory. -/
theorem field_call_stop (memory : Safety.Memory) (view : SpanView)
    (wellFormed : memory.WellFormed) (receiver : ManagedReference) (rental : ArrayView)
    (rented stored : Safety.Memory) (base : Reference) (bytes : List (BitVec 8))
    (old : base.allocation < memory.nextIdentity) (width : view.width = 1)
    (readOnly : view.writable = false) (post : Safety.Memory → List Safety.Value → Prop) :
    ∀ home entered, roundTripEntry.Checked memory view wellFormed home entered →
      Contents entered base 1 bytes →
      rentArray entered .unsigned8 receiver 16 = .ok (rental, rented) →
      add rented home 1 (BitVec.ofNat 64 0) = .ok home →
      storeSpanField rented home view = .ok stored →
      (stored.WellFormed → Contents stored base 1 bytes →
        LoopTerminates [storeAndCall, unknown] 0 [.bufferSpan view] post
          ⟨3, roundTripEntry.frame memory home, [], stored⟩) →
      LoopTerminates [storeAndCall, unknown] 0 [.bufferSpan view] post
        ⟨2, roundTripEntry.frame memory home,
          [.bufferSpan view, .reference (.address home)], rented⟩ := by
  intro home entered enter contents rent located assigned linked
  cil_loop_advance [located, assigned, width, readOnly]
  exact linked fieldFrame.wellFormed contents
#print axioms field_call_stop

end Tests.StructHomes
