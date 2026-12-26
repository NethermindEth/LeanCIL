import CIL.Safety.Frames
import CIL.Safety.SpanFieldLemmas

/-!
# Frame exit and well-formedness

`leaveFrame` expires exactly the allocations a frame owns, and allocating a home, storing a
local and leaving a frame all keep memory well formed.
-/

namespace CIL.Safety

/-- Expiring a list of ids marks exactly those allocations dead and leaves the rest. -/
theorem expireAll_allocations (ids : List AllocationId) (m : Memory) (id : AllocationId) :
    (ids.foldl expire m).allocations id =
      if id ∈ ids then (m.allocations id).map (fun a => { a with live := false })
      else m.allocations id := by
  induction ids generalizing m with
  | nil => simp
  | cons head rest ih =>
    rw [List.foldl_cons, ih]
    by_cases h : id = head <;> by_cases hr : id ∈ rest <;>
      simp [expire, h, hr, Option.map_map, Function.comp_def]

theorem leaveFrame_expires_owned (frame : Frame) (m : Memory) (id : AllocationId)
    (owned : id ∈ frame.owned) (a : Allocation) (present : m.allocations id = some a) :
    liveAllocation (leaveFrame frame m) id = .error .expiredLifetime := by
  simp [liveAllocation, leaveFrame, expireAll_allocations, owned, present]
/-- An object the frame does not own forms after the frame is left as it did before: a method
    may return an object it created, which outlives its activation. -/
theorem formObject_leaveFrame (frame : Frame) (m : Memory) {object : Reference}
    (notOwned : object.allocation ∉ frame.owned) :
    formObject (leaveFrame frame m) (.address object) = formObject m (.address object) := by
  simp [formObject, liveAllocation, leaveFrame, expireAll_allocations, notOwned]
#print axioms expireAll_allocations
#print axioms leaveFrame_expires_owned
#print axioms formObject_leaveFrame

theorem allocateHome_preserves_wellFormed {alignment : Nat} {reserved : List (Nat × Nat)}
    (m result : Memory)
    (activation width : Nat) (reference : Reference) (hm : m.WellFormed)
    (h : allocateHome m activation width alignment reserved = .ok (reference, result))
    (issued : activation ≤ m.nextIdentity) : result.WellFormed := by
  unfold allocateHome at h
  cases ha :
      allocate m ⟨.frame activation, ⟨width, alignment, reserved⟩, true, [width]⟩ with
  | error fault => simp [ha, checkedAt, Except.mapError, Bind.bind, Except.bind] at h
  | ok value =>
    obtain ⟨id, memory⟩ := value
    simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at h
    cases h
    have hw := allocate_preserves_wellFormed _ _ _ _ hm ha
      (by intro label kind; cases kind; exact issued)
    refine { allocations := hw.allocations, views := ?_, slots := hw.slots, pools := hw.pools
             collections := hw.collections, frameLabels := hw.frameLabels }
    intro view hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · have lookup := allocation_lookup m _ id memory ha
      exact ⟨_, lookup, by simp⟩
    · exact hw.views view hv

/-- Frame teardown changes lifetime flags, but never recycles an identity. -/
theorem leaveFrame_nextIdentity (frame : Frame) (m : Memory) :
    (leaveFrame frame m).nextIdentity = m.nextIdentity := by
  unfold leaveFrame
  generalize frame.owned = ids
  induction ids generalizing m with
  | nil => rfl
  | cons id rest ih => exact ih (expire m id)

theorem leaveFrame_preserves_wellFormed (frame : Frame) (m : Memory)
    (hm : m.WellFormed) : (leaveFrame frame m).WellFormed := by
  unfold leaveFrame
  generalize frame.owned = ids
  induction ids generalizing m with
  | nil => exact hm
  | cons id rest ih =>
    exact ih (expire m id) (expire_preserves_wellFormed m id hm)

#print axioms allocateHome_preserves_wellFormed
#print axioms leaveFrame_preserves_wellFormed
#print axioms leaveFrame_nextIdentity

/-- A successful holder store consists of two checked writes around one field assignment. -/
theorem storeHolder_cases {memory result : Memory} {home : Reference} {size : Nat}
    {field : SpanField} {bytes : List (BitVec 8) × List (BitVec 8)} {view : SpanView}
    (stored : storeHolder memory home size field bytes view = .ok result) :
    ∃ first second,
      write memory home bytes.1 1 = .ok first ∧
      write first { home with offset := home.offset + (field.offset + spanFieldSize) }
        bytes.2 1 = .ok second ∧
      storeSpanField second { home with offset := home.offset + field.offset } view =
        .ok result := by
  unfold storeHolder at stored
  simp only [Bind.bind, Except.bind] at stored
  repeat' first
    | solve
      | exact ⟨_, _, checkedAt_ok (by assumption), checkedAt_ok (by assumption),
          checkedAt_ok stored⟩
    | cases stored
    | split at stored
#print axioms storeHolder_cases

/-- A holder store preserves the bounds of every retained reference. -/
theorem storeHolder_wellFormed {memory result : Memory} {home : Reference} {size : Nat}
    {field : SpanField} {bytes : List (BitVec 8) × List (BitVec 8)} {view : SpanView}
    (formed : memory.WellFormed) (stored : storeHolder memory home size field bytes view =
      .ok result) : result.WellFormed := by
  obtain ⟨_, _, front, back, assigned⟩ := storeHolder_cases stored
  have first := write_preserves_wellFormed _ _ _ _ _ formed front
  exact storeSpanField_wellFormed (write_preserves_wellFormed _ _ _ _ _ first back) assigned
#print axioms storeHolder_wellFormed

theorem storeLocal_preserves_wellFormed (m result : Memory) (slot final : LocalSlot)
    (value : Value) (hm : m.WellFormed)
    (h : storeLocal m slot value = .ok (final, result)) : result.WellFormed := by
  unfold storeLocal at h
  split at h <;> try simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  all_goals repeat' first
    | exact hm
    | solve | exact storeHolder_wellFormed hm (by assumption)
    | solve | exact write_preserves_wellFormed _ _ _ _ _ hm (checkedAt_ok (by assumption))
    | solve | exact writeSnapshot_preserves_wellFormed _ _ _ _ _ hm
                  (checkedAt_ok (by assumption))
    | cases h
    | split at h
#print axioms storeLocal_preserves_wellFormed

end CIL.Safety
