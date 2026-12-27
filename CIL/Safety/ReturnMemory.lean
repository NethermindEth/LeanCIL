import CIL.Safety.FrameMemoryBelow

/-!
# Caller memory across a call

Leaving a frame expires only the identities that frame owns, so `MemoryBelow` (memory older
than a watermark is unchanged) survives teardown. Composed with frame entry this gives the
round trip that call-composition proofs use to keep caller facts across a callee.
-/

namespace CIL.Safety

/-- Teardown expires only owned identities; it preserves all earlier memory
    metadata, bytes, initialization and access authority. -/
theorem leaveFrame_preserves_memory_below (frame : Frame) (memory : Memory) (watermark : Nat)
    (owned : ∀ id ∈ frame.owned, watermark ≤ id) :
    MemoryBelow watermark memory (leaveFrame frame memory) := by
  have retained := expireAll_retained_fields frame.owned memory
  refine ⟨leaveFrame_preserves_older_allocations frame memory watermark owned, ?_, ?_, ?_,
    fun id _ => congrFun (expireAll_collections frame.owned memory) id⟩
  · intro id _ offset
    exact congrFun (congrFun retained.1 id) offset
  · intro id _ offset writing
    simp only [permitted, leaveFrame, retained.2.1]
  · intro id _ offset
    exact congrFun (congrFun (expireAll_slots frame.owned memory) id) offset

#print axioms leaveFrame_preserves_memory_below

/-- `leaveFrame` depends only on `frame.owned`, so frames with identical owned lists expire
    the exact same allocations. -/
theorem leaveFrame_eq_of_owned_eq {left right : Frame} (sameOwned : left.owned = right.owned)
    (memory : Memory) : leaveFrame left memory = leaveFrame right memory := by
  simp only [leaveFrame, sameOwned]

/-- Frame teardown after `enterFrame` preserves every caller identity below `m.nextIdentity`. -/
theorem leaveFrame_preserves_memory_below_of_enterFrame {body : CIL.Method} {args : List Value}
    {m entered updated : Memory} {frame : Frame}
    (enter : enterFrame body args m = .ok (frame, entered)) :
    MemoryBelow m.nextIdentity updated (leaveFrame frame updated) :=
  leaveFrame_preserves_memory_below frame updated m.nextIdentity fun id member =>
    ((enterFrame_fresh _ _ _ _ _ enter).2 id member).1

/-- Frame teardown of any frame retaining the entered frame's `owned` list (for example after
    updating a `.root` local or unfolding a `bind_entry` frame) preserves every caller identity
    below `m.nextIdentity`. -/
theorem leaveFrame_preserves_memory_below_of_enterFrame_same_owned
    {body : CIL.Method} {args : List Value} {m entered updated : Memory}
    {entryFrame finalFrame : Frame}
    (enter : enterFrame body args m = .ok (entryFrame, entered))
    (sameOwned : finalFrame.owned = entryFrame.owned := by rfl) :
    MemoryBelow m.nextIdentity updated (leaveFrame finalFrame updated) :=
  leaveFrame_preserves_memory_below finalFrame updated m.nextIdentity fun id member =>
    ((enterFrame_fresh _ _ _ _ _ enter).2 id (sameOwned ▸ member)).1

#print axioms leaveFrame_eq_of_owned_eq
#print axioms leaveFrame_preserves_memory_below_of_enterFrame_same_owned

/-- An empty ownership list trivially satisfies any watermark freshness bound. -/
theorem owned_fresh_nil (watermark : Nat) :
    ∀ x ∈ ([] : List Nat), watermark ≤ x :=
  fun _ member => nomatch member

/-- Prepending a fresh allocation identity `id ≥ watermark` to a list of fresh identities
    preserves freshness across the list. -/
theorem owned_fresh_list_cons {id watermark : Nat} {ids : List Nat}
    (headFresh : watermark ≤ id) (tailFresh : ∀ x ∈ ids, watermark ≤ x) :
    ∀ x ∈ id :: ids, watermark ≤ x := by
  intro x member
  simp only [List.mem_cons] at member
  rcases member with rfl | rest
  · exact headFresh
  · exact tailFresh x rest

/-- Prepending a fresh allocation identity `id ≥ watermark` preserves frame-ownership freshness. -/
theorem owned_fresh_cons {frame : Frame} {id watermark : Nat}
    (headFresh : watermark ≤ id)
    (tailFresh : ∀ x ∈ frame.owned, watermark ≤ x) :
    ∀ x ∈ ({ frame with owned := id :: frame.owned } : Frame).owned, watermark ≤ x :=
  owned_fresh_list_cons headFresh tailFresh

/-- Teardown of a frame extended with a fresh allocation `id ≥ watermark` preserves memory below
    `watermark`. -/
theorem leaveFrame_cons_preserves_memory_below (frame : Frame) (memory : Memory)
    (id watermark : Nat) (headFresh : watermark ≤ id)
    (tailFresh : ∀ x ∈ frame.owned, watermark ≤ x) :
    MemoryBelow watermark memory (leaveFrame { frame with owned := id :: frame.owned } memory) :=
  leaveFrame_preserves_memory_below { frame with owned := id :: frame.owned } memory watermark
    (owned_fresh_cons headFresh tailFresh)

#print axioms leaveFrame_preserves_memory_below_of_enterFrame
#print axioms owned_fresh_nil
#print axioms owned_fresh_list_cons
#print axioms owned_fresh_cons
#print axioms leaveFrame_cons_preserves_memory_below

/-- A call keeps caller memory if its body does: frame entry and teardown touch only fresh
    identities. -/
theorem MemoryBelow.frame_round_trip {body : CIL.Method} {args : List Value}
    {m entered updated : Memory} {frame : Frame}
    (enter : enterFrame body args m = .ok (frame, entered))
    (inside : MemoryBelow m.nextIdentity entered updated) :
    MemoryBelow m.nextIdentity m (leaveFrame frame updated) :=
  ((enterFrame_preserves_caller_memory _ _ _ _ _ enter).trans inside).trans
    (leaveFrame_preserves_memory_below_of_enterFrame enter)

#print axioms MemoryBelow.frame_round_trip

end CIL.Safety
