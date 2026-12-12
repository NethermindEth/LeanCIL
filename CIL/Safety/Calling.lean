import CIL.Safety.MemoryLemmas

/-!
# Call entry requirements

`ValidCall` states what a caller must provide on entry for a list of input and output
buffers: well-formed memory, readable inputs and writable outputs. It mentions no method
body, so it can be checked before any execution.
-/

namespace CIL.Safety

/-- A buffer passed to a call: `width` bytes starting at `reference`. -/
structure ArgumentView where
  reference : Reference
  width : Nat
  deriving DecidableEq, Repr

/-- Ordinary entry requirements, independent of the method body or its future execution.
    Inputs and outputs may overlap arbitrarily. Output initialization is not required, and
    retained access never asserts that an input still holds its earlier contents. -/
structure ValidCall (memory : Memory) (inputs outputs : List ArgumentView) : Prop where
  /-- All allocations, views and reference slots obey the checked memory invariants. -/
  wellFormed : memory.WellFormed
  /-- Each input range is readable and initialized in this memory. -/
  readable : ∀ input ∈ inputs, ∃ bytes, read memory input.reference input.width 1 = .ok bytes
  /-- Each output range is writable, including initially unknown storage. -/
  writable : ∀ output ∈ outputs, access memory output.reference output.width 1 true = .ok ()

/-- A well-formed memory and write authority over one range form a single-output `ValidCall`,
    relaxing any stronger alignment check to byte alignment. -/
theorem ValidCall.of_writable {memory : Memory} {reference : Reference} {width alignment : Nat}
    (formed : memory.WellFormed)
    (writable : access memory reference width alignment true = .ok ()) :
    ValidCall memory [] [⟨reference, width⟩] := by
  refine ⟨formed, (fun _ member => nomatch member), fun output member => ?_⟩
  simp only [List.mem_singleton] at member
  subst member
  unfold access at writable ⊢
  cases hf : form memory reference <;> simp only [hf, Bind.bind, Except.bind] at writable ⊢
  · cases writable
  · cases ha : liveAllocation memory reference.allocation <;> simp only [ha] at writable ⊢
    · cases writable
    · split at writable
      · cases writable
      · rename_i noRefSlots
        split at writable
        · rename_i inBounds
          split at writable
          · simp only [noRefSlots, inBounds, Nat.mod_one, Nat.zero_lt_one, decide_true,
              beq_self_eq_true, Bool.and_self, ite_true, ite_false]
            exact writable
          · cases writable
        · cases writable

#print axioms ValidCall.of_writable

end CIL.Safety
