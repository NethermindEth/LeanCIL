import Lean.Meta.Tactic.Rewrite
import CIL.Verification
import CIL.Safety.SymbolicExecution
import CIL.Safety.Obligations
import CIL.Safety.MemoryBelow
import CIL.Safety.ReturnMemory
import CIL.Safety.ViewReuse
import CIL.Safety.WriteEffects
import CIL.Safety.MemoryLemmas
import CIL.Safety.AccessSlices
import CIL.Safety.WordFootprint
import CIL.Safety.ExecutionInvariants
import CIL.Safety.FrameInvariants
import CIL.Safety.FrameStaticWorld
import CIL.Safety.WeakestPrecondition
import CIL.Safety.RunCut
import CIL.Safety.UnknownHomes
import CIL.TermAccess

/-!
# Method contracts

A `MethodContract` states what a method needs (`pre`), which bytes of pre-existing memory it
may change (`footprint`, enforced by `Confined`) and what it returns (`post`). `Holds` means
every checked invocation meeting `pre` returns normally within the footprint and satisfies
`post`. Callers compose through `run_call_of_contract` instead of re-executing the callee,
and `Refines` derives a weaker exported contract from a proved internal one. `Refuted` is a
counterexample: an input meeting `pre` whose run settles outside the contract or never ends.

The tactics at the end drive proofs: `cil_contract_steps` steps the checked interpreter
(`CIL/Safety/Execution.lean`) through a body, and `cil_contract_call` / `cil_formed_call`
discharge each call with the callee's proved contract.
-/

namespace CIL.Safety

/-- Byte `(id, offset)` lies outside every `(reference, width)` interval of `footprint`. -/
def Outside (footprint : List (Reference × Nat)) (id offset : Nat) : Prop :=
  ∀ entry ∈ footprint,
    id ≠ entry.1.allocation ∨ offset < entry.1.offset ∨ entry.1.offset + entry.2 ≤ offset

/-- A call preserves earlier bytes, reference fields, collection contents and read authority
    outside its footprint. A collection's contents have logical offset zero. Allocation metadata
    and write authority are kept everywhere. -/
structure Confined (footprint : List (Reference × Nat)) (before after : Memory) : Prop where
  grows : before.nextIdentity ≤ after.nextIdentity
  allocations : ∀ id, id < before.nextIdentity → after.allocations id = before.allocations id
  cells : ∀ id, id < before.nextIdentity → ∀ offset, Outside footprint id offset →
    after.cells id offset = before.cells id offset
  writable : ∀ id, id < before.nextIdentity → ∀ offset,
    permitted after true ⟨id, offset⟩ = permitted before true ⟨id, offset⟩
  readable : ∀ id, id < before.nextIdentity → ∀ offset, Outside footprint id offset →
    permitted after false ⟨id, offset⟩ = permitted before false ⟨id, offset⟩
  slots : ∀ id, id < before.nextIdentity → ∀ offset, Outside footprint id offset →
    after.slots id offset = before.slots id offset
  collections : ∀ id, id < before.nextIdentity → Outside footprint id 0 →
    after.collections id = before.collections id

theorem Confined.refl (footprint : List (Reference × Nat)) (m : Memory) :
    Confined footprint m m :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Issuing a frame identity keeps every byte and permission below the caller's watermark. -/
theorem Confined.enterActivation (footprint : List (Reference × Nat)) (memory : Memory) :
    Confined footprint memory memory.enterActivation := by
  have entry := memory.enterActivation_setup
  exact ⟨entry.fresh.1.next, entry.below.allocations, fun id old offset _ =>
    entry.below.cells id old offset,
    fun id old offset => entry.below.permissions id old offset true,
    fun id old offset _ => entry.below.permissions id old offset false,
    fun id old offset _ => entry.below.slots id old offset,
    fun id old _ => entry.below.collections id old⟩
#print axioms Confined.enterActivation

theorem Confined.trans {footprint : List (Reference × Nat)} {first middle last : Memory}
    (left : Confined footprint first middle) (right : Confined footprint middle last) :
    Confined footprint first last := by
  have old : ∀ {id}, id < first.nextIdentity → id < middle.nextIdentity :=
    fun bound => Nat.lt_of_lt_of_le bound left.grows
  exact ⟨Nat.le_trans left.grows right.grows,
    fun id bound => (right.allocations id (old bound)).trans (left.allocations id bound),
    fun id bound offset outside => (right.cells id (old bound) offset outside).trans
      (left.cells id bound offset outside),
    fun id bound offset =>
      (right.writable id (old bound) offset).trans (left.writable id bound offset),
    fun id bound offset outside => (right.readable id (old bound) offset outside).trans
      (left.readable id bound offset outside),
    fun id bound offset outside => (right.slots id (old bound) offset outside).trans
      (left.slots id bound offset outside),
    fun id bound outside => (right.collections id (old bound) outside).trans
      (left.collections id bound outside)⟩

/-- A method body confined from its entered activation is confined from the caller's memory. -/
theorem Confined.fromEntered {footprint : List (Reference × Nat)} {memory final : Memory}
    (framed : Confined footprint memory.enterActivation final) : Confined footprint memory final :=
  (Confined.enterActivation footprint memory).trans framed
#print axioms Confined.fromEntered

/-- A contract with a smaller footprint also holds for any larger one. -/
theorem Confined.widen {small large : List (Reference × Nat)} {before after : Memory}
    (framed : Confined small before after) (covered : ∀ entry ∈ small, entry ∈ large) :
    Confined large before after :=
  have narrow : ∀ {id offset}, Outside large id offset → Outside small id offset :=
    fun outside entry member => outside entry (covered entry member)
  ⟨framed.grows, framed.allocations,
    fun id bound offset outside => framed.cells id bound offset (narrow outside),
    framed.writable,
    fun id bound offset outside => framed.readable id bound offset (narrow outside),
    fun id bound offset outside => framed.slots id bound offset (narrow outside),
    fun id bound outside => framed.collections id bound (narrow outside)⟩

/-- Memory left untouched below a watermark covering every old allocation is confined to
    any footprint. -/
theorem Confined.ofMemoryBelow {footprint : List (Reference × Nat)} {before after : Memory}
    {watermark : Nat}
    (preserved : MemoryBelow watermark before after) (covers : before.nextIdentity ≤ watermark)
    (grows : before.nextIdentity ≤ after.nextIdentity) : Confined footprint before after :=
  have old : ∀ {id}, id < before.nextIdentity → id < watermark :=
    fun bound => Nat.lt_of_lt_of_le bound covers
  ⟨grows, fun id bound => preserved.allocations id (old bound),
    fun id bound offset _ => preserved.cells id (old bound) offset,
    fun id bound offset => preserved.permissions id (old bound) offset true,
    fun id bound offset _ => preserved.permissions id (old bound) offset false,
    fun id bound offset _ => preserved.slots id (old bound) offset,
    fun id bound _ => preserved.collections id (old bound)⟩

/-- A method that uses only fresh storage during execution leaves every caller allocation,
    byte, object slot and access permission unchanged when its frame retires. -/
theorem Confined.frame_round_trip {body : CIL.Method} {args : List Value}
    {before entered updated : Memory} {frame : Frame}
    (setup : enterFrame body args before = .ok (frame, entered))
    (preserved : MemoryBelow before.nextIdentity entered updated)
    (grows : entered.nextIdentity ≤ updated.nextIdentity) :
    Confined [] before (leaveFrame frame updated) := by
  apply Confined.ofMemoryBelow (MemoryBelow.frame_round_trip setup preserved) (Nat.le_refl _)
  rw [leaveFrame_nextIdentity]
  exact Nat.le_trans (enterFrame_fresh _ _ _ _ _ setup).1.1 grows
#print axioms Confined.frame_round_trip

/-- Updating a frame's locals (for example, storing a managed-reference `.root` local) keeps
    `leaveFrame` unchanged because `leaveFrame` retires only `frame.owned`. -/
theorem Confined.frame_round_trip_same_owned {body : CIL.Method} {args : List Value}
    {before entered updated : Memory} {entryFrame finalFrame : Frame}
    (setup : enterFrame body args before = .ok (entryFrame, entered))
    (sameOwned : finalFrame.owned = entryFrame.owned)
    (preserved : MemoryBelow before.nextIdentity entered updated)
    (grows : entered.nextIdentity ≤ updated.nextIdentity) :
    Confined [] before (leaveFrame finalFrame updated) := by
  have sameLeave : leaveFrame finalFrame updated = leaveFrame entryFrame updated := by
    simp [leaveFrame, sameOwned]
  rw [sameLeave]
  exact Confined.frame_round_trip setup preserved grows
#print axioms Confined.frame_round_trip_same_owned

/-- A change confined to no storage keeps all memory that existed before it. -/
theorem Confined.nil_memoryBelow {before after : Memory} (framed : Confined [] before after) :
    MemoryBelow before.nextIdentity before after :=
  ⟨framed.allocations,
    fun id bound offset => framed.cells id bound offset (fun _ member => nomatch member),
    fun id bound offset writing => by
      cases writing
      · exact framed.readable id bound offset fun _ member => nomatch member
      · exact framed.writable id bound offset,
    fun id bound offset => framed.slots id bound offset (fun _ member => nomatch member),
    fun id bound => framed.collections id bound (fun _ member => nomatch member)⟩
#print axioms Confined.nil_memoryBelow

/-- A memory-preserving extension with a growing watermark is confined to the empty footprint. -/
theorem Confined.of_memoryBelow {before after : Memory}
    (kept : MemoryBelow before.nextIdentity before after)
    (grows : before.nextIdentity ≤ after.nextIdentity) :
    Confined [] before after :=
  ⟨grows, kept.allocations,
    fun id bound offset _ => kept.cells id bound offset,
    fun id bound offset => kept.permissions id bound offset true,
    fun id bound offset _ => kept.permissions id bound offset false,
    fun id bound offset _ => kept.slots id bound offset,
    fun id bound _ => kept.collections id bound⟩
#print axioms Confined.of_memoryBelow

/-- Interval `inner` lies wholly inside interval `outer` of the same allocation. -/
def Within (inner outer : Reference × Nat) : Prop :=
  inner.1.allocation = outer.1.allocation ∧ outer.1.offset ≤ inner.1.offset ∧
    inner.1.offset + inner.2 ≤ outer.1.offset + outer.2

instance (inner outer : Reference × Nat) : Decidable (Within inner outer) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A footprint whose intervals each lie inside an entry of `large` widens to `large`. -/
theorem Confined.widen_within {small large : List (Reference × Nat)} {before after : Memory}
    (framed : Confined small before after)
    (covered : ∀ entry ∈ small, ∃ outer ∈ large, Within entry outer) :
    Confined large before after :=
  have narrow : ∀ {id offset}, Outside large id offset → Outside small id offset :=
    fun outside entry member => by
    obtain ⟨outer, contains, same, start, finish⟩ := covered entry member
    rcases outside outer contains with different | below | above
    · exact Or.inl (same ▸ different)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  ⟨framed.grows, framed.allocations,
    fun id bound offset outside => framed.cells id bound offset (narrow outside),
    framed.writable,
    fun id bound offset outside => framed.readable id bound offset (narrow outside),
    fun id bound offset outside => framed.slots id bound offset (narrow outside),
    fun id bound outside => framed.collections id bound (narrow outside)⟩

/-- Footprint entries in identities allocated after `before`, such as a callee's locals,
    can be dropped. -/
theorem Confined.forget_fresh {fresh footprint : List (Reference × Nat)} {before after : Memory}
    (framed : Confined (fresh ++ footprint) before after)
    (young : ∀ entry ∈ fresh, before.nextIdentity ≤ entry.1.allocation) :
    Confined footprint before after :=
  have outside : ∀ {id offset}, id < before.nextIdentity → Outside footprint id offset →
      Outside (fresh ++ footprint) id offset := fun bound outside entry member =>
    (List.mem_append.mp member).elim (fun own => Or.inl (by have := young entry own; omega))
      (outside entry)
  ⟨framed.grows, framed.allocations,
    fun id bound offset o => framed.cells id bound offset (outside bound o),
    framed.writable,
    fun id bound offset o => framed.readable id bound offset (outside bound o),
    fun id bound offset o => framed.slots id bound offset (outside bound o),
    fun id bound o => framed.collections id bound (outside bound o)⟩

/-- A step that keeps all memory older than `first` keeps `Confined` when the watermark at `last`
    is still at or above `first`'s, as `WritableHomes.lower_le_nextIdentity` shows for a frame
    whose homes lie above `first`. -/
theorem Confined.then_below_since {footprint : List (Reference × Nat)}
    {first middle last : Memory} (framed : Confined footprint first middle)
    (preserved : MemoryBelow first.nextIdentity middle last)
    (grows : first.nextIdentity ≤ last.nextIdentity) : Confined footprint first last :=
  ⟨grows,
    fun id bound => (preserved.allocations id bound).trans (framed.allocations id bound),
    fun id bound offset outside =>
      (preserved.cells id bound offset).trans (framed.cells id bound offset outside),
    fun id bound offset =>
      (preserved.permissions id bound offset true).trans (framed.writable id bound offset),
    fun id bound offset outside => (preserved.permissions id bound offset false).trans
      (framed.readable id bound offset outside),
    fun id bound offset outside =>
      (preserved.slots id bound offset).trans (framed.slots id bound offset outside),
    fun id bound outside =>
      (preserved.collections id bound).trans (framed.collections id bound outside)⟩

/-- A step that keeps all memory older than `first`, such as frame entry or teardown,
    keeps `Confined`. -/
theorem Confined.then_below {footprint : List (Reference × Nat)} {first middle last : Memory}
    (framed : Confined footprint first middle)
    (preserved : MemoryBelow first.nextIdentity middle last)
    (grows : middle.nextIdentity ≤ last.nextIdentity) : Confined footprint first last :=
  framed.then_below_since preserved (Nat.le_trans framed.grows grows)

/-- Leaving a frame that owns only identities allocated after `before`, such as the callee's
    own locals, keeps `Confined`. -/
theorem Confined.after_leaveFrame {footprint : List (Reference × Nat)} {before current : Memory}
    {frame : Frame} (framed : Confined footprint before current)
    (owned : ∀ id ∈ frame.owned, before.nextIdentity ≤ id) :
    Confined footprint before (leaveFrame frame current) :=
  framed.then_below (leaveFrame_preserves_memory_below frame current _ owned)
    (Nat.le_of_eq (leaveFrame_nextIdentity frame current).symm)

#print axioms Confined.after_leaveFrame

/-- Changing the reference a field holds is confined to any footprint with an entry starting at
    that field. -/
theorem Confined.setSlot {footprint : List (Reference × Nat)} {m : Memory} {field : Reference}
    {width : Nat} (value : ManagedReference) (member : (field, width) ∈ footprint)
    (positive : 0 < width) : Confined footprint m (setSlot m field value) := by
  refine ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl, ?_, fun _ _ _ => rfl⟩
  intro id _ offset outside
  simp only [CIL.Safety.setSlot]
  by_cases sameId : id = field.allocation
  · by_cases sameOffset : offset = field.offset
    · subst sameId sameOffset
      rcases outside _ member with different | below | above
      · exact absurd rfl different
      · exact absurd below (Nat.lt_irrefl _)
      · simp only at above
        omega
    · simp only [sameId, sameOffset, ite_true, ite_false]
  · simp only [sameId, ite_false]
#print axioms Confined.setSlot

/-- Replacing a caller's collection requires a footprint covering its logical offset zero.
    This location grants no byte access. -/
theorem Confined.setCollection {footprint : List (Reference × Nat)} {memory : Memory}
    {id : AllocationId} (state : CollectionState)
    (covered : id < memory.nextIdentity → ¬ Outside footprint id 0) :
    Confined footprint memory (CIL.Safety.setCollection memory id state) := by
  refine ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
  intro other old outside
  have different : other ≠ id := by
    intro same
    subst other
    exact covered old outside
  simp [collections_setCollection, different]
#print axioms Confined.setCollection

/-- A checked write inside the footprint keeps every other byte and all write authority. -/
theorem Confined.write {footprint : List (Reference × Nat)} {m result : Memory} {r : Reference}
    {bytes : List (BitVec 8)} {alignment : Nat}
    (h : write m r bytes alignment = .ok result) (member : (r, bytes.length) ∈ footprint) :
    Confined footprint m result := by
  have shape := write_views_nextIdentity h
  have authority : ∀ writing q, permitted result writing q =
      permitted { m with views := ⟨r.allocation, r.offset, bytes.length, true, false⟩ :: m.views }
        writing q := by
    intro writing q
    rw [← writeViews_permitted m r bytes.length writing q]
    simp only [permitted, shape.1]
  refine ⟨Nat.le_of_eq shape.2.symm, fun id _ => by rw [write_allocations _ _ _ _ _ h],
    ?_, ?_, ?_, fun id _ offset _ => by rw [write_slots h],
    fun id _ _ => congrFun (write_collections h) id⟩
  · intro id _ offset outside
    exact write_outside _ _ _ _ _ _ _ h (outside _ member)
  · intro id _ offset
    rw [authority]
    simp [permitted]
  · intro id _ offset outside
    rw [authority]
    have outside := outside _ member
    simp only at outside
    rcases outside with different | before | after
    · simp [permitted, viewContains, Ne.symm different]
    · simp [permitted, viewContains, show ¬ r.offset ≤ offset by omega]
    · simp [permitted, viewContains, show ¬ offset < r.offset + bytes.length by omega]

/-- Writing `bytes` (of length `width`) to `output` after a memory-preserving, watermark-growing
    prefix and retiring a frame owning only fresh allocations confines the sequence to
    `[(output, width)]`. -/
theorem Confined.write_after_below_leaveFrame {caller preWrite stored : Memory}
    {output : Reference} {width : Nat} {bytes : List (BitVec 8)} {alignment : Nat} {frame : Frame}
    (kept : MemoryBelow caller.nextIdentity caller preWrite)
    (grows : caller.nextIdentity ≤ preWrite.nextIdentity)
    (written : CIL.Safety.write preWrite output bytes alignment = .ok stored)
    (sized : bytes.length = width)
    (owned : ∀ id ∈ frame.owned, caller.nextIdentity ≤ id) :
    Confined [(output, width)] caller (leaveFrame frame stored) :=
  ((Confined.of_memoryBelow kept grows).widen (fun _ h => nomatch h) |>.trans
    (Confined.write written (by simp [sized]))).after_leaveFrame owned

#print axioms Confined.write_after_below_leaveFrame

/-- A checked write wholly inside one footprint entry is confined to that footprint. -/
theorem Confined.write_within {footprint : List (Reference × Nat)} {m result : Memory}
    {r : Reference} {bytes : List (BitVec 8)} {alignment : Nat}
    (h : CIL.Safety.write m r bytes alignment = .ok result)
    (within : ∃ entry ∈ footprint, Within (r, bytes.length) entry) :
    Confined footprint m result :=
  (Confined.write h (List.mem_singleton_self _)).widen_within
    fun _ member => List.mem_singleton.mp member ▸ within

/-- Compose a confined prefix `first → middle` with a step `middle → last` whose footprint entries
    are each either fresh relative to `first` or enclosed within `footprint`. -/
theorem Confined.trans_covered {footprint stepFootprint : List (Reference × Nat)}
    {first middle last : Memory}
    (left : Confined footprint first middle)
    (right : Confined stepFootprint middle last)
    (covered : ∀ entry ∈ stepFootprint,
      first.nextIdentity ≤ entry.1.allocation ∨
        ∃ outer ∈ footprint, Within entry outer) :
    Confined footprint first last := by
  have old : ∀ {id}, id < first.nextIdentity → id < middle.nextIdentity :=
    fun bound => Nat.lt_of_lt_of_le bound left.grows
  have stepOutside : ∀ {id offset}, id < first.nextIdentity → Outside footprint id offset →
      Outside stepFootprint id offset := by
    intro id offset bound outside entry member
    rcases covered entry member with fresh | ⟨outer, outerMem, sameAlloc, lo, hi⟩
    · exact Or.inl (Nat.ne_of_lt (Nat.lt_of_lt_of_le bound fresh))
    · rcases outside outer outerMem with diff | before | after
      · exact Or.inl (sameAlloc ▸ diff)
      · exact Or.inr (Or.inl (Nat.lt_of_lt_of_le before lo))
      · exact Or.inr (Or.inr (Nat.le_trans hi after))
  exact ⟨Nat.le_trans left.grows right.grows,
    fun id bound => (right.allocations id (old bound)).trans (left.allocations id bound),
    fun id bound offset outside =>
      (right.cells id (old bound) offset (stepOutside bound outside)).trans
        (left.cells id bound offset outside),
    fun id bound offset =>
      (right.writable id (old bound) offset).trans (left.writable id bound offset),
    fun id bound offset outside =>
      (right.readable id (old bound) offset (stepOutside bound outside)).trans
        (left.readable id bound offset outside),
    fun id bound offset outside =>
      (right.slots id (old bound) offset (stepOutside bound outside)).trans
        (left.slots id bound offset outside),
    fun id bound outside =>
      (right.collections id (old bound) (stepOutside bound outside)).trans
        (left.collections id bound outside)⟩

/-- A write to a fresh allocation (`first.nextIdentity ≤ r.allocation`) after a confined prefix
    preserves `Confined footprint first`. -/
theorem Confined.trans_write_fresh {footprint : List (Reference × Nat)}
    {first middle last : Memory} {r : Reference} {bytes : List (BitVec 8)} {alignment : Nat}
    (left : Confined footprint first middle)
    (fresh : first.nextIdentity ≤ r.allocation)
    (written : CIL.Safety.write middle r bytes alignment = .ok last) :
    Confined footprint first last :=
  left.then_below
    (write_preserves_memory_below middle last r bytes alignment first.nextIdentity fresh written)
    (Nat.le_of_eq (write_nextIdentity written).symm)

/-- A checked write wholly inside `footprint` after a confined prefix extends `Confined`. -/
theorem Confined.trans_write_within {footprint : List (Reference × Nat)}
    {first middle last : Memory} {r : Reference} {bytes : List (BitVec 8)} {alignment : Nat}
    (left : Confined footprint first middle)
    (written : CIL.Safety.write middle r bytes alignment = .ok last)
    (within : ∃ outer ∈ footprint, Within (r, bytes.length) outer) :
    Confined footprint first last :=
  left.trans (Confined.write_within written within)

/-- Kernel-term `Within` witness for a prefix slice starting at `base`. -/
theorem Within.of_prefix {base : Reference} {len total : Nat} (h : len ≤ total) :
    Within (base, len) (base, total) :=
  ⟨rfl, Nat.le_refl _, Nat.add_le_add_left h base.offset⟩

/-- Kernel-term `Within` witness for an offset slice starting at `base.offset + delta`. -/
theorem Within.of_offset {base : Reference} {delta len total : Nat} (h : delta + len ≤ total) :
    Within ({ base with offset := base.offset + delta }, len) (base, total) :=
  ⟨rfl, Nat.le_add_right base.offset delta, by
    simpa only [Nat.add_assoc] using Nat.add_le_add_left h base.offset⟩

/-- Re-state a `Within` witness across an explicit byte-list length equality. -/
theorem Within.of_len_eq {r : Reference} {bytes : List (BitVec 8)} {len : Nat}
    {outer : Reference × Nat} (hLen : bytes.length = len) (hW : Within (r, len) outer) :
    Within (r, bytes.length) outer :=
  hLen ▸ hW

#print axioms Confined.trans_covered
#print axioms Confined.trans_write_fresh
#print axioms Confined.trans_write_within
#print axioms Within.of_prefix
#print axioms Within.of_offset
#print axioms Within.of_len_eq

/-- A checked write starting at `base` within `total` bytes is confined to `[(base, total)]`. -/
theorem Confined.write_prefix {m result : Memory} {base : Reference} {bytes : List (BitVec 8)}
    {alignment total : Nat} (h : CIL.Safety.write m base bytes alignment = .ok result)
    (within : bytes.length ≤ total) : Confined [(base, total)] m result :=
  Confined.write_within h ⟨(base, total), List.mem_singleton_self _, rfl, Nat.le_refl _,
    by simp; omega⟩

/-- A checked write at `base.offset + offset` within `total` bytes is confined to
    `[(base, total)]`. -/
theorem Confined.write_offset {m result : Memory} {base : Reference} {bytes : List (BitVec 8)}
    {alignment offset total : Nat}
    (h : CIL.Safety.write m { base with offset := base.offset + offset } bytes alignment =
      .ok result) (within : offset + bytes.length ≤ total) :
    Confined [(base, total)] m result :=
  Confined.write_within h ⟨(base, total), List.mem_singleton_self _, rfl,
    by simp, by simp; omega⟩

/-- Widening a single-entry confinement at `base.offset + offset` to `[(base, total)]`. -/
theorem Confined.widen_offset {before after : Memory} {base : Reference}
    {offset width total : Nat}
    (framed : Confined [({ base with offset := base.offset + offset }, width)] before after)
    (within : offset + width ≤ total) : Confined [(base, total)] before after :=
  framed.widen_within fun _ member =>
    List.mem_singleton.mp member ▸ ⟨(base, total), List.mem_singleton_self _, rfl,
      by simp, by simp; omega⟩

/-- Two adjacent writes (at `base` of length `left` and at `base.offset + left` of length
    `right`) compose into confinement on `[(base, left + right)]` and both the lower and
    combined readbacks. -/
theorem Confined.two_half_writes {m0 m1 m2 : Memory} {base : Reference}
    {left right : Nat} {first second : List (BitVec 8)}
    (wellFormed : m2.WellFormed)
    (wLow : CIL.Safety.write m0 base first 1 = .ok m1) (lowLen : first.length = left)
    (wHigh : CIL.Safety.write m1 { base with offset := base.offset + left } second 1 = .ok m2)
    (highLen : second.length = right) :
    Confined [(base, left + right)] m0 m2 ∧
      read m2 base left 1 = .ok first ∧
      read m2 base (left + right) 1 = .ok (first ++ second) := by
  have cLow : Confined [(base, left + right)] m0 m1 := Confined.write_prefix wLow (by omega)
  have cHigh : Confined [(base, left + right)] m1 m2 := Confined.write_offset wHigh (by omega)
  have ⟨rLow, rFull⟩ := read_after_two_writes wellFormed wLow lowLen wHigh highLen
  exact ⟨cLow.trans cHigh, rLow, rFull⟩

/-- After an initial confined write to `[(base, left + right)]` with lower readback `first`,
    intervening allocations and writes above `watermark` followed by a rewrite of the upper
    `right` bytes keep confinement on `[(base, left + right)]` and compose the full readback. -/
theorem Confined.repair_upper_write {m0 m1 m2 m3 : Memory} {base : Reference}
    {watermark left right : Nat} {first second : List (BitVec 8)}
    (initial : Confined [(base, left + right)] m0 m1)
    (low : read m1 base left 1 = .ok first)
    (below : MemoryBelow watermark m1 m2) (grown : m1.nextIdentity ≤ m2.nextIdentity)
    (old : base.allocation < watermark) (within : m0.nextIdentity ≤ watermark)
    (wHigh : CIL.Safety.write m2 { base with offset := base.offset + left } second 1 = .ok m3)
    (highLen : second.length = right)
    (wellFormed : m3.WellFormed) :
    Confined [(base, left + right)] m0 m3 ∧
      read m3 base left 1 = .ok first ∧
      read m3 base (left + right) 1 = .ok (first ++ second) := by
  have lowMid : read m2 base left 1 = .ok first := (below.read base old left 1).trans low
  have cMid : Confined [(base, left + right)] m0 m2 :=
    initial.then_below (below.weaken within) grown
  have cHigh : Confined [(base, left + right)] m2 m3 := Confined.write_offset wHigh (by omega)
  have ⟨rLow, rFull⟩ := read_after_high_write wellFormed lowMid wHigh highLen
  exact ⟨cMid.trans cHigh, rLow, rFull⟩

/-- Write access to memory that existed before the call is unchanged. -/
theorem Confined.access_write {footprint : List (Reference × Nat)} {before after : Memory}
    (framed : Confined footprint before after) (r : Reference)
    (old : r.allocation < before.nextIdentity) (width alignment : Nat) :
    access after r width alignment true = access before r width alignment true := by
  have same : ∀ i, permitted after true { r with offset := r.offset + i } =
      permitted before true { r with offset := r.offset + i } := fun i => framed.writable _ old _
  simp only [CIL.Safety.access, form, liveAllocation, framed.allocations _ old, same]

/-- A read wholly outside the footprint sees the same bytes and authority. -/
theorem Confined.read_eq {footprint : List (Reference × Nat)} {before after : Memory}
    (framed : Confined footprint before after) (r : Reference)
    (old : r.allocation < before.nextIdentity) (width alignment : Nat)
    (outside : ∀ i < width, Outside footprint r.allocation (r.offset + i)) :
    read after r width alignment = read before r width alignment := by
  have authority :
      (List.range width).all (fun i => permitted after false { r with offset := r.offset + i }) =
        (List.range width).all
          (fun i => permitted before false { r with offset := r.offset + i }) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro allowed i bound
      rw [← framed.readable _ old _ (outside i bound)]
      exact allowed i bound
    · intro allowed i bound
      rw [framed.readable _ old _ (outside i bound)]
      exact allowed i bound
  have cells : (List.range width).map (fun i => after.cells r.allocation (r.offset + i)) =
      (List.range width).map (fun i => before.cells r.allocation (r.offset + i)) := by
    apply List.map_congr_left
    intro i member
    exact framed.cells _ old _ (outside i (List.mem_range.mp member))
  simp only [CIL.Safety.read, CIL.Safety.access, form, liveAllocation, framed.allocations _ old,
    authority, cells]

/-- A word disjoint from `r` is outside the one-word footprint at `r`. -/
theorem WordsDisjoint.outside {r q : Reference} (disjoint : WordsDisjoint r q) :
    ∀ i < 8, Outside [(r, 8)] q.allocation (q.offset + i) := by
  intro i bound entry member
  simp only [List.mem_singleton] at member
  subst member
  rcases disjoint with different | after | before
  · exact Or.inl (Ne.symm different)
  · exact Or.inr (Or.inr (by simp only; omega))
  · exact Or.inr (Or.inl (by simp only; omega))

/-- Every byte is outside the empty footprint. -/
@[simp] theorem Outside.nil (id offset : Nat) : Outside [] id offset :=
  fun _ member => nomatch member

/-- A byte is outside a footprint iff it misses the head interval and is outside the rest. -/
@[simp] theorem Outside.cons {entry : Reference × Nat} {rest : List (Reference × Nat)}
    {id offset : Nat} :
    Outside (entry :: rest) id offset ↔
      (id ≠ entry.1.allocation ∨ offset < entry.1.offset ∨ entry.1.offset + entry.2 ≤ offset) ∧
        Outside rest id offset :=
  List.forall_mem_cons

/-- A byte outside the word at `r` and outside `rest` is outside `(r, 8) :: rest`. -/
theorem Outside.word {r : Reference} {rest : List (Reference × Nat)} {id offset : Nat}
    (word : OutsideWord r id offset) (outside : Outside rest id offset) :
    Outside ((r, 8) :: rest) id offset :=
  Outside.cons.mpr ⟨word, outside⟩

/-- Interval `(r, width)` shares no byte with interval `entry`. -/
def Apart (r : Reference) (width : Nat) (entry : Reference × Nat) : Prop :=
  r.allocation ≠ entry.1.allocation ∨ r.offset + width ≤ entry.1.offset ∨
    entry.1.offset + entry.2 ≤ r.offset

/-- `Apart` is symmetric between two intervals. -/
theorem Apart.symm {r1 r2 : Reference} {w1 w2 : Nat} (h : Apart r1 w1 (r2, w2)) :
    Apart r2 w2 (r1, w1) := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- Re-state an `Apart` witness across an explicit byte-list length equality. -/
theorem Apart.of_len_eq {r1 r2 : Reference} {w1 w2 : Nat} {bytes : List (BitVec 8)}
    (hLen : bytes.length = w2) (h : Apart r1 w1 (r2, w2)) :
    Apart r1 w1 (r2, bytes.length) :=
  hLen ▸ h

#print axioms Apart.of_len_eq

#print axioms Apart.symm

/-- Every byte of an interval apart from each footprint entry is outside the footprint. -/
theorem Outside.of_apart {footprint : List (Reference × Nat)} {r : Reference} {width : Nat}
    (apart : ∀ entry ∈ footprint, Apart r width entry) :
    ∀ i < width, Outside footprint r.allocation (r.offset + i) := by
  intro i bound
  induction footprint with
  | nil => exact Outside.nil _ _
  | cons entry rest rest_outside =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp apart
    refine Outside.cons.mpr ⟨?_, rest_outside tail⟩
    rcases head with different | below | above
    · exact Or.inl different
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))

/-- A checked read of memory older than the call, apart from every footprint entry, is
    unchanged. -/
theorem Confined.read_apart {footprint : List (Reference × Nat)} {before after : Memory}
    {r : Reference} {width alignment : Nat} {bytes : List (BitVec 8)}
    (framed : Confined footprint before after)
    (formed : before.WellFormed) (loaded : read before r width alignment = .ok bytes)
    (apart : ∀ entry ∈ footprint, Apart r width entry) : read after r width alignment = .ok bytes :=
  (framed.read_eq r (formed.access_bound (read_access loaded)) width alignment
    (Outside.of_apart apart)).trans loaded

/-- A confined write to a disjoint subrange of the same allocation preserves a read outside
    that subrange. -/
theorem Confined.read_of_disjoint_offset {before after : Memory} {base : Reference}
    {writeOffset writeWidth readOffset readWidth alignment : Nat} {bytes : List (BitVec 8)}
    (framed : Confined [({ base with offset := base.offset + writeOffset }, writeWidth)]
      before after)
    (formed : before.WellFormed)
    (readable : read before { base with offset := base.offset + readOffset }
      readWidth alignment = .ok bytes)
    (disjoint : readOffset + readWidth ≤ writeOffset ∨ writeOffset + writeWidth ≤ readOffset) :
    read after { base with offset := base.offset + readOffset } readWidth alignment =
      .ok bytes := by
  refine framed.read_apart formed readable fun entry member => ?_
  cases List.mem_singleton.mp member
  rcases disjoint with before | after
  · exact Or.inr (Or.inl (by simp; omega))
  · exact Or.inr (Or.inr (by simp; omega))

#print axioms Confined.write_prefix
#print axioms Confined.write_offset
#print axioms Confined.widen_offset
#print axioms Confined.two_half_writes
#print axioms Confined.repair_upper_write
#print axioms Confined.read_of_disjoint_offset

/-- An old allocation that no footprint entry names keeps every byte. -/
theorem Confined.cells_apart {footprint : List (Reference × Nat)} {before after : Memory}
    {id : Nat}
    (framed : Confined footprint before after) (old : id < before.nextIdentity)
    (separate : ∀ entry ∈ footprint, id ≠ entry.1.allocation) (offset : Nat) :
    after.cells id offset = before.cells id offset :=
  framed.cells id old offset fun entry member => Or.inl (separate entry member)

/-- A typed method contract. `pre` carries formation, authority and the permitted
    aliasing; `footprint` bounds the bytes of earlier memory the method may change.
    `post` speaks of an `Output` that `results` encodes; by default the returned values. -/
structure MethodContract (Input : Type) (Output : Type := List Value) where
  args : Input → List Value
  results : Output → List Value := by exact fun values => values
  pre : Input → Memory → Prop
  footprint : Input → List (Reference × Nat)
  post : Input → Memory → Memory → Output → Prop

/-- The returned values encode an output satisfying `post`. -/
def MethodContract.Returns {Input Output : Type} (c : MethodContract Input Output)
    (input : Input) (initial final : Memory) (values : List Value) : Prop :=
  ∃ out, values = c.results out ∧ c.post input initial final out

/-- Normal return within the footprint satisfying `post`, for every input meeting `pre`.
    Fuel stays existential, so callers never depend on the callee's step count. -/
def MethodContract.Holds {Input Output : Type} (c : MethodContract Input Output)
    (program : CIL.Program) (method : Nat) : Prop :=
  ∀ input initial, c.pre input initial →
    WP (Execution (fun fuel => invoke program fuel method (c.args input) initial))
      (fun (final, values) =>
        Confined (c.footprint input) initial final ∧ c.Returns input initial final values)

/-- Every argument of a witnessed integer call has the declared width, including unused ones. -/
private def integerArguments : List CIL.Extraction.TypeExpr → List Value → Bool
  | [], [] => true
  | .primitive .int32 :: types, .scalar (.i32 _) :: args
  | .primitive .uint32 :: types, .scalar (.i32 _) :: args
  | .primitive .int64 :: types, .scalar (.i64 _) :: args
  | .primitive .uint64 :: types, .scalar (.i64 _) :: args => integerArguments types args
  | _, _ => false

/-- The witness names a static entry and supplies its full list of 32- or 64-bit integers. -/
def witnessArguments (program : CIL.Program) (method : Nat) (args : List Value) : Bool :=
  match program[method]? with
  | some body => body.declared.receiver.isNone && integerArguments body.declared.parameters args
  | none => false

/-- A permitted input in well-formed memory reaches a normal return satisfying this contract. -/
def MethodContract.HasReturn {Input Output : Type} (c : MethodContract Input Output)
    (program : CIL.Program) (method : Nat) : Prop :=
  ∃ input initial, Memory.WellFormed initial ∧ witnessArguments program method (c.args input) ∧
    c.pre input initial ∧ ∃ fuel final values,
      invoke program fuel method (c.args input) initial = .ok (final, values) ∧
      Confined (c.footprint input) initial final ∧ c.Returns input initial final values

/-- A correctness proof gives an execution once the user supplies an admissible call. -/
theorem MethodContract.Holds.hasReturn {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {method : Nat} (holds : c.Holds program method)
    (input : Input) {initial : Memory} (formed : initial.WellFormed)
    (args : witnessArguments program method (c.args input) = true) (pre : c.pre input initial) :
    c.HasReturn program method :=
  ⟨input, initial, formed, args, pre, WP.adequate.mp (holds input initial pre)⟩
#print axioms MethodContract.Holds.hasReturn

/-- How a settled outcome of an invocation at `input` from `initial` fails `c`: any fault, or a
    return outside the footprint or `post`. -/
def MethodContract.Violates {Input Output : Type} (c : MethodContract Input Output)
    (input : Input) (initial : Memory) : Except LocatedFault (Memory × List Value) → Prop
  | .ok (final, values) =>
    ¬ (Confined (c.footprint input) initial final ∧ c.Returns input initial final values)
  | .error _ => True

/-- A counterexample to `c`: an input and memory meeting `pre` from which the method settles
    outside the contract (a definite fault or a wrong return) or never terminates. It is evidence
    that the method violates the contract in the model. A run that reaches an operation the model
    does not cover (`unsupported`), or that exhausts one fuel budget, is no evidence and gives
    no `Refuted`, although it can make `¬ c.Holds` provable. -/
def MethodContract.Refuted {Input Output : Type} (c : MethodContract Input Output)
    (program : CIL.Program) (method : Nat) : Prop :=
  ∃ input initial, c.pre input initial ∧
    Counterexample program method (c.args input) initial (c.Violates input initial)

/-- A refuted contract does not hold. -/
theorem MethodContract.Refuted.not_holds {Input Output : Type}
    {c : MethodContract Input Output} {program : CIL.Program} {method : Nat}
    (refuted : c.Refuted program method) : ¬ c.Holds program method := by
  intro holds
  obtain ⟨input, initial, permitted, counter⟩ := refuted
  obtain ⟨fuel, ⟨final, values⟩, ran, returned⟩ := holds input initial permitted
  exact counter.violates (outcome := .ok (final, values)) trivial ran returned

/-- A located definite fault on an input meeting the precondition refutes the contract.
    For concrete aggregate-home or large-frame witnesses, prefer `(by decide +kernel)` over
    `(by rfl)` on decidable fault observations (such as `(invoke ...).map (fun _ => ()) = .error f`)
    rather than raw `invoke` equalities mentioning `Memory`. -/
theorem MethodContract.Refuted.of_fault {Input Output : Type}
    {c : MethodContract Input Output} {program : CIL.Program} {method observed : Nat}
    {input : Input} {initial : Memory} {fault : LocatedFault}
    (permitted : c.pre input initial) (definite : fault.fault.definite ≠ false)
    (failed : invoke program observed method (c.args input) initial = .error fault) :
    c.Refuted program method :=
  ⟨input, initial, permitted, .inl ⟨observed, _, failed, definite, trivial⟩⟩

/-- A return outside the footprint or the postcondition refutes the contract.
    For concrete aggregate-home or large-frame witnesses, prefer `(by decide +kernel)` over
    `(by rfl)` on decidable return observations (such as `(invoke ...).map Prod.snd = .ok ...`
    via `invoke_ok_observation_unique`); raw `invoke ... = .ok (final, values)` includes `Memory`,
    which has no `DecidableEq` instance. -/
theorem MethodContract.Refuted.of_return {Input Output : Type}
    {c : MethodContract Input Output} {program : CIL.Program} {method fuel : Nat}
    {input : Input} {initial final : Memory} {values : List Value}
    (permitted : c.pre input initial)
    (ran : invoke program fuel method (c.args input) initial = .ok (final, values))
    (wrong : ¬ (Confined (c.footprint input) initial final ∧
      c.Returns input initial final values)) :
    c.Refuted program method :=
  ⟨input, initial, permitted, .inl ⟨fuel, _, ran, trivial, wrong⟩⟩

/-- A run that exhausts every fuel budget on an input meeting the precondition refutes the
    contract, which promises a return. -/
theorem MethodContract.Refuted.of_diverges {Input Output : Type}
    {c : MethodContract Input Output} {program : CIL.Program} {method : Nat}
    {input : Input} {initial : Memory} (permitted : c.pre input initial)
    (diverges : Diverges program method (c.args input) initial) :
    c.Refuted program method :=
  ⟨input, initial, permitted, .inr diverges⟩

#print axioms MethodContract.Refuted.not_holds
#print axioms MethodContract.Refuted.of_fault
#print axioms MethodContract.Refuted.of_return
#print axioms MethodContract.Refuted.of_diverges

/-- A contract is `Ensures` at each input, with the footprint as part of the postcondition. -/
theorem MethodContract.Holds.ensures {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {method : Nat} (holds : c.Holds program method) (input : Input) :
    Ensures program method (fun args m => args = c.args input ∧ c.pre input m)
      (fun _ initial final values =>
        Confined (c.footprint input) initial final ∧ c.Returns input initial final values) := by
  rintro args initial ⟨rfl, permitted⟩
  exact WP.adequate.mp (holds input initial permitted)

/-- What one invocation of `method` established under contract `c` at `input`: it ran from
    `before` to `final`, returned the encoding of `output`, changed only the footprint and met
    `post`. Proofs select these facts by name, so a fact added here changes no proof. -/
structure CallResult {Input Output : Type} (c : MethodContract Input Output)
    (program : CIL.Program) (method : Nat) (input : Input) (before final : Memory)
    (output : Output) : Prop where
  /-- Some fuel runs the method from `before` to `final`, returning the encoding of `output`. -/
  invoked : ∃ fuel,
    invoke program fuel method (c.args input) before = .ok (final, c.results output)
  /-- Memory that existed in `before` changed only inside the contract's footprint. -/
  framed : Confined (c.footprint input) before final
  /-- The contract's postcondition for `output`. -/
  post : c.post input before final output

/-- Close the goal `Holds` leaves for one input from the final memory and output, named, with the
    invocation, footprint and postcondition they satisfy. -/
theorem MethodContract.Holds.intro {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {method : Nat} {input : Input} {initial : Memory}
    (final : Memory) (output : Output)
    (invoked : ∃ fuel,
      invoke program fuel method (c.args input) initial = .ok (final, c.results output))
    (framed : Confined (c.footprint input) initial final)
    (post : c.post input initial final output) :
    WP (Execution (fun fuel => invoke program fuel method (c.args input) initial))
      (fun result => Confined (c.footprint input) initial result.1 ∧
        c.Returns input initial result.1 result.2) :=
  invoked.elim fun fuel ran => ⟨fuel, (final, c.results output), ran, framed, output, rfl, post⟩

/-- Close the goal a `Holds` proof reaches once stepping has run to a return, using the named
    footprint evidence and the postcondition of `output`. Stepping unfolds the contract's
    projections, so the goal states the required footprint. Give `(output := ..)` where
    the returned values do not determine it, as for a method that returns nothing. -/
theorem MethodContract.Holds.returns {Input Output : Type} {c : MethodContract Input Output}
    {input : Input} {initial final : Memory} {footprint : List (Reference × Nat)}
    {output : Output} (framed : Confined footprint initial final)
    (post : c.post input initial final output) :
    Confined footprint initial final ∧ c.Returns input initial final (c.results output) :=
  ⟨framed, output, rfl, post⟩

/-- The conclusion `Holds` states for one input, as a final memory and output with their
    `CallResult`; the converse of `MethodContract.Holds.intro`. -/
theorem CallResult.of_returned {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {method : Nat} {input : Input} {initial : Memory}
    (returned : WP (Execution (fun fuel => invoke program fuel method (c.args input) initial))
      (fun result => Confined (c.footprint input) initial result.1 ∧
        c.Returns input initial result.1 result.2)) :
    ∃ final output, CallResult c program method input initial final output := by
  obtain ⟨fuel, ⟨final, _⟩, invoked, framed, output, rfl, post⟩ := returned
  exact ⟨final, output, { invoked := ⟨fuel, invoked⟩, framed, post }⟩

/-- What a proved contract establishes for an input meeting `pre`: a final memory and output
    with their `CallResult`. -/
theorem MethodContract.Holds.result {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {method : Nat} (holds : c.Holds program method) (input : Input)
    {initial : Memory} (permitted : c.pre input initial) :
    ∃ final output, CallResult c program method input initial final output :=
  CallResult.of_returned (holds input initial permitted)

#print axioms MethodContract.Holds.intro
#print axioms MethodContract.Holds.returns
#print axioms CallResult.of_returned
#print axioms MethodContract.Holds.result

/-- Compose a fetched call through the callee's contract instead of its body. The
    continuation receives the callee's final memory and typed output with their `CallResult`. -/
theorem run_call_of_contract {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {method pc callee : Nat} {body : CIL.Method} {op : CIL.Instruction}
    {args stack arguments rest : List Value}
    {frame : Frame} {memory updated : Memory} {post : Memory → List Value → Prop}
    (holds : c.Holds program callee) (input : Input)
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped :
      step body op pc args frame stack memory = .ok (.call callee arguments rest updated))
    (encoded : arguments = c.args input) (permitted : c.pre input updated)
    (continuation : ∀ final output,
      CallResult c program callee input updated final output →
      ∃ fuel result returned,
        run program fuel method (pc + 1) args frame (c.results output ++ rest) final =
          .ok (result, returned) ∧
        post result returned) :
    ∃ fuel result returned,
      run program fuel method pc args frame stack memory = .ok (result, returned) ∧
        post result returned := by
  subst encoded
  obtain ⟨final, output, call⟩ := holds.result input permitted
  exact run_call_post methodFound instructionFound stepped call.invoked
    (continuation final output call)

/-- A successful call from a well-formed memory returns a well-formed memory and keeps the static
    world and catalog agreement, whatever the callee's contract states. -/
theorem call_frame_invariants {program : CIL.Program} {method pc callee fuel : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack arguments rest values : List Value}
    {frame : Frame} {memory updated final : Memory}
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped :
      step body op pc args frame stack memory = .ok (.call callee arguments rest updated))
    (formed : memory.WellFormed)
    (invoked : invoke program fuel callee arguments updated = .ok (final, values)) :
    FrameInvariants program memory final := by
  have called :
      ProgramStep program method pc args frame stack memory (.call callee arguments rest updated) :=
    ⟨body, op, methodFound, instructionFound, stepped⟩
  have entered : updated.WellFormed :=
    programStep_preserves_wellFormed_of_frame _ _ _ _ _ _ _ _ formed called rfl
  exact {
    formed := invoke_preserves_wellFormed _ _ _ _ _ _ _ entered invoked
    staticWorld := fun world => invoke_preserves_static_world _ _ _ _ _ _ _ entered
      (programStep_preserves_static_world called formed world) invoked
    classes := fun _ sites consistent => invoke_preserves_classes sites
      (programStep_preserves_classes sites consistent called) invoked }

/-- Compose an arbitrary checked helper postcondition with the frame and allocation evidence
    proved by its invocation. Cell preservation alone does not establish confinement. -/
theorem WP.call_framed {program : CIL.Program} {method pc callee : Nat}
    {body : CIL.Method} {operation : CIL.Instruction} {args stack arguments rest : List Value}
    {frame : Frame} {memory updated : Memory}
    {helperPost post : (Memory × List Value) → Prop}
    (found : program[method]? = some body) (fetched : body.code[pc]? = some operation)
    (stepped : Safety.step body operation pc args frame stack memory =
      .ok (.call callee arguments rest updated))
    (formed : memory.WellFormed)
    (helper : WP (Execution (fun fuel => invoke program fuel callee arguments updated))
      helperPost)
    (suffix : ∀ final values, helperPost (final, values) →
      FrameInvariants program memory final → AllocationExtension updated final →
      WP (Execution (fun fuel =>
        run program fuel method (pc + 1) args frame (values ++ rest) final)) post) :
    WP (Execution (fun fuel => run program fuel method pc args frame stack memory)) post := by
  obtain ⟨fuel, ⟨final, values⟩, invoked, satisfied⟩ := helper
  apply WP.call found fetched stepped ⟨fuel, (final, values), invoked, rfl⟩
  intro after returned same
  cases same
  exact suffix final values satisfied
    (call_frame_invariants found fetched stepped formed invoked)
    (invoke_preserves_caller_allocations _ _ _ _ _ _ _ invoked)

#print axioms WP.call_framed

/-- The `FrameInvariants` a call composed through a contract keeps, from its `CallResult` and
    the step that made the call. -/
theorem CallResult.frame_invariants {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {method pc callee : Nat} {body : CIL.Method} {op : CIL.Instruction}
    {args stack rest : List Value} {frame : Frame} {memory updated final : Memory}
    {input : Input} {output : Output}
    (call : CallResult c program callee input updated final output)
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped :
      step body op pc args frame stack memory = .ok (.call callee (c.args input) rest updated))
    (formed : memory.WellFormed) :
    FrameInvariants program memory final :=
  call.invoked.elim fun _ invoked =>
    call_frame_invariants methodFound instructionFound stepped formed invoked
#print axioms CallResult.frame_invariants

/-- A call composed through a contract from a well-formed memory returns a well-formed memory. -/
theorem CallResult.wellFormed {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {callee : Nat} {input : Input} {initial final : Memory}
    {output : Output} (call : CallResult c program callee input initial final output)
    (formed : initial.WellFormed) : final.WellFormed :=
  call.invoked.elim fun _ invoked => invoke_preserves_wellFormed _ _ _ _ _ _ _ formed invoked

/-- A call composed through a contract preserves `StaticWorldValid` on the program's static
    descriptors. -/
theorem CallResult.staticWorld {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {callee : Nat} {input : Input} {initial final : Memory}
    {output : Output} (call : CallResult c program callee input initial final output)
    (formed : initial.WellFormed)
    (world : StaticWorldValid (programStaticDescriptors program) initial) :
    StaticWorldValid (programStaticDescriptors program) final :=
  call.invoked.elim fun _ invoked =>
    invoke_preserves_static_world _ _ _ _ _ _ _ formed world invoked

#print axioms CallResult.wellFormed
#print axioms CallResult.staticWorld

/-- `run_call_of_contract` from a well-formed memory: the continuation also receives the
    `FrameInvariants` the call keeps from the caller's memory to the callee's final memory. -/
theorem run_call_of_contract_formed {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {method pc callee : Nat} {body : CIL.Method} {op : CIL.Instruction}
    {args stack arguments rest : List Value}
    {frame : Frame} {memory updated : Memory} {post : Memory → List Value → Prop}
    (holds : c.Holds program callee) (input : Input)
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped :
      step body op pc args frame stack memory = .ok (.call callee arguments rest updated))
    (encoded : arguments = c.args input) (permitted : c.pre input updated)
    (formed : memory.WellFormed)
    (continuation : ∀ final output,
      CallResult c program callee input updated final output →
      FrameInvariants program memory final →
      ∃ fuel result returned,
        run program fuel method (pc + 1) args frame (c.results output ++ rest) final =
          .ok (result, returned) ∧
        post result returned) :
    ∃ fuel result returned,
      run program fuel method pc args frame stack memory = .ok (result, returned) ∧
        post result returned := by
  subst encoded
  exact run_call_of_contract holds input methodFound instructionFound stepped rfl permitted
    fun final output call => continuation final output call
      (call.frame_invariants methodFound instructionFound stepped formed)

/-- Successful invocations agree at every fuel, so a computed run refutes a contract. -/
theorem invoke_ok_unique {program : CIL.Program} {method left right : Nat} {args : List Value}
    {memory : Memory} {first second : Memory × List Value}
    (one : invoke program left method args memory = .ok first)
    (other : invoke program right method args memory = .ok second) : first = second := by
  have up := invoke_mono program left right method args memory (.ok first) trivial one
  have down := invoke_mono program right left method args memory (.ok second) trivial other
  rw [Nat.add_comm] at down
  exact Except.ok.inj (up.symm.trans down)

/-- One computed observation of a successful invocation fixes that observation for every fuel
    whose invocation succeeds, so a refutation compares only the observed part, such as the
    returned values. -/
theorem invoke_ok_observation_unique {α : Type} {program : CIL.Program}
    {method fuel witnessFuel : Nat}
    {args : List Value} {memory : Memory} (observe : Memory × List Value → α)
    {outcome : Memory × List Value} {observed : α}
    (witness : (invoke program witnessFuel method args memory).map observe = .ok observed)
    (normal : invoke program fuel method args memory = .ok outcome) :
    observe outcome = observed := by
  cases execution : invoke program witnessFuel method args memory with
  | error fault => simp [execution, Except.map] at witness
  | ok actual =>
    rw [invoke_ok_unique normal execution]
    simpa [execution, Except.map] using witness

theorem Within.refl (entry : Reference × Nat) : Within entry entry :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem Within.trans {inner middle outer : Reference × Nat} (left : Within inner middle)
    (right : Within middle outer) : Within inner outer :=
  ⟨left.1.trans right.1, Nat.le_trans right.2.1 left.2.1, Nat.le_trans left.2.2 right.2.2⟩

/-- A callee confined to fresh frame storage and to entries inside `footprint`, run between a
    frame entry and exit that keep memory below the caller's `nextIdentity`, is confined to
    `footprint` as the caller sees it. -/
theorem Confined.across_frame {footprint inner : List (Reference × Nat)}
    {initial entered final left : Memory}
    (entryBelow : MemoryBelow initial.nextIdentity initial entered)
    (enterGrows : initial.nextIdentity ≤ entered.nextIdentity)
    (framed : Confined inner entered final)
    (exitBelow : MemoryBelow initial.nextIdentity final left)
    (exitGrows : final.nextIdentity ≤ left.nextIdentity)
    (covered : ∀ entry ∈ inner,
      initial.nextIdentity ≤ entry.1.allocation ∨ ∃ outer ∈ footprint, Within entry outer) :
    Confined footprint initial left := by
  have old : ∀ {id}, id < initial.nextIdentity → id < entered.nextIdentity :=
    fun bound => Nat.lt_of_lt_of_le bound enterGrows
  have narrow : ∀ {id offset}, id < initial.nextIdentity → Outside footprint id offset →
      Outside inner id offset := fun bound outside entry member => by
    rcases covered entry member with fresh | ⟨outer, contains, same, start, finish⟩
    · exact Or.inl (by omega)
    · rcases outside outer contains with different | below | above
      · exact Or.inl (same ▸ different)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
  exact ⟨Nat.le_trans enterGrows (Nat.le_trans framed.grows exitGrows),
    fun id bound => (exitBelow.allocations id bound).trans
      ((framed.allocations id (old bound)).trans (entryBelow.allocations id bound)),
    fun id bound offset outside => (exitBelow.cells id bound offset).trans
      ((framed.cells id (old bound) offset (narrow bound outside)).trans
        (entryBelow.cells id bound offset)),
    fun id bound offset => (exitBelow.permissions id bound offset true).trans
      ((framed.writable id (old bound) offset).trans
        (entryBelow.permissions id bound offset true)),
    fun id bound offset outside => (exitBelow.permissions id bound offset false).trans
      ((framed.readable id (old bound) offset (narrow bound outside)).trans
        (entryBelow.permissions id bound offset false)),
    fun id bound offset outside => (exitBelow.slots id bound offset).trans
      ((framed.slots id (old bound) offset (narrow bound outside)).trans
        (entryBelow.slots id bound offset)),
    fun id bound outside => (exitBelow.collections id bound).trans
      ((framed.collections id (old bound) (narrow bound outside)).trans
        (entryBelow.collections id bound))⟩

#print axioms Confined.across_frame

/-- A frame owning arbitrary fresh allocations (such as local homes and `newobj` temporaries)
    confines `callerFootprint` across frame entry and `leaveFrame` when every entry of the
    body's footprint is either fresh or contained within `callerFootprint`. -/
theorem Confined.frame_round_trip_owned {memory entered final : Memory} {frame : Frame}
    {bodyFootprint callerFootprint : List (Reference × Nat)}
    (entryBelow : MemoryBelow memory.nextIdentity memory entered)
    (entryGrows : memory.nextIdentity ≤ entered.nextIdentity)
    (bodyConfined : Confined bodyFootprint entered final)
    (ownedFresh : ∀ id ∈ frame.owned, memory.nextIdentity ≤ id)
    (covered : ∀ entry ∈ bodyFootprint,
      memory.nextIdentity ≤ entry.1.allocation ∨
        ∃ outer ∈ callerFootprint, Within entry outer) :
    Confined callerFootprint memory (leaveFrame frame final) :=
  Confined.across_frame entryBelow entryGrows bodyConfined
    (leaveFrame_preserves_memory_below frame final _ ownedFresh)
    (Nat.le_of_eq (leaveFrame_nextIdentity frame final).symm)
    covered

#print axioms Confined.frame_round_trip_owned

/-- `exported` follows from `internal`: same encodings, weaker pre, covering footprint,
    implied post. -/
structure MethodContract.Refines {Input Output : Type}
    (internal exported : MethodContract Input Output) : Prop where
  args : ∀ input, exported.args input = internal.args input
  results : ∀ out, exported.results out = internal.results out
  pre : ∀ input initial, exported.pre input initial → internal.pre input initial
  footprint : ∀ input initial, exported.pre input initial →
    ∀ entry ∈ internal.footprint input, ∃ outer ∈ exported.footprint input, Within entry outer
  /-- The internal footprint's `Confined` is available, so the exported post may state frame
      facts. -/
  post : ∀ input initial final out, exported.pre input initial →
    Confined (internal.footprint input) initial final →
    internal.post input initial final out → exported.post input initial final out

theorem MethodContract.Refines.refl {Input Output : Type} (c : MethodContract Input Output) :
    c.Refines c :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ permitted => permitted,
    fun _ _ _ entry member => ⟨entry, member, Within.refl entry⟩,
    fun _ _ _ _ _ _ satisfied => satisfied⟩

theorem MethodContract.Refines.trans {Input Output : Type}
    {first middle last : MethodContract Input Output}
    (left : first.Refines middle) (right : middle.Refines last) : first.Refines last where
  args input := (right.args input).trans (left.args input)
  results out := (right.results out).trans (left.results out)
  pre _ _ permitted := left.pre _ _ (right.pre _ _ permitted)
  footprint _ _ permitted entry member := by
    obtain ⟨between, inside, within⟩ := left.footprint _ _ (right.pre _ _ permitted) entry member
    obtain ⟨outer, contains, enclosed⟩ := right.footprint _ _ permitted between inside
    exact ⟨outer, contains, within.trans enclosed⟩
  post _ _ _ _ permitted framed satisfied :=
    right.post _ _ _ _ permitted
      (framed.widen_within (left.footprint _ _ (right.pre _ _ permitted)))
      (left.post _ _ _ _ (right.pre _ _ permitted) framed satisfied)

/-- Derive a contract from a proved one it refines; the method is neither unfolded nor
    executed. -/
theorem MethodContract.Holds.weaken {Input Output : Type}
    {internal exported : MethodContract Input Output}
    {program : CIL.Program} {method : Nat} (holds : internal.Holds program method)
    (refines : internal.Refines exported) : exported.Holds program method := by
  intro input initial permitted
  obtain ⟨fuel, ⟨final, values⟩, invoked, framed, out, encoded, satisfied⟩ :=
    holds input initial (refines.pre _ _ permitted)
  refine ⟨fuel, (final, values), ?_, framed.widen_within (refines.footprint _ _ permitted),
    out, ?_, refines.post _ _ _ _ permitted framed satisfied⟩
  · rw [refines.args]; exact invoked
  · rw [refines.results]; exact encoded

#print axioms Within.trans
#print axioms MethodContract.Refines.trans
#print axioms MethodContract.Holds.weaken
#print axioms Confined.forget_fresh
#print axioms Confined.then_below_since
#print axioms Confined.then_below
#print axioms Confined.write
#print axioms Confined.widen_within
#print axioms Confined.write_within
#print axioms Confined.read_eq
#print axioms Outside.nil
#print axioms Outside.cons
#print axioms Outside.word
#print axioms Outside.of_apart
#print axioms Confined.read_apart
#print axioms Confined.cells_apart
#print axioms run_call_of_contract
#print axioms call_frame_invariants
#print axioms run_call_of_contract_formed
#print axioms invoke_ok_unique
#print axioms invoke_ok_observation_unique

/-- Enters a frame with any interleaving of fitting byte-backed and reference/object/span locals
    (and no parameter homes or opaque vector locals), providing the entered frame, memory,
    `WritableHomes`, caller `MemoryBelow`, and `WellFormed` to the body proof. -/
theorem invoke_exists_of_mixed_entry {program : CIL.Program} {method : Nat} {body : CIL.Method}
    {args : List Value} {memory : Memory} {post : Memory → List Value → Prop}
    (found : program[method]? = some body)
    (checked : args.mapM (checkedValue memory) = .ok args)
    (wellFormed : memory.WellFormed)
    (sameLength : body.localKinds.length = body.locals.length)
    (fits : ∀ pair ∈ body.localKinds.zip body.locals, InitializerFits pair.1 pair.2)
    (parameters : body.parameterHomes = [])
    (opaqueLocals : body.opaqueVectorLocals = [])
    (executed : ∀ frame entered,
      enterFrame body args memory = .ok (frame, entered) →
      WritableHomes entered memory.nextIdentity body.localKinds frame.locals →
      MemoryBelow memory.nextIdentity memory entered →
      entered.WellFormed →
      ∃ fuel result returned,
        run program fuel method 0 args frame [] entered = .ok (result, returned) ∧
          post result returned) :
    ∃ fuel result returned,
      invoke program fuel method args memory = .ok (result, returned) ∧ post result returned := by
  obtain ⟨frame, entered, setup, homes, below, formed⟩ :=
    mixed_frame_setup body sameLength fits parameters opaqueLocals memory args wellFormed
  exact invoke_exists_of_run found checked setup (executed frame entered setup homes below formed)
#print axioms invoke_exists_of_mixed_entry

open Lean Elab Tactic Meta in
/-- Closes a `Memory.WellFormed` goal from a local hypothesis, structure field, or a chain of
    `enterFrame`, `write`, `CallResult`, `EntryMemory`, `LoopFrame`, `FrameInvariants`, and
    `ConstructStorage` facts in context. -/
syntax "cil_well_formed_side" : tactic

open Lean Meta in
/-- The caller facts frame entry carries: each `StaticWorldValid` fact at `callerMem` with its
    name, descriptors and proof, caller well-formedness if available, and valid calls. -/
private def callerEntryEvidence (callerMem : Expr) (skip : FVarId → Bool) :
    MetaM (Array (Name × Expr × Expr) × Option Expr × Array Expr) := do
  let env ← getEnv
  let mut worlds : Array (Name × Expr × Expr) := #[]
  let mut validCalls : Array Expr := #[]
  let mut formed : Option Expr := none
  let entryTargets := #[``StaticWorldValid, ``Memory.WellFormed,
    `CIL.Safety.ValidCall, `CIL.Safety.EntryMemory]
  for decl in ← getLCtx do
    if decl.isImplementationDetail || skip decl.fvarId then continue
    let type := (← instantiateMVars decl.type).consumeMData
    let mut found := #[(decl.userName, decl.toExpr, type)]
    if propTypeMayHaveHead env type entryTargets then
      for (_, subProof, subType) in ← extractByHeadFromProof decl.toExpr type entryTargets do
        unless subType.isForall || subProof == decl.toExpr do
          found := found.push (← mkFreshUserName `entryWorld, subProof, subType)
    for (name, proof, fact) in found do
      if let some #[descriptors, memory] := argumentsOf? fact ``StaticWorldValid 2 then
        if ← exprMemEq memory callerMem then
          worlds := worlds.push (name, descriptors, proof)
      if let some #[memory, _, _] := argumentsOf? fact `CIL.Safety.ValidCall 3 then
        if ← exprMemEq memory callerMem then
          validCalls := validCalls.push proof
          if formed.isNone then
            formed := some (← mkAppM `CIL.Safety.ValidCall.wellFormed #[proof])
      if formed.isSome then continue
      if let some #[memory] := argumentsOf? fact ``Memory.WellFormed 1 then
        if ← exprMemEq memory callerMem then formed := some proof
      else if let some #[_, memory] := argumentsOf? fact `CIL.Safety.EntryMemory 2 then
        if ← exprMemEq memory callerMem then
          formed := some (← mkAppM `CIL.Safety.EntryMemory.wellFormed #[proof])
  return (worlds, formed, validCalls)

open Lean Elab Tactic Meta in
/-- Carry static field bindings from the caller through its entry equation. -/
private def carryEntryFacts (setupId : Ident) : TacticM Unit :=
  withMainContext do
    let some setupDecl := (← getLCtx).findFromUserName? setupId.getId | return
    let setupType := (← instantiateMVars setupDecl.type).consumeMData
    let some (_, lhs, _) := setupType.eq? | return
    let some #[_, _, callerMem] := argumentsOf? lhs ``CIL.Safety.enterFrame 3 | return
    let (callerWorlds, some callerFormed, _) ← callerEntryEvidence callerMem fun _ => false
      | return
    for (wName, descriptors, wProof) in callerWorlds do
      let saved ← saveState
      try
        let proof ← mkAppOptM ``enterFrame_preserves_static_world
          #[some descriptors, none, none, none, none, none,
            some callerFormed, some wProof, some setupDecl.toExpr]
        let proofType ← instantiateMVars (← inferType proof)
        replaceMainGoal [(← addFact (← getMainGoal) wName proofType proof).2]
      catch _ => saved.restore

open Lean Elab Tactic Meta in
/-- Enters a mixed allocating frame via `invoke_exists_of_mixed_entry`, introducing clean
    unshadowed local names so subsequent `prepareStepFacts` and user proofs can refer to them. -/
elab "cil_contract_prepare_allocating" "[" facts:term,* "]" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if (target.find? (·.isConstOf ``CIL.Safety.invoke)).isNone then
    throwError "Not an invoke goal"
  let idx := firstUnusedSuffix (← getLCtx)
    #["frame", "entered", "entrySetup", "entryHomes", "entryBelow", "entryFormed"]
  let frameId := mkIdent (suffixedName idx "frame")
  let enteredId := mkIdent (suffixedName idx "entered")
  let setupId := mkIdent (suffixedName idx "entrySetup")
  let homesId := mkIdent (suffixedName idx "entryHomes")
  let belowId := mkIdent (suffixedName idx "entryBelow")
  let formedId := mkIdent (suffixedName idx "entryFormed")
  evalTactic (← `(tactic|
    cil_strict refine CIL.Safety.invoke_exists_of_mixed_entry
      (by cil_lookup [$[$facts:term],*])
      (by cil_checked_side [$[$facts:term],*])
      (by cil_well_formed_side)
      (by simp [cil_code, CIL.Method.localKinds, CIL.Method.locals, $[$facts:term],*])
      -- Evaluation is linear in the initializer bytes; a symbolic body falls back to `simp`.
      (by first
        | decide +kernel
        | (simp [cil_code, CIL.Method.localKinds, CIL.Method.locals, CIL.Safety.InitializerFits,
            $[$facts:term],*]; try decide))
      (by simp [cil_code, CIL.Method.parameterHomes, $[$facts:term],*])
      (by simp [cil_code, CIL.Method.opaqueVectorLocals, $[$facts:term],*])
      (fun $frameId $enteredId $setupId $homesId $belowId $formedId => ?_)))
  carryEntryFacts setupId

/-- Entry supplies the preserved caller memory and entry lifts without copying an unfolded
    method body into the continuation context. -/
private theorem invoke_with_entry_facts {program : CIL.Program} {method : Nat} {body : CIL.Method}
    {args : List Value} {frame : Frame} {memory entered : Memory}
    {post : Memory → List Value → Prop} (found : program[method]? = some body)
    (checked : args.mapM (checkedValue memory) = .ok args)
    (setup : enterFrame body args memory = .ok (frame, entered))
    (executed : Confined [] memory entered →
      MemoryBelow memory.nextIdentity memory entered →
      (memory.WellFormed → entered.WellFormed) →
      (∀ descriptors, memory.WellFormed → StaticWorldValid descriptors memory →
        StaticWorldValid descriptors entered) →
      ∃ fuel result returned,
        run program fuel method 0 args frame [] entered = .ok (result, returned) ∧
          post result returned) :
    ∃ fuel result returned,
      invoke program fuel method args memory = .ok (result, returned) ∧ post result returned :=
  invoke_exists_of_run found checked setup
    (executed
      (Confined.of_memoryBelow (enterFrame_preserves_caller_memory _ _ _ _ _ setup)
        (enterFrame_fresh _ _ _ _ _ setup).1.next)
      (enterFrame_preserves_caller_memory _ _ _ _ _ setup)
      (fun formed => enterFrame_preserves_wellFormed _ _ _ _ _ formed setup)
      (fun descriptors formed world =>
        enterFrame_preserves_static_world descriptors _ _ _ _ _ formed world setup))
#print axioms invoke_with_entry_facts

open Lean Elab Tactic Meta in
/-- Carry well-formedness, valid calls and static bindings through the lightweight entry lifts
    introduced by `invoke_with_entry_facts`, then drop the temporary lift hypotheses. -/
private def carryEntryLifts (belowId formedLiftId worldLiftId : Ident) : TacticM Unit :=
  withMainContext do
    let lctx ← getLCtx
    let some belowDecl := lctx.findFromUserName? belowId.getId | return
    let some formedLiftDecl := lctx.findFromUserName? formedLiftId.getId | return
    let some worldLiftDecl := lctx.findFromUserName? worldLiftId.getId | return
    let belowType := (← instantiateMVars belowDecl.type).consumeMData
    let some #[_, callerMem, entered] := argumentsOf? belowType ``MemoryBelow 3 | return
    let lifts := #[belowDecl.fvarId, formedLiftDecl.fvarId, worldLiftDecl.fvarId]
    let (callerWorlds, callerFormed?, validCalls) ← callerEntryEvidence callerMem lifts.contains
    if entered.consumeMData.isAppOfArity ``Memory.enterActivation 1 &&
        (← getEnv).contains `CIL.Safety.ValidCall.enterActivation then
      for valid in validCalls do
        let proof ← mkAppM `CIL.Safety.ValidCall.enterActivation #[valid]
        let proofType ← instantiateMVars (← inferType proof)
        replaceMainGoal [(← addFact (← getMainGoal) (← mkFreshUserName `entryValid)
          proofType proof).2]
    if let some callerFormed := callerFormed? then
      let formedPrf := mkApp formedLiftDecl.toExpr callerFormed
      let formedTy ← instantiateMVars (← inferType formedPrf)
      replaceMainGoal [(← addFact (← getMainGoal) (← mkFreshUserName `entryFormed)
        formedTy formedPrf).2]
      for (wName, descriptors, wProof) in callerWorlds do
        let saved ← saveState
        try
          let proof := mkApp3 worldLiftDecl.toExpr descriptors callerFormed wProof
          let proofType ← instantiateMVars (← inferType proof)
          replaceMainGoal [(← addFact (← getMainGoal) wName proofType proof).2]
        catch _ => saved.restore
    let mut g ← getMainGoal
    g ← g.tryClear worldLiftDecl.fvarId
    g ← g.tryClear formedLiftDecl.fvarId
    replaceMainGoal [g]

open Lean Elab Tactic Meta in
/-- Enters a method invocation frame when the goal is not already a `run` goal, trying
    non-allocating entry first and falling back to mixed allocating entry. -/
elab "cil_contract_prepare_entry" "[" facts:term,* "]" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if (target.find? (·.isConstOf ``CIL.Safety.run)).isSome &&
      (target.find? (·.isConstOf ``CIL.Safety.invoke)).isNone then
    return
  let env ← getEnv
  let mut needsEvidence := false
  for declaration in ← getLCtx do
    unless declaration.isImplementationDetail do
      if propTypeMayHaveHead env declaration.type
          #[`CIL.Safety.ValidCall, ``StaticWorldValid, ``Memory.WellFormed] then
        needsEvidence := true
        break
  unless needsEvidence do
    evalTactic (← `(tactic|
      try (first
        | (cil_strict refine CIL.Safety.invoke_exists_of_run
             (by cil_lookup [$[$facts:term],*])
             (by cil_checked_side [$[$facts:term],*])
             (by cil_enter_setup [$[$facts:term],*]) ?_
           try cil_normalize_frame)
        | cil_contract_prepare_allocating [$[$facts:term],*])))
    return
  let confinedId := mkIdent (← mkFreshUserName `entryConfined)
  let belowId := mkIdent (← mkFreshUserName `entryBelow)
  let formedLiftId := mkIdent (← mkFreshUserName `entryFormedLift)
  let worldLiftId := mkIdent (← mkFreshUserName `entryWorldLift)
  evalTactic (← `(tactic|
    try (first
      | (cil_strict refine invoke_with_entry_facts
           (by cil_lookup [$[$facts:term],*])
           (by cil_checked_side [$[$facts:term],*])
           (by cil_enter_setup [$[$facts:term],*])
           (fun $confinedId $belowId $formedLiftId $worldLiftId => ?_)
         try cil_normalize_frame)
      | cil_contract_prepare_allocating [$[$facts:term],*])))
  carryEntryLifts belowId formedLiftId worldLiftId

open Lean Meta in
/-- Extract the active `run` term at the head of a `WP` or existential execution goal in O(1),
    avoiding a full traversal of the postcondition. -/
private def headRunTerm? (target : Expr) : Option Expr :=
  let target := target.consumeMData
  if target.isAppOfArity ``WP 3 then
    let exec := (target.getArg! 1).consumeMData
    if exec.isAppOfArity ``Execution 1 then
      match (exec.getArg! 0).consumeMData with
      | .lam _ _ body _ =>
        let body := body.consumeMData
        if body.isAppOfArity ``CIL.Safety.run 8 then some body else none
      | _ => none
    else none
  else
    let rec peel : Expr → Expr
      | .mdata _ inner => peel inner
      | .app (.app (.const ``Exists _) _) (.lam _ _ body _) => peel body
      | other => other
    let body := (peel target).consumeMData
    let eqTerm := match body.getAppFnArgs with
      | (``And, #[lhs, _]) => lhs.consumeMData
      | _ => body
    match eqTerm.eq? with
    | some (_, lhs, _) =>
      let head := lhs.consumeMData
      if head.isAppOfArity ``CIL.Safety.run 8 then some head else none
    | none => none

open Lean Elab Tactic Meta in
/-- Reduce the program counter of the active `run` in the goal when it is closed arithmetic or a
    decidable `ite`/`dite` (such as `if ¬ 1#32 = 0#32 then 20 else 14` or `if ¬ True then ...`
    after `split`). Returns immediately when the counter is already a numeral. -/
def foldActiveRunPc : TacticM Unit := do
  if (← getGoals).isEmpty then return
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let some execution := headRunTerm? target | return
    let some counter := argument? execution 3 | return
    if counter.hasLooseBVars || (← getNatValue? counter).isSome then return
    if let some value ← (Lean.Meta.evalNat counter).run then
      let folded := mkAppN execution.getAppFn (execution.getAppArgs.set! 3 (mkNatLit value))
      replaceMainGoal [← goal.replaceTargetDefEq
        (target.replace fun term => if term == execution then some folded else none)]
      return
    let hasBranch := (counter.find? fun e =>
      e.isConstOf ``ite || e.isConstOf ``dite).isSome
    unless hasBranch do return
    let saved ← saveState
    try
      let normTac ← `(tactic| simp only [
        BitVec.reduceEq, BitVec.reduceLT, BitVec.reduceULT, BitVec.reduceSLT,
        BitVec.reduceLE, BitVec.reduceULE, BitVec.reduceSLE,
        bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true,
        Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false,
        ite_true, ite_false, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul])
      let { ctx, simprocs, .. } ← mkSimpContext normTac (eraseLocal := false)
      let (res, _) ← simp counter ctx simprocs
      if res.expr == counter then
        saved.restore
        return
      let foldedExec := mkAppN execution.getAppFn (execution.getAppArgs.set! 3 res.expr)
      let newTarget := target.replace fun term =>
        if term == execution then some foldedExec else none
      match res.proof? with
      | none =>
        replaceMainGoal [← goal.replaceTargetDefEq newTarget]
      | some eqProof =>
        let motive ← withLocalDeclD `pc (mkConst ``Nat) fun pcVar => do
          let bodyExec := mkAppN execution.getAppFn (execution.getAppArgs.set! 3 pcVar)
          let body := target.replace fun term =>
            if term == execution then some bodyExec else none
          mkLambdaFVars #[pcVar] body
        let targetEq ← mkCongrArg motive eqProof
        replaceMainGoal [← goal.replaceTargetEq newTarget targetEq]
    catch _ => saved.restore

open Lean Elab Tactic in
/-- Fold a closed arithmetic or decidable `ite`/`dite` program counter in the active `run` goal. -/
elab "cil_fold_run_pc" : tactic => foldActiveRunPc

/-- Opens a contract goal: tidies the stack, folds closed `run` program counters, and for an
    `invoke` goal enters the frame via `invoke_exists_of_run` (or `invoke_exists_of_mixed_entry`
    when the method allocates locals) so stepping can start at pc 0. Used by
    `cil_contract_steps`. -/
macro "cil_contract_prepare" "[" facts:term,* "]" : tactic =>
  `(tactic| (
    -- A contract continuation resumes at `pc + 1` on `results ++ rest` with projected inputs.
    cil_unfold_contracts
    try apply CIL.Safety.WP.adequate.mpr
    cil_fold_run_pc
    try dsimp only [Nat.reduceAdd]
    cil_stack_cleanup
    cil_contract_prepare_entry [$[$facts:term],*]))

/-- One contract step with facts already normalised, selecting the composition rule from the
    fetched opcode. -/
syntax "cil_contract_step_normalized" "[" term,* "]" : tactic

/-- One contract step: normalises `facts` and derives their checked load and store facts, as
    `cil_checked_step` does, then runs `cil_contract_step_normalized`. -/
syntax "cil_contract_step" "[" term,* "]" : tactic

open Lean in
/-- Proved method interfaces available to call stepping across imported modules. -/
initialize contractTheorems : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

open Lean in
/-- Register a theorem whose conclusion is a method contract for its bound callee. -/
initialize registerBuiltinAttribute {
  name := `cil_contract
  descr := "A proved method contract available to checked call composition"
  add := fun name stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    unless kind == .global do throwError "cil_contract must be global"
    let .thmInfo declaration ← getConstInfo name
      | throwError "cil_contract requires a theorem"
    unless declaration.type.getForallBody.isAppOfArity ``CIL.Safety.MethodContract.Holds 5 do
      throwError "cil_contract requires a MethodContract.Holds conclusion"
    modifyEnv fun environment => contractTheorems.addEntry environment name }

open Lean Elab Tactic Meta in
/-- Recognize successful invocation evidence without elaborating unrelated local hypotheses. -/
def cilInvocationEvidence (type : Expr) : Bool :=
  let type := type.consumeMData
  let invocation := fun statement : Expr =>
    statement.eq?.any fun (_, left, _) => left.isAppOf ``CIL.Safety.invoke
  type.isAppOf `CIL.Safety.InvocationCertificate || type.isAppOf ``CIL.Safety.CallResult ||
    invocation type ||
    (type.isAppOfArity ``Exists 2 && match lastArgument? type with
      | some (.lam _ _ body _) => invocation body
      | _ => false)

open Lean Meta in
/-- The memory an invocation fact starts from, when its type states it. -/
def cilInvocationMemory? (type : Expr) : Option Expr :=
  let type := type.consumeMData
  if type.isAppOf `CIL.Safety.InvocationCertificate then type.getAppArgs[3]?
  else if type.isAppOf ``CIL.Safety.CallResult then type.getAppArgs[type.getAppNumArgs - 3]?
  else (type.find? (·.isAppOfArity ``CIL.Safety.invoke 5)).bind (·.getAppArgs[4]?)

open Lean Meta in
/-- Whether invocation evidence that starts from `start` can match a call stepped from `current`.
    Evidence whose start memory `memoriesApart` separates from the call's, such as another
    memory's entered activation, is not tried. -/
def cilStartsAt (current start : Expr) : MetaM Bool := do
  return !(← memoriesApart current.consumeMData start.consumeMData)

open Lean Elab Tactic Meta in
/-- Use supplied or local successful invocation evidence at the fetched call. A local fact that
    starts from another memory variable than the call is not tried, so the results of earlier
    calls in scope cost no step each. -/
def cilContractChild (methodFound instructionFound : Term) (facts : Array Term) : TacticM Unit := do
  let mut candidates := facts
  let current := ((← getMainTarget).find? (·.isAppOfArity ``CIL.Safety.run 8)).bind
    (·.getAppArgs[7]?)
  let supplied ← suppliedHypotheses facts
  for declaration in ← getLCtx do
    unless declaration.isImplementationDetail || supplied.contains declaration.fvarId do
      if cilInvocationEvidence declaration.type then
        let type ← instantiateMVars declaration.type
        let starts ← match current, cilInvocationMemory? type with
          | some current, some start => cilStartsAt current start
          | _, _ => pure true
        if starts then candidates := candidates.push (← Term.exprToSyntax declaration.toExpr)
  for candidate in candidates do
    let saved ← saveState
    try
      let proof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm candidate none
      let type ← instantiateMVars (← inferType proof)
      unless cilInvocationEvidence type do throwError "Not a successful invocation fact"
      let child ← if type.isAppOf `CIL.Safety.InvocationCertificate then
        `(⟨_, ($candidate).1⟩)
        else if type.isAppOf ``CIL.Safety.CallResult then `(($candidate).invoked)
        else if type.isAppOfArity ``Exists 2 then pure candidate
        else `(⟨_, $candidate⟩)
      evalTactic (← `(tactic| (
        cil_strict refine CIL.Safety.run_call_post $methodFound $instructionFound
          (by cil_checked_step_normalized [$facts,*]) $child ?_
        cil_stack_cleanup)))
      return
    catch _ => saved.restore
  throwError "Call requires a proved contract or matching child invocation"

open Lean Meta in
/-- How a contract input of `inputType` is inferred from a call's arguments: whether it is first
    tried as its constructor over fresh fields, and whether that form is tried after a whole
    fresh term fails. A pair is matched field by field. Any other structure, such as a word or a
    reference, is taken whole first, so it appears as the caller wrote it and not as its
    constructor over projections. -/
def cilContractInputForms (inputType : Expr) : MetaM (Bool × Bool) := do
  let type ← whnf inputType
  if type.isAppOfArity ``Prod 2 then return (true, false)
  let some name := type.getAppFn.constName? | return (false, false)
  let .inductInfo info ← getConstInfo name | return (false, false)
  return (false, info.ctors.length == 1)

open Lean Meta in
/-- A fresh contract input whose single constructor, and the pair constructor of each pair inside
    it, is applied to fresh fields, so the encoded call arguments determine every field. -/
partial def cilContractInput (inputType : Expr) : MetaM Expr := do
  let fresh ← mkFreshExprMVar inputType
  let some name := (← whnf inputType).getAppFn.constName? | return fresh
  let .inductInfo info ← getConstInfo name | return fresh
  let [constructorName] := info.ctors | return fresh
  let constructor ← mkConstWithFreshMVarLevels constructorName
  let (arguments, _, result) ← forallMetaTelescopeReducing (← inferType constructor)
  unless ← isDefEq result inputType do return fresh
  let mut fields := #[]
  for h : index in [:arguments.size] do
    let argument := arguments[index]
    let type ← instantiateMVars (← inferType argument)
    if index ≥ info.numParams && (← whnf type).isAppOfArity ``Prod 2 then
      fields := fields.push (← cilContractInput type)
    else fields := fields.push argument
  return mkAppN constructor fields

open Lean Meta in
/-- The names a composed call takes for its final memory, typed output and `CallResult`:
    `called`, `output` and `call`, or with the first suffix `_1`, `_2` that leaves all three
    unused, so one call's names share a suffix. -/
def cilCallNames : MetaM (Ident × Ident × Ident) := do
  let index := firstUnusedSuffix (← getLCtx) #["called", "output", "call"]
  return (mkIdent (suffixedName index "called"), mkIdent (suffixedName index "output"),
    mkIdent (suffixedName index "call"))

open Lean Meta in
/-- Reduce structure projections, `MethodContract.args` and helper definitions producing
    `List Value`, `Value`, `CIL.Value` or `ManagedReference`, without unfolding scalar
    expressions. -/
private partial def reduceContractArgRhs (rhs : Expr) : MetaM Expr := do
  let rhs := (← instantiateMVars rhs).consumeMData
  if rhs.isMVar then return rhs
  if let some reduced ← reduceProj? rhs then
    return ← reduceContractArgRhs reduced
  let fn := rhs.getAppFn
  let args := rhs.getAppArgs
  if let some name := fn.constName? then
    if name == ``CIL.Safety.MethodContract.args then
      let unfolded ← unfoldContractProjections rhs
      if unfolded != rhs then return ← reduceContractArgRhs unfolded
    if let some info ← getProjectionFnInfo? name then
      if info.numParams < args.size then
        let structArg ← reduceContractArgRhs args[info.numParams]!
        let ctorArgs := structArg.getAppArgs
        if let some ctorName := structArg.getAppFn.constName? then
          if ctorName == info.ctorName && info.numParams + info.i < ctorArgs.size then
            let field := ctorArgs[info.numParams + info.i]!
            let trailing := args.extract (info.numParams + 1) args.size
            return ← reduceContractArgRhs (mkAppN field trailing).headBeta
    let ty ← instantiateMVars (← inferType rhs)
    let wrapperType :=
      ty.isAppOf ``List || ty.isConstOf ``CIL.Safety.Value ||
      ty.isConstOf ``CIL.Value || ty.isConstOf ``CIL.Safety.ManagedReference
    if wrapperType then
      if let some (.defnInfo _) := (← getEnv).find? name then
        if let some unfolded ← unfoldDefinition? rhs then
          return ← reduceContractArgRhs unfolded.headBeta
  return rhs

open Lean Meta in
/-- Assign metavariables in `rhs` (an unfolded `c.args input`) directly to the matching
    unreduced subterms of `lhs` (the call's checked arguments), so `rfl` keeps expressions such
    as `BitVec.signExtend` and `ArgumentView.word` folded. -/
private partial def matchContractArgs (lhs rhs : Expr) : MetaM Unit := do
  let lhs := (← instantiateMVars lhs).consumeMData
  let rhs ← reduceContractArgRhs rhs
  if rhs.isMVar then
    let mvarId := rhs.mvarId!
    if !(← mvarId.isAssigned) && (lhs.findMVar? (· == mvarId)).isNone then
      if ← isDefEq (← inferType lhs) (← inferType rhs) then
        mvarId.assign lhs
    return
  let lhsFn := lhs.getAppFn
  let rhsFn := rhs.getAppFn
  let lhsArgs := lhs.getAppArgs
  let rhsArgs := rhs.getAppArgs
  if lhsFn == rhsFn && lhsArgs.size == rhsArgs.size then
    for i in [:lhsArgs.size] do
      matchContractArgs lhsArgs[i]! rhsArgs[i]!

open Lean Meta in
/-- Whether `name` is a non-CIL `Prop` structure whose fields are all non-dependent `Prop`s
    (such as a consumer's `CallingConditions` bundling `ValidCall` and `StaticWorldValid`). -/
private def isSplitPropStructure (name : Name) : MetaM Bool := do
  if name == ``And || name == ``Exists || name == ``Eq || name == `CIL.Safety.ValidCall then
    return false
  if name.getRoot == `CIL then return false
  let env ← getEnv
  let some info := getStructureInfo? env name | return false
  if info.fieldNames.isEmpty then return false
  let some (.inductInfo ind) := env.find? name | return false
  let [ctorName] := ind.ctors | return false
  let some (.ctorInfo ctor) := env.find? ctorName | return false
  forallTelescope ctor.type fun xs _ => do
    if xs.size < ind.numParams + info.fieldNames.size then return false
    for i in [ind.numParams : xs.size] do
      let fType ← inferType xs[i]!
      if !(← isProp fType) then return false
    return true

/-- Default recursion depth for `checkEqBounded` structural equality checks. -/
private def checkEqDefaultDepth : Nat := 24

/-- Raw heartbeat cap (100 user heartbeats) for bounded `.default` `isDefEq` checks in
    `checkEqBounded`, keeping mismatched `BitVec.append` / `numberBytes` and expensive closed
    payload comparisons fast-failing. -/
private def checkEqDefEqHeartbeats : Nat := 100000

open Lean Meta in
/-- Structural equality check that avoids `.default` `whnf` blowup on mismatched `BitVec.append` /
    `words` / `numberBytes` terms: checks pointer equality, `.reducible` `isDefEq`, a bounded
    `.default` `isDefEq` at the outermost call and on closed ground subterms (`!hasFVar`), and
    recurses across matching head applications to pinpoint the first differing non-proof subterm
    (`some (actual, expected)`). Returns `none` when both sides match. -/
private partial def checkEqBounded (lhs rhs : Expr) (depth : Nat := checkEqDefaultDepth) :
    MetaM (Option (Expr × Expr)) := do
  let lhs := lhs.consumeMData
  let rhs := rhs.consumeMData
  if lhs == rhs then return none
  if ← withReducible (withNewMCtxDepth (isDefEq lhs rhs)) then return none
  let rec boundedDefEq (l r : Expr) : MetaM Bool := do
    let saved ← saveState
    tryCatchRuntimeEx
      (withTheReader Core.Context (fun ctx => { ctx with
        maxHeartbeats :=
          if ctx.maxHeartbeats == 0 then checkEqDefEqHeartbeats
          else min ctx.maxHeartbeats checkEqDefEqHeartbeats }) do
        Core.withCurrHeartbeats <| withNewMCtxDepth (isDefEq l r))
      (fun _ => do
        saved.restore
        pure false)
  let blockedRoots : Array Name := #[
    `CIL, `BitVec, `Nat, `Int, `List, `Array, `Fin, `UInt8, `UInt16, `UInt32, `UInt64, `USize,
    `Bool, `Option, `Except, `Prod, `PProd, `Sigma, `HAdd, `HSub, `HMul, `HDiv, `HMod,
    `HAppend, `HShiftLeft, `HShiftRight, `HAnd, `HOr, `HXor, `Add, `Sub, `Mul, `Div, `Mod,
    `GetElem, `GetElem?, `OfNat, `Decidable, `Eq, `Ne, `LT, `LE, `BEq]
  let closed := !lhs.hasFVar && !rhs.hasFVar && !lhs.hasMVar && !rhs.hasMVar
  if closed then
    if ← boundedDefEq lhs rhs then return none
    return some (lhs, rhs)
  if depth == 0 then return some (lhs, rhs)
  let lhsW := (← withReducible (whnf lhs)).consumeMData
  let rhsW := (← withReducible (whnf rhs)).consumeMData
  if lhsW == rhsW then return none
  if !lhsW.hasFVar && !rhsW.hasFVar && !lhsW.hasMVar && !rhsW.hasMVar then
    if ← boundedDefEq lhsW rhsW then return none
    return some (lhsW, rhsW)
  let fnL := lhsW.getAppFn.consumeMData
  let fnR := rhsW.getAppFn.consumeMData
  if fnL == fnR then
    let argsL := lhsW.getAppArgs
    let argsR := rhsW.getAppArgs
    if argsL.size == argsR.size && argsL.size > 0 then
      let mut firstDiff : Option (Expr × Expr) := none
      for i in [:argsL.size] do
        let aL := argsL[i]!
        let aR := argsR[i]!
        if aL == aR then continue
        if (← try isProof aL catch _ => pure false) then continue
        if let some diff ← checkEqBounded aL aR (depth - 1) then
          firstDiff := some diff
          break
      match firstDiff with
      | none => return none
      | some diff =>
        -- Do not unfold blocked framework/data heads (`CIL.Safety.read`, `numberBytes`, `BitVec`,
        -- shifts) on mismatched arguments; allow consumer wrappers (such as unused-arg helpers).
        let isBlocked := match fnL.constName? with
          | some c => blockedRoots.contains c.getRoot
          | none => false
        if !isBlocked && depth == checkEqDefaultDepth then
          if ← boundedDefEq lhsW rhsW then return none
        return some diff
  else if depth > 1 then
    let rec unfoldWrapper? (e : Expr) : MetaM (Option Expr) := do
      let some c := e.getAppFn.constName? | return none
      if blockedRoots.contains c.getRoot then return none
      let env ← getEnv
      let some (.defnInfo info) := env.find? c | return none
      if info.value.getUsedConstants.contains c then return none
      let some u ← unfoldDefinition? e | return none
      let u := u.headBeta.consumeMData
      if u == e then return none
      return some u
    if let some uL ← unfoldWrapper? lhsW then
      return ← checkEqBounded uL rhsW (depth - 1)
    if let some uR ← unfoldWrapper? rhsW then
      return ← checkEqBounded lhsW uR (depth - 1)
  if depth == checkEqDefaultDepth then
    let skipOuterDefEq (fn : Expr) : Bool := match fn.constName? with
      | some c =>
        c == ``CIL.Safety.read || c == ``CIL.Safety.access || c == ``CIL.Safety.form ||
        c == ``CIL.Safety.step || c == ``CIL.Safety.numberBytes ||
        c.getRoot == `HShiftLeft || c.getRoot == `HShiftRight || c.getRoot == `BitVec
      | none => false
    if !skipOuterDefEq fnL && !skipOuterDefEq fnR then
      if ← boundedDefEq lhsW rhsW then return none
  return some (lhsW, rhsW)

open Lean Meta in
/-- Reduce literal `Prod.fst`/`Prod.snd` redexes on `Prod.mk` without unfolding inner payloads. -/
private partial def cleanProdProjs (e : Expr) : Expr :=
  if (e.find? fun s => s.isProj || s.isConstOf ``Prod.fst || s.isConstOf ``Prod.snd).isNone then
    e
  else match e with
  | .mdata d x => .mdata d (cleanProdProjs x)
  | .proj ``Prod 0 x =>
    let x' := cleanProdProjs x
    match x'.consumeMData.getAppFnArgs with
    | (``Prod.mk, #[_, _, a, _]) => a
    | _ => .proj ``Prod 0 x'
  | .proj ``Prod 1 x =>
    let x' := cleanProdProjs x
    match x'.consumeMData.getAppFnArgs with
    | (``Prod.mk, #[_, _, _, b]) => b
    | _ => .proj ``Prod 1 x'
  | .proj s i x => .proj s i (cleanProdProjs x)
  | .app fn arg =>
    let fn' := cleanProdProjs fn
    let arg' := cleanProdProjs arg
    let rebuilt := Expr.app fn' arg'
    match rebuilt.getAppFnArgs with
    | (``Prod.fst, #[_, _, p]) =>
      match p.consumeMData.getAppFnArgs with
      | (``Prod.mk, #[_, _, a, _]) => a
      | _ => rebuilt
    | (``Prod.snd, #[_, _, p]) =>
      match p.consumeMData.getAppFnArgs with
      | (``Prod.mk, #[_, _, _, b]) => b
      | _ => rebuilt
    | _ => rebuilt
  | .lam n ty b bi => .lam n (cleanProdProjs ty) (cleanProdProjs b) bi
  | .forallE n ty b bi => .forallE n (cleanProdProjs ty) (cleanProdProjs b) bi
  | .letE n ty v b nd => .letE n (cleanProdProjs ty) (cleanProdProjs v) (cleanProdProjs b) nd
  | _ => e

open Lean Meta in
/-- Close a precondition conjunct by `True.intro` or a matching local hypothesis, filtering by the
    proposition or equality LHS head constant before running `isDefEq` so `access`/`read`/`form`
    are never unfolded against unrelated equalities. -/
private def closeConjunctByHead (mvar : MVarId) : MetaM Bool :=
  mvar.withContext do
    let target ← instantiateMVars (← mvar.getType)
    let target := target.consumeMData
    if target.isConstOf ``True then
      mvar.assign (mkConst ``True.intro)
      return true
    let targetHead? := match target.eq? with
      | some (_, lhs, _) => lhs.consumeMData.getAppFn.constName?
      | none => target.getAppFn.constName?
    let targetMemRef? : Option (Expr × Expr) ← match target.eq? with
      | some (_, lhs, _) =>
        let l := lhs.consumeMData
        if l.isAppOfArity ``CIL.Safety.read 4 || l.isAppOfArity ``CIL.Safety.access 5 ||
            l.isAppOfArity ``CIL.Safety.form 2 then
          let tMem := (← withReducible (whnf l.getAppArgs[0]!)).consumeMData
          let tRef := (← withReducible (whnf l.getAppArgs[1]!)).consumeMData
          pure (some (tMem, tRef))
        else pure none
      | none => pure none
    let lctx ← getLCtx
    for step in [:lctx.numIndices] do
      let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
      if decl.isImplementationDetail then continue
      let dType := (← instantiateMVars decl.type).consumeMData
      let dHead? := match dType.eq? with
        | some (_, lhs, _) => lhs.consumeMData.getAppFn.constName?
        | none => dType.getAppFn.constName?
      if targetHead?.isSome && dHead?.isSome && targetHead? != dHead? then
        continue
      if let some (tMemC, tRefC) := targetMemRef? then
        let some (_, dlhs, _) := dType.eq? | continue
        let dl := dlhs.consumeMData
        if dl.getAppNumArgs < 2 then continue
        let dMem := dl.getAppArgs[0]!.consumeMData
        let dRef := dl.getAppArgs[1]!.consumeMData
        -- Reject distinct non-let memory or reference variables before `isDefEq`, so `read`,
        -- `access`, and `form` never unfold against unrelated operations.
        if tMemC.isFVar && dMem.isFVar && tMemC != dMem then
          if !(← tMemC.fvarId!.isLetVar) && !(← dMem.fvarId!.isLetVar) then continue
        if tRefC.isFVar && dRef.isFVar && tRefC != dRef then
          if !(← tRefC.fvarId!.isLetVar) && !(← dRef.fvarId!.isLetVar) then continue
      let savedRed ← saveState
      if dType == target || (← withReducible (isDefEq dType target)) then
        mvar.assign decl.toExpr
        return true
      savedRed.restore
      -- Guard `.default` `isDefEq` on mismatched equality operands (`numberBytes`, shifts, words).
      if let (some (_, dLhs, dRhs), some (_, tLhs, tRhs)) := (dType.eq?, target.eq?) then
        if !dLhs.hasMVar && !tLhs.hasMVar && (← checkEqBounded dLhs tLhs).isSome then continue
        if !dRhs.hasMVar && !tRhs.hasMVar && (← checkEqBounded dRhs tRhs).isSome then continue
      let saved ← saveState
      if ← isDefEq dType target then
        mvar.assign decl.toExpr
        return true
      saved.restore
    return false

open Lean Meta in
/-- Unfold `MethodContract.pre` and consumer `Prop` wrappers, recursively splitting every `And`
    goal and `Prop` structure into atomic conjuncts without calling `whnf` or unfiltered
    `assumptionCore` on atomic CIL predicates. -/
private partial def splitAndGoals (goals : List MVarId) : MetaM (List MVarId) := do
  let isAtomic (t : Expr) : Bool :=
    let head := t.consumeMData.getAppFn
    t.isForall ||
    head.isConstOf `CIL.Safety.StaticWorldValid ||
    head.isConstOf `CIL.Safety.StaticRegistryValid ||
    head.isConstOf `CIL.Safety.ValidCall ||
    head.isConstOf ``Memory.WellFormed ||
    head.isConstOf ``Eq ||
    head.isConstOf ``Ne ||
    head.isConstOf ``Not ||
    head.isConstOf ``Or ||
    head.isConstOf ``CIL.Safety.Apart ||
    head.isConstOf ``CIL.Safety.WordsDisjoint ||
    head.isConstOf ``CIL.Safety.Outside ||
    head.isConstOf ``List.Pairwise ||
    head.isConstOf `CIL.Safety.WritableHomes ||
    head.isConstOf `CIL.Safety.CompleteWritableHomes ||
    head.isConstOf ``LT.lt ||
    head.isConstOf ``LE.le
  let mut out : List MVarId := []
  for goal in goals do
    let initialTarget ← goal.withContext do
      pure (← instantiateMVars (← goal.getType)).consumeMData
    if initialTarget.isConstOf ``True then
      goal.assign (mkConst ``True.intro)
      continue
    if isAtomic initialTarget then
      out := out ++ [goal]
      continue
    if ← closeConjunctByHead goal then continue
    let raw ← goal.withContext do
      let t := (← instantiateMVars (← goal.getType)).consumeMData
      let mut r ← reduceContractPreType t
      if r.getAppFn.isProj then
        if let some u ← reduceProj? r.getAppFn then
          r := (mkAppN u r.getAppArgs).headBeta.consumeMData
          r ← reduceContractPreType r
      pure r
    if raw.isConstOf ``True then
      goal.assign (mkConst ``True.intro)
      continue
    let goal' ← goal.replaceTargetDefEq raw
    if isAtomic raw then
      out := out ++ [goal']
      continue
    if ← closeConjunctByHead goal' then continue
    if raw.isAppOfArity ``And 2 then
      let subgoals ← goal'.apply (mkConst ``And.intro)
      out := out ++ (← splitAndGoals subgoals)
    else if let .const structName levels := raw.getAppFn then
      if ← isSplitPropStructure structName then
        let some (.inductInfo ind) := (← getEnv).find? structName | out := out ++ [goal']; continue
        let [ctorName] := ind.ctors | out := out ++ [goal']; continue
        let subgoals ← goal'.apply (mkConst ctorName levels)
        out := out ++ (← splitAndGoals subgoals)
      else
        let target ← goal'.withContext do withTransparency .reducible (whnf raw)
        let goal'' ← goal'.replaceTargetDefEq target
        if target.isConstOf ``True then
          goal''.assign (mkConst ``True.intro)
        else if target.isAppOfArity ``And 2 then
          if ← closeConjunctByHead goal'' then continue
          let subgoals ← goal''.apply (mkConst ``And.intro)
          out := out ++ (← splitAndGoals subgoals)
        else if let .const sn lvls := target.getAppFn then
          if ← isSplitPropStructure sn then
            if ← closeConjunctByHead goal'' then continue
            let some (.inductInfo ind) := (← getEnv).find? sn | out := out ++ [goal'']; continue
            let [ctorName] := ind.ctors | out := out ++ [goal'']; continue
            let subgoals ← goal''.apply (mkConst ctorName lvls)
            out := out ++ (← splitAndGoals subgoals)
          else out := out ++ [goal'']
        else out := out ++ [goal'']
    else
      let target ← goal'.withContext do withTransparency .reducible (whnf raw)
      let goal'' ← goal'.replaceTargetDefEq target
      if target.isConstOf ``True then
        goal''.assign (mkConst ``True.intro)
      else if target.isAppOfArity ``And 2 then
        if ← closeConjunctByHead goal'' then continue
        let subgoals ← goal''.apply (mkConst ``And.intro)
        out := out ++ (← splitAndGoals subgoals)
      else
        out := out ++ [goal'']
  return out

/-- Every nonempty subinterval of an admitted byte access is itself accessible. -/
theorem access_slice {memory : Memory} {reference : Reference} {width alignment : Nat}
    {writing : Bool} (formed : memory.WellFormed)
    (admitted : access memory reference width alignment writing = .ok ())
    (offset count : Nat) (positive : 0 < count) (within : offset + count ≤ width) :
    access memory { reference with offset := reference.offset + offset } count 1 writing =
      .ok () := by
  obtain ⟨_, ready⟩ := access_requirements admitted
  exact (ready.slice formed offset count positive within).access

#print axioms access_slice

/-- Every nonempty prefix of an admitted byte access is accessible at its base reference. -/
theorem access_slice_zero {memory : Memory} {reference : Reference} {width alignment : Nat}
    {writing : Bool} (formed : memory.WellFormed)
    (admitted : access memory reference width alignment writing = .ok ())
    (count : Nat) (positive : 0 < count) (within : count ≤ width) :
    access memory reference count 1 writing = .ok () := by
  simpa only [Nat.add_zero] using
    access_slice formed admitted 0 count positive (by simpa only [Nat.zero_add] using within)

#print axioms access_slice_zero

open Lean Meta in
/-- Split a natural-number expression `e` into a base expression and a summed constant offset. -/
private partial def splitNatOffset (e : Expr) : MetaM (Expr × Nat) := do
  let eC := e.consumeMData
  let addPair? :=
    if let some #[_, _, _, _, lhs, rhs] := argumentsOf? eC ``HAdd.hAdd 6 then
      some (lhs, rhs)
    else if let some #[lhs, rhs] := argumentsOf? eC ``Nat.add 2 then
      some (lhs, rhs)
    else none
  if let some (lhs, rhs) := addPair? then
    if let some n ← getNatValue? (← whnf rhs) then
      let (base, acc) ← splitNatOffset lhs
      return (base, acc + n)
    if let some n ← getNatValue? (← whnf lhs) then
      let (base, acc) ← splitNatOffset rhs
      return (base, acc + n)
  return (eC, 0)

open Lean Meta in
/-- Match `targetRef` against `baseRef` at a constant byte offset `delta`, returning
    `some (delta, isExactRef)` when `targetRef` is `baseRef` (`0, true`) or
    `{ baseRef with offset := baseRef.offset + delta }` (`delta, false`). -/
private def matchViewOffset (baseRef targetRef : Expr) : MetaM (Option (Expr × Bool)) := do
  if ← withNewMCtxDepth (isDefEq targetRef baseRef) then
    return some (mkNatLit 0, true)
  let baseW ← whnf baseRef
  let targetW ← whnf targetRef
  let (baseAlloc, baseOff) := match argumentsOf? baseW ``Reference.mk 2 with
    | some #[a, o] => (a, o)
    | _ => (mkApp (mkConst ``Reference.allocation) baseRef,
            mkApp (mkConst ``Reference.offset) baseRef)
  let some #[targetAlloc, targetOff] := argumentsOf? targetW ``Reference.mk 2 | return none
  unless ← withNewMCtxDepth (isDefEq targetAlloc baseAlloc) do return none
  let (tBase, tOff) ← splitNatOffset targetOff
  let (bBase, bOff) ← splitNatOffset baseOff
  if (← withNewMCtxDepth (isDefEq tBase bBase)) && bOff ≤ tOff then
    return some (mkNatLit (tOff - bOff), false)
  let tOffC := targetOff.consumeMData
  if let some #[_, _, _, _, lhs, rhs] := argumentsOf? tOffC ``HAdd.hAdd 6 then
    if ← withNewMCtxDepth (isDefEq lhs baseOff) then
      return some (rhs, false)
  else if let some #[lhs, rhs] := argumentsOf? tOffC ``Nat.add 2 then
    if ← withNewMCtxDepth (isDefEq lhs baseOff) then
      return some (rhs, false)
  return none

open Lean Meta in
/-- Reduce a `Confined` footprint expression lightly without unfolding unrelated terms. -/
private def reduceContractFootprint (fp : Expr) : MetaM Expr := do
  let mut e := fp.consumeMData
  if e.isAppOf ``List.nil || e.isAppOf ``List.cons then return e
  e := (← withTransparency .reducible (whnf e)).consumeMData
  if e.isAppOf ``List.nil || e.isAppOf ``List.cons then return e
  for _ in [:4] do
    if e.isAppOf ``List.nil || e.isAppOf ``List.cons then break
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if fn.isConstOf ``MethodContract.footprint && args.size ≥ 3 then
      let mut c := args[2]!.consumeMData
      for _ in [:4] do
        if c.isAppOf ``MethodContract.mk then break
        match ← unfoldDefinition? c with
        | some cu => c := cu.headBeta.consumeMData
        | none => break
      let e' := mkAppN fn (args.set! 2 c)
      e := (← withTransparency .reducible (whnf e')).headBeta.consumeMData
    else if let .proj ``MethodContract idx structExpr := fn then
      let mut c := structExpr.consumeMData
      for _ in [:4] do
        if c.isAppOf ``MethodContract.mk then break
        match ← unfoldDefinition? c with
        | some cu => c := cu.headBeta.consumeMData
        | none => break
      let e' := mkAppN (.proj ``MethodContract idx c) args
      e := (← withTransparency .reducible (whnf e')).headBeta.consumeMData
    else
      match ← unfoldDefinition? e with
      | some u =>
        let u := u.headBeta.consumeMData
        if u == e then break
        e := u
      | none => break
  return (← withTransparency .reducible (whnf e)).consumeMData

open Lean Meta in
/-- Normalize a list expression to concrete `(pos, elem)` entries, returning `none` if an abstract
    tail remains. -/
private def normalizedListEntries? (e : Expr) : MetaM (Option (Array (Nat × Expr))) := do
  let (items, tail?) ← peelListPrefix e
  if tail?.isSome then return none
  return some (items.mapIdx fun i item => (i, item))

open Lean Meta in
/-- Extract `(whProof, hMem, lower, slots)` from a `WritableHomes`, `CompleteWritableHomes`,
    `NumericHomes`, `LoopFrame`, or `bind_entry` `Checked` structure. When `mem?` is `some mem`,
    requires `hMem` to match `mem`. -/
private def writableHomesFromPair? (proof type : Expr) (mem? : Option Expr := none) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let env ← getEnv
  let dt := type.consumeMData
  let matchesMem (hMem : Expr) : MetaM Bool := match mem? with
    | none => pure true
    | some mem => exprMemEq hMem mem
  if let some #[hMem, lower, _, slots] := argumentsOf? dt `CIL.Safety.WritableHomes 4 then
    if ← matchesMem hMem then return some (proof, hMem, lower, slots)
  else if let some #[hMem, lower, _, slots] :=
      argumentsOf? dt `CIL.Safety.CompleteWritableHomes 4 then
    if (← matchesMem hMem) && env.contains `CIL.Safety.CompleteWritableHomes.writable then
      return some (← mkAppM `CIL.Safety.CompleteWritableHomes.writable #[proof], hMem, lower, slots)
  else if let some #[hMem, lower, _, slots] := argumentsOf? dt `CIL.Safety.NumericHomes 4 then
    if (← matchesMem hMem) && env.contains `CIL.Safety.NumericHomes.writable then
      return some (← mkAppM `CIL.Safety.NumericHomes.writable #[proof], hMem, lower, slots)
  else if let some #[_, callerMem, fMem, _, slots, _] :=
      argumentsOf? dt `CIL.Safety.LoopFrame 6 then
    if (← matchesMem fMem) && env.contains `CIL.Safety.LoopFrame.homes then
      let lower := mkApp (mkConst ``Memory.nextIdentity) callerMem
      return some (← mkAppM `CIL.Safety.LoopFrame.homes #[proof], fMem, lower, slots)
  else if let .const structName levels := dt.getAppFn then
    let whName := structName ++ `writableHomes
    if env.contains whName then
      try
        let app := mkAppN (mkConst whName levels) (dt.getAppArgs.push proof)
        let appType := (← instantiateMVars (← inferType app)).consumeMData
        if let some #[hMem, lower, _, slots] := argumentsOf? appType `CIL.Safety.WritableHomes 4
            then
          if ← matchesMem hMem then return some (app, hMem, lower, slots)
      catch _ => pure ()
    else if let some fieldName := findStructFieldByHead? env structName `CIL.Safety.WritableHomes
        then
      try
        let proj ← mkProjection proof fieldName
        let pType := (← instantiateMVars (← inferType proj)).consumeMData
        if let some #[hMem, lower, _, slots] := argumentsOf? pType `CIL.Safety.WritableHomes 4 then
          if ← matchesMem hMem then return some (proj, hMem, lower, slots)
      catch _ => pure ()
    else if let some fieldName :=
        findStructFieldByHead? env structName `CIL.Safety.CompleteWritableHomes then
      try
        let proj ← mkProjection proof fieldName
        let pType := (← instantiateMVars (← inferType proj)).consumeMData
        if let some #[hMem, lower, _, slots] :=
            argumentsOf? pType `CIL.Safety.CompleteWritableHomes 4 then
          if (← matchesMem hMem) && env.contains `CIL.Safety.CompleteWritableHomes.writable then
            return some (← mkAppM `CIL.Safety.CompleteWritableHomes.writable #[proj],
              hMem, lower, slots)
      catch _ => pure ()
  return none

open Lean Meta in
/-- Extract `(caller, entered, setupProof)` from an `enterFrame` equality expression. -/
private def extractEnterSetupPair? (proof type : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let some (_, lhs, rhs) := type.consumeMData.eq? | return none
  let some #[_, _, caller] := argumentsOf? lhs ``enterFrame 3 | return none
  let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 | return none
  let some #[_, _, _, entered] := argumentsOf? (← whnfR pair) ``Prod.mk 4 | return none
  return some (caller, entered, proof)

open Lean Meta in
/-- Return `false` when `contract` is a concrete `MethodContract.mk` definition whose `post` body
    only equates its output parameter (not `Memory`) or asserts `True`, so `collectUnpackedHyps`
    can skip unpacking pure scalar helper postconditions across long call chains. -/
private partial def contractPostMayMentionPreFacts (env : Environment) (contract : Expr) : Bool :=
  let rec peelLam : Expr → Expr
    | .mdata _ e => peelLam e
    | .lam _ _ b _ => peelLam b
    | e => e
  let rec isPureOutputClause (e : Expr) : Bool :=
    let e := e.consumeMData
    if e.isConstOf ``True then true
    else if let some #[l, r] := argumentsOf? e ``And 2 then
      isPureOutputClause l && isPureOutputClause r
    else match e.eq? with
      | some (ty, lhs, rhs) =>
        let tyC := ty.consumeMData
        let lhsC := lhs.consumeMData
        lhsC.isBVar && lhsC.bvarIdx! == 0 &&
          !tyC.isConstOf ``CIL.Safety.Memory &&
          (rhs.find? fun s => s.isConstOf `CIL.Safety.ArgumentView.word).isNone
      | none => false
  let body? := match contract.consumeMData.getAppFn.consumeMData with
    | .const nm _ => match env.find? nm with
      | some (.defnInfo info) => some (peelLam info.value)
      | _ => none
    | _ => some (peelLam contract)
  match body? with
  | some body =>
    if let some #[_, _, _, _, _, _, postFn] :=
        argumentsOf? body.consumeMData ``CIL.Safety.MethodContract.mk 7 then
      !isPureOutputClause (peelLam postFn)
    else true
  | none => true

open Lean Meta in
/-- Expand local hypotheses newest-first into `(proof, type)` pairs, recursively projecting `And`,
    `MethodContract.pre`, consumer `Prop` wrappers and structures (`isSplitPropStructure`),
    `CallResult` (`framed` and relevant `post`), and `bind_entry` `Checked` fields without calling
    `whnf` on arbitrary declarations. -/
private partial def collectUnpackedHyps : MetaM (Array (Expr × Expr)) := do
  let env ← getEnv
  let isDataTypeHead (nm : Name) : Bool :=
    nm == ``CIL.Safety.Memory || nm == ``CIL.Safety.Reference || nm == ``Nat ||
    nm == ``BitVec || nm == ``Bool || nm == ``CIL.Program || nm == ``CIL.Method ||
    nm == ``CIL.Safety.Frame || nm == ``List || nm == ``Option || nm == ``CIL.Safety.Value ||
    nm == ``CIL.Value || nm == `CIL.Safety.ArgumentView || nm == `CIL.Safety.SpanView ||
    nm == `CIL.Safety.ArrayView || nm == ``CIL.Safety.LocalSlot || nm == ``CIL.Safety.Allocation ||
    nm == ``CIL.Safety.ManagedReference || nm == ``Fin || nm == ``String || nm == ``Prod ||
    nm == ``Unit || nm == ``PUnit || nm == ``Int || nm == ``UInt64 || nm == ``UInt32 ||
    nm == ``CIL.LocalKind || nm == ``CIL.Instruction || nm == ``CIL.Safety.MethodContract
  let isAtomicPropHead (nm : Name) : Bool :=
    nm == ``Eq || nm == ``Ne || nm == ``Not || nm == ``Or || nm == ``True || nm == ``False ||
    nm == ``LT.lt || nm == ``LE.le || nm == ``Exists || nm == ``List.Pairwise ||
    nm == ``Membership.mem || nm == ``Memory.WellFormed ||
    nm == ``CIL.Safety.StaticWorldValid || nm == `CIL.Safety.StaticRegistryValid ||
    nm == `CIL.Safety.ValidCall || nm == `CIL.Safety.WritableHomes ||
    nm == `CIL.Safety.CompleteWritableHomes || nm == `CIL.Safety.NumericHomes ||
    nm == `CIL.Safety.LoopFrame || nm == `CIL.Safety.EntryMemory ||
    nm == `CIL.Safety.EntryHome || nm == `CIL.Safety.NumericEntryHome ||
    nm == ``CIL.Safety.MemoryBelow || nm == `CIL.Safety.AccessBelow ||
    nm == ``CIL.Safety.Confined || nm == ``CIL.Safety.Apart ||
    nm == ``CIL.Safety.WordsDisjoint || nm == ``CIL.Safety.Outside ||
    nm == `CIL.Safety.LocalSnapshots || nm == `CIL.Safety.WordSnapshots ||
    nm == ``CIL.Safety.FrameInvariants || nm == `CIL.Safety.ConstructStorage ||
    nm == ``CIL.Safety.MethodContract.Holds
  let mut out : Array (Expr × Expr) := #[]
  let rec visit (proof type : Expr) (depth : Nat) (acc : Array (Expr × Expr)) :
      MetaM (Array (Expr × Expr)) := do
    let dt := (← instantiateMVars type).consumeMData
    if let .const headNm _ := dt.getAppFn then
      if isDataTypeHead headNm then return acc
    let mut acc := acc.push (proof, dt)
    if depth == 0 then return acc
    if let .forallE _ dom body _ := dt then
      if body.consumeMData.isAppOfArity `CIL.Safety.LoopFrame 6 then
        let nilFp := mkApp (mkConst ``List.nil [Level.zero])
          (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Reference) (mkConst ``Nat))
        if ← withNewMCtxDepth (isDefEq dom (← inferType nilFp)) then
          let instProof := mkApp proof nilFp
          let instTy := (body.instantiate1 nilFp).consumeMData
          acc ← visit instProof instTy (depth - 1) acc
      return acc
    if let some #[left, right] := argumentsOf? dt ``And 2 then
      acc ← visit (mkApp3 (mkConst ``And.left) left right proof) left depth acc
      acc ← visit (mkApp3 (mkConst ``And.right) left right proof) right depth acc
      return acc
    if let some #[_, _, contract, _, _, _, _, _, _] := argumentsOf? dt ``CIL.Safety.CallResult 9
        then
      try
        let framed ← mkAppM ``CIL.Safety.CallResult.framed #[proof]
        acc := acc.push (framed, (← instantiateMVars (← inferType framed)).consumeMData)
        if contractPostMayMentionPreFacts env contract then
          let post ← mkAppM ``CIL.Safety.CallResult.post #[proof]
          let postTy := cleanProdProjs
            (← reduceContractPostType (← instantiateMVars (← inferType post)))
          let typedPost := mkApp2 (mkConst ``id [Level.zero]) postTy post
          acc ← visit typedPost postTy (depth - 1) acc
      catch _ => pure ()
      return acc
    if dt.isAppOf ``MethodContract.pre || dt.getAppFn.isProj then
      try
        let mut reduced ← reduceContractPreType dt
        if reduced.getAppFn.isProj then
          if let some u ← reduceProj? reduced.getAppFn then
            reduced := (mkAppN u reduced.getAppArgs).headBeta.consumeMData
            reduced ← reduceContractPreType reduced
        if reduced != dt then
          let typed := mkApp2 (mkConst ``id [Level.zero]) reduced proof
          acc ← visit typed reduced (depth - 1) acc
      catch _ => pure ()
      return acc
    -- Unpack `List.Pairwise` and `List.Nodup` over concrete lists (up to 16 elements) into
    -- pairwise relation hypotheses so multi-output apartness transport needs no manual `obtain`.
    if dt.isAppOfArity ``List.Pairwise 3 || dt.isAppOfArity ``List.Nodup 2 then
      for (typedPair, pairTy) in ← unpackPairwiseExprs proof dt do
        acc ← visit typedPair pairTy (depth - 1) acc
      return acc
    if let .const structName _ := dt.getAppFn then
      if isAtomicPropHead structName then return acc
      if let some info := getStructureInfo? env structName then
        if info.fieldNames.size ≤ 8 && (← isSplitPropStructure structName) then
          for fieldName in info.fieldNames do
            try
              let proj ← mkProjection proof fieldName
              let projTy ← instantiateMVars (← inferType proj)
              acc ← visit proj projTy (depth - 1) acc
            catch _ => pure ()
        else if structName.getRoot != `CIL || info.fieldNames.contains `setup ||
            info.fieldNames.contains `entryMemory then
          let isRecognizedFieldHead (head : Expr) : Bool :=
            head.isConstOf ``Eq ||
            head.isConstOf ``And ||
            head.isConstOf ``Memory.WellFormed ||
            head.isConstOf ``CIL.Safety.MemoryBelow ||
            head.isConstOf `CIL.Safety.AccessBelow ||
            head.isConstOf ``CIL.Safety.Confined ||
            head.isConstOf ``CIL.Safety.FrameInvariants ||
            head.isConstOf `CIL.Safety.ConstructStorage ||
            head.isConstOf `CIL.Safety.LoopFrame ||
            head.isConstOf `CIL.Safety.EntryMemory ||
            head.isConstOf `CIL.Safety.EntryHome ||
            head.isConstOf `CIL.Safety.NumericEntryHome ||
            head.isConstOf `CIL.Safety.StaticWorldValid ||
            head.isConstOf `CIL.Safety.ValidCall ||
            head.isConstOf `CIL.Safety.WritableHomes ||
            head.isConstOf `CIL.Safety.CompleteWritableHomes ||
            head.isConstOf ``CIL.Safety.Apart ||
            head.isConstOf ``CIL.Safety.WordsDisjoint ||
            head.isConstOf ``CIL.Safety.Outside ||
            head.isConstOf ``List.Pairwise ||
            head.isConstOf ``List.Nodup ||
            head.isConstOf ``Ne ||
            head.isConstOf ``Not ||
            head.isConstOf ``Or ||
            head.isConstOf ``LT.lt ||
            head.isConstOf ``LE.le
          for fieldName in info.fieldNames do
            -- Filter out unrelated fields (such as `True` padding) using the environment type
            -- before projecting, so large consumer bundles only project recognized fields.
            let mayMatch : Bool := match env.find? (structName ++ fieldName) with
              | some cinfo =>
                let rec body : Expr → Expr
                  | .forallE _ _ b _ => body b
                  | .mdata _ e => body e
                  | e => e
                let head := (body cinfo.type).getAppFn
                if head.isConstOf ``True then false
                else isRecognizedFieldHead head ||
                  (structName.getRoot != `CIL &&
                    match head.constName? with
                    | some nm => nm.getRoot != `CIL && (getStructureInfo? env nm).isSome
                    | none => false)
              | none => false
            unless mayMatch do continue
            try
              let proj ← mkProjection proof fieldName
              let projTy := (← instantiateMVars (← inferType proj)).consumeMData
              if projTy.isForall then
                if let .forallE _ dom body _ := projTy then
                  if body.consumeMData.isAppOfArity `CIL.Safety.LoopFrame 6 then
                    let nilFp := mkApp (mkConst ``List.nil [Level.zero])
                      (mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
                        (mkConst ``Reference) (mkConst ``Nat))
                    if ← withNewMCtxDepth (isDefEq dom (← inferType nilFp)) then
                      acc ← visit (mkApp proj nilFp) (body.instantiate1 nilFp).consumeMData
                        (depth - 1) acc
              else
                let head := projTy.getAppFn
                if isRecognizedFieldHead head ||
                    (structName.getRoot != `CIL &&
                      match head.constName? with
                      | some nm => nm.getRoot != `CIL && (getStructureInfo? env nm).isSome
                      | none => false) then
                  acc ← visit proj projTy (depth - 1) acc
            catch _ => pure ()
      else if structName.getRoot != `CIL then
        try
          if (← inferType dt).isProp then
            let reduced ← reduceContractPreType dt
            if reduced != dt then
              let typed := mkApp2 (mkConst ``id [Level.zero]) reduced proof
              acc ← visit typed reduced (depth - 1) acc
        catch _ => pure ()
    return acc
  let lctx ← getLCtx
  for step in [:lctx.numIndices] do
    let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    out ← visit decl.toExpr decl.type 4 out
  return out

open Lean Meta in
/-- Memory relations and unpacked hypotheses gathered lazily for precondition discharge. -/
private structure PreconditionMemCtx where
  hyps : Array (Expr × Expr)
  formedMap : Std.HashMap FVarId Expr
  formedAt : Array (Expr × Expr)
  enterSetups : Array (Expr × Expr × Expr)
  belowEdges : Array (Expr × Expr × Expr × Expr)
  writeEdges : Array (Expr × Expr × Expr × Expr × Expr)
  confinedEdges : Array (Expr × Expr × Expr × Expr)
  accessBelowEdges : Array (Expr × Expr × Expr × Expr)
  callEdges : Array (Expr × Expr × Expr × Expr)
  frameInvEdges : Array (Expr × Expr × Expr × Expr)
  constructEdges : Array (Expr × Expr × Expr × Expr × Expr)
  nextLeEdges : Array (Expr × Expr × Expr)
  wordEqs : Array (Expr × Expr × Expr × Expr × Expr × Bool)
  slotEqs : Array (Expr × Nat × Expr × Expr × Expr)

open Lean Meta in
/-- Collect unpacked hypotheses, `Memory.WellFormed` proofs, `enterFrame` setups, `MemoryBelow`,
    `write`, `Confined`, `AccessBelow`, `CallResult`, `FrameInvariants`, `ConstructStorage`,
    `ArgumentView.word` equalities, slot equalities, and `nextIdentity` growth edges, propagating
    `WellFormed` forward in linear time via an `FVarId`-indexed BFS. -/
private def collectMemoryContext : MetaM PreconditionMemCtx := do
  let env ← getEnv
  let hyps ← collectUnpackedHyps
  let mut formedMap : Std.HashMap FVarId Expr := {}
  let mut formedAt : Array (Expr × Expr) := #[]
  let mut enterSetups : Array (Expr × Expr × Expr) := #[]
  let mut belowEdges : Array (Expr × Expr × Expr × Expr) := #[]
  let mut writeEdges : Array (Expr × Expr × Expr × Expr × Expr) := #[]
  let mut confinedEdges : Array (Expr × Expr × Expr × Expr) := #[]
  let mut accessBelowEdges : Array (Expr × Expr × Expr × Expr) := #[]
  let mut callEdges : Array (Expr × Expr × Expr × Expr) := #[]
  let mut frameInvEdges : Array (Expr × Expr × Expr × Expr) := #[]
  let mut constructEdges : Array (Expr × Expr × Expr × Expr × Expr) := #[]
  let mut nextLeEdges : Array (Expr × Expr × Expr) := #[]
  let mut wordEqs : Array (Expr × Expr × Expr × Expr × Expr × Bool) := #[]
  let mut slotEqs : Array (Expr × Nat × Expr × Expr × Expr) := #[]
  let mut seenNextLe : Std.HashSet (FVarId × FVarId) := {}
  let pushNextLe (edges : Array (Expr × Expr × Expr)) (seen : Std.HashSet (FVarId × FVarId))
      (a b p : Expr) : Array (Expr × Expr × Expr) × Std.HashSet (FVarId × FVarId) :=
    match a.consumeMData, b.consumeMData with
    | .fvar fa, .fvar fb =>
      if seen.contains (fa, fb) then (edges, seen)
      else (edges.push (a, b, p), seen.insert (fa, fb))
    | _, _ => (edges.push (a, b, p), seen)
  for (proof, dt) in hyps do
    if dt.isAppOfArity ``Memory.WellFormed 1 then
      let fm := dt.appArg!
      match fm.consumeMData with
      | .fvar fid => unless formedMap.contains fid do formedMap := formedMap.insert fid proof
      | _ => pure ()
      formedAt := formedAt.push (fm, proof)
    else if let some #[vMem, _, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
      let wf ← mkAppM `CIL.Safety.ValidCall.wellFormed #[proof]
      match vMem.consumeMData with
      | .fvar fid => unless formedMap.contains fid do formedMap := formedMap.insert fid wf
      | _ => pure ()
      formedAt := formedAt.push (vMem, wf)
    else if let some #[srcMem, eMem] := argumentsOf? dt `CIL.Safety.EntryMemory 2 then
      if env.contains `CIL.Safety.EntryMemory.wellFormed then
        let wf ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[proof]
        match eMem.consumeMData with
        | .fvar fid => unless formedMap.contains fid do formedMap := formedMap.insert fid wf
        | _ => pure ()
        formedAt := formedAt.push (eMem, wf)
      if env.contains `CIL.Safety.EntryMemory.kept then
        let kept ← mkAppM `CIL.Safety.EntryMemory.kept #[proof]
        belowEdges := belowEdges.push
          (mkApp (mkConst ``Memory.nextIdentity) srcMem, srcMem, eMem, kept)
      if env.contains `CIL.Safety.EntryMemory.grown then
        let g ← mkAppM `CIL.Safety.EntryMemory.grown #[proof]
        (nextLeEdges, seenNextLe) := pushNextLe nextLeEdges seenNextLe srcMem eMem g
    else if let some #[w, srcMem, dstMem] := argumentsOf? dt `CIL.Safety.MemoryBelow 3 then
      belowEdges := belowEdges.push (w, srcMem, dstMem, proof)
    else if let some #[w, srcMem, dstMem] := argumentsOf? dt `CIL.Safety.AccessBelow 3 then
      accessBelowEdges := accessBelowEdges.push (w, srcMem, dstMem, proof)
    else if let some #[_, _, fMem, _, _, _] := argumentsOf? dt `CIL.Safety.LoopFrame 6 then
      if env.contains `CIL.Safety.LoopFrame.wellFormed then
        let wf ← mkAppM `CIL.Safety.LoopFrame.wellFormed #[proof]
        match fMem.consumeMData with
        | .fvar fid => unless formedMap.contains fid do formedMap := formedMap.insert fid wf
        | _ => pure ()
        formedAt := formedAt.push (fMem, wf)
    else if let some #[prog, srcMem, dstMem] :=
        argumentsOf? dt ``CIL.Safety.FrameInvariants 3 then
      let wf ← mkAppM ``CIL.Safety.FrameInvariants.formed #[proof]
      match dstMem.consumeMData with
      | .fvar fid => unless formedMap.contains fid do formedMap := formedMap.insert fid wf
      | _ => pure ()
      formedAt := formedAt.push (dstMem, wf)
      frameInvEdges := frameInvEdges.push (prog, srcMem, dstMem, proof)
    else if let some #[srcMem, updMem, tempRef, sizeExpr] :=
        argumentsOf? dt `CIL.Safety.ConstructStorage 4 then
      constructEdges := constructEdges.push (srcMem, updMem, tempRef, sizeExpr, proof)
      if env.contains `CIL.Safety.ConstructStorage.formed then
        try
          let wf ← mkAppM `CIL.Safety.ConstructStorage.formed #[proof]
          match updMem.consumeMData with
          | .fvar fid => unless formedMap.contains fid do formedMap := formedMap.insert fid wf
          | _ => pure ()
          formedAt := formedAt.push (updMem, wf)
        catch _ => pure ()
      if env.contains `CIL.Safety.ConstructStorage.preserved then
        try
          let kept ← mkAppM `CIL.Safety.ConstructStorage.preserved #[proof]
          belowEdges := belowEdges.push
            (mkApp (mkConst ``Memory.nextIdentity) srcMem, srcMem, updMem, kept)
        catch _ => pure ()
      if env.contains `CIL.Safety.ConstructStorage.grown then
        try
          let g ← mkAppM `CIL.Safety.ConstructStorage.grown #[proof]
          (nextLeEdges, seenNextLe) := pushNextLe nextLeEdges seenNextLe srcMem updMem g
        catch _ => pure ()
    else if let some #[fp, srcMem, dstMem] := argumentsOf? dt ``CIL.Safety.Confined 3 then
      let fpR ← reduceContractFootprint fp
      confinedEdges := confinedEdges.push (srcMem, dstMem, fpR, proof)
      let g ← mkAppM ``CIL.Safety.Confined.grows #[proof]
      (nextLeEdges, seenNextLe) := pushNextLe nextLeEdges seenNextLe srcMem dstMem g
      if fpR.isAppOf ``List.nil then
        try
          let nilBelow ← mkAppM ``CIL.Safety.Confined.nil_memoryBelow #[proof]
          belowEdges := belowEdges.push
            (mkApp (mkConst ``Memory.nextIdentity) srcMem, srcMem, dstMem, nilBelow)
        catch _ => pure ()
    else if let some #[_, _, _, prog, _, _, srcMem, dstMem, _] :=
        argumentsOf? dt ``CIL.Safety.CallResult 9 then
      callEdges := callEdges.push (prog, srcMem, dstMem, proof)
    else if let some #[_, _, lhs, rhs] := argumentsOf? dt ``LE.le 4 then
      if let (some #[m1], some #[m2]) :=
          (argumentsOf? lhs ``Memory.nextIdentity 1, argumentsOf? rhs ``Memory.nextIdentity 1) then
        (nextLeEdges, seenNextLe) := pushNextLe nextLeEdges seenNextLe m1 m2 proof
    if let some (caller, entered, setupProof) ← extractEnterSetupPair? proof dt then
      enterSetups := enterSetups.push (caller, entered, setupProof)
      if env.contains ``CIL.Safety.enterFrame_preserves_caller_memory then
        try
          let kept ← mkAppOptM ``CIL.Safety.enterFrame_preserves_caller_memory
            #[none, none, none, none, none, some setupProof]
          belowEdges := belowEdges.push
            (mkApp (mkConst ``Memory.nextIdentity) caller, caller, entered, kept)
        catch _ => pure ()
      if env.contains ``CIL.Safety.enterFrame_fresh then
        try
          let fresh ← mkAppOptM ``CIL.Safety.enterFrame_fresh
            #[none, none, none, none, none, some setupProof]
          let ext ← mkAppM ``And.left #[fresh]
          let grown ← mkAppM ``CIL.Safety.AllocationExtension.next #[ext]
          (nextLeEdges, seenNextLe) := pushNextLe nextLeEdges seenNextLe caller entered grown
        catch _ => pure ()
    if let some (_, lhs, rhs) := dt.eq? then
      let lhsC := lhs.consumeMData
      let rhsC := rhs.consumeMData
      if let some #[wMem, targetRef, bytes, _] := argumentsOf? lhsC ``CIL.Safety.write 4 then
        if let some #[_, _, dstMem] := argumentsOf? (← whnfR rhsC) ``Except.ok 3 then
          writeEdges := writeEdges.push (wMem, dstMem, targetRef, bytes, proof)
          try
            let eqNext ← mkAppM ``CIL.Safety.write_nextIdentity #[proof]
            let leNext ← mkAppM ``Nat.le_of_eq #[← mkEqSymm eqNext]
            (nextLeEdges, seenNextLe) := pushNextLe nextLeEdges seenNextLe wMem dstMem leNext
          catch _ => pure ()
      else if let some #[v, m, o] := argumentsOf? lhsC `CIL.Safety.ArgumentView.word 3 then
        wordEqs := wordEqs.push (v, m, o, rhsC, proof, false)
      else if let some #[v, m, o] := argumentsOf? rhsC `CIL.Safety.ArgumentView.word 3 then
        wordEqs := wordEqs.push (v, m, o, lhsC, proof, true)
      else if let some #[_, _, _, _, _, slotsExpr, idxExpr] :=
          argumentsOf? lhsC ``GetElem?.getElem? 7 then
        if let some idxNat ← getNatValue? (← whnf idxExpr) then
          if let some #[_, slotVal] := argumentsOf? (← whnfR rhsC) ``Option.some 2 then
            if let some #[kindExpr, homeRef] :=
                argumentsOf? (← whnfR slotVal) ``LocalSlot.bytes 2 then
              slotEqs := slotEqs.push (slotsExpr, idxNat, kindExpr, homeRef, proof)
  -- Pair `ConstructStorage` with a matching singleton `Confined [(temp, size)]` to obtain
  -- `Confined []` and `MemoryBelow` directly from the pre-`newobj` memory.
  if !constructEdges.isEmpty && env.contains `CIL.Safety.ConstructStorage.confined_nil then
    for (srcMem, updMem, tempRef, sizeExpr, csProof) in constructEdges do
      for (cSrc, cDst, fp, cProof) in confinedEdges do
        if !(← exprMemEq cSrc updMem) then continue
        let some #[_, entry0, tl] := argumentsOf? fp ``List.cons 3 | continue
        unless tl.consumeMData.isAppOf ``List.nil do continue
        let some #[_, _, er, ew] := argumentsOf? (← whnf entry0) ``Prod.mk 4 | continue
        if (← withNewMCtxDepth (isDefEq er tempRef)) &&
            (← withNewMCtxDepth (isDefEq ew sizeExpr)) then
          try
            let nilConf ← mkAppM `CIL.Safety.ConstructStorage.confined_nil #[csProof, cProof]
            let nilList := mkApp (mkConst ``List.nil [Level.zero])
              (mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
                (mkConst ``Reference) (mkConst ``Nat))
            confinedEdges := confinedEdges.push (srcMem, cDst, nilList, nilConf)
            let nilBelow ← mkAppM ``CIL.Safety.Confined.nil_memoryBelow #[nilConf]
            belowEdges := belowEdges.push
              (mkApp (mkConst ``Memory.nextIdentity) srcMem, srcMem, cDst, nilBelow)
            let g ← mkAppM ``CIL.Safety.Confined.grows #[nilConf]
            (nextLeEdges, seenNextLe) := pushNextLe nextLeEdges seenNextLe srcMem cDst g
          catch _ => pure ()
  -- Propagate `WellFormed` forward in linear time using an `FVarId`-indexed queue.
  enterSetups := enterSetups.reverse
  writeEdges := writeEdges.reverse
  callEdges := callEdges.reverse
  let hasFormed (fMap : Std.HashMap FVarId Expr) (fArr : Array (Expr × Expr))
      (m : Expr) : MetaM Bool := do
    match m.consumeMData with
    | .fvar fid => if fMap.contains fid then return true
    | _ => pure ()
    fArr.anyM fun (fm, _) => exprMemEq fm m
  let mut wfQueue := formedAt
  let mut wfIdx := 0
  while wfIdx < wfQueue.size do
    let (curM, curWf) := wfQueue[wfIdx]!
    wfIdx := wfIdx + 1
    for (caller, entered, setupProof) in enterSetups do
      if (← exprMemEq caller curM) && !(← hasFormed formedMap formedAt entered) then
        try
          let wf ← mkAppOptM ``CIL.Safety.enterFrame_preserves_wellFormed
            #[none, none, none, none, none, some curWf, some setupProof]
          match entered.consumeMData with
          | .fvar fid => formedMap := formedMap.insert fid wf
          | _ => pure ()
          formedAt := formedAt.push (entered, wf)
          wfQueue := wfQueue.push (entered, wf)
        catch _ => pure ()
    for (src, dst, _, _, wProof) in writeEdges do
      if (← exprMemEq src curM) && !(← hasFormed formedMap formedAt dst) then
        try
          let wf ← mkAppOptM ``CIL.Safety.write_preserves_wellFormed
            #[none, none, none, none, none, some curWf, some wProof]
          match dst.consumeMData with
          | .fvar fid => formedMap := formedMap.insert fid wf
          | _ => pure ()
          formedAt := formedAt.push (dst, wf)
          wfQueue := wfQueue.push (dst, wf)
        catch _ => pure ()
    for (_, src, dst, callProof) in callEdges do
      if (← exprMemEq src curM) && !(← hasFormed formedMap formedAt dst) then
        try
          let wf ← mkAppM ``CIL.Safety.CallResult.wellFormed #[callProof, curWf]
          match dst.consumeMData with
          | .fvar fid => formedMap := formedMap.insert fid wf
          | _ => pure ()
          formedAt := formedAt.push (dst, wf)
          wfQueue := wfQueue.push (dst, wf)
        catch _ => pure ()
  return PreconditionMemCtx.mk hyps formedMap formedAt enterSetups belowEdges writeEdges
    confinedEdges accessBelowEdges callEdges frameInvEdges constructEdges nextLeEdges
    wordEqs slotEqs

open Lean Meta in
/-- Find a `Memory.WellFormed` proof for `mem` in `ctx` in O(1) for memory variables. -/
private def PreconditionMemCtx.findFormed? (ctx : PreconditionMemCtx) (mem : Expr) :
    MetaM (Option Expr) := do
  match mem.consumeMData with
  | .fvar fid => if let some fp := ctx.formedMap[fid]? then return some fp
  | _ => pure ()
  for (fMem, fProof) in ctx.formedAt do
    if ← exprMemEq fMem mem then return some fProof
  return none

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_well_formed_side) => withMainContext do
    let env ← getEnv
    let target ← instantiateMVars (← getMainTarget)
    let some #[memory] := argumentsOf? target ``Memory.WellFormed 1
      | throwError "Expected a Memory.WellFormed goal"
    let lctx ← getLCtx
    -- Pass 1: O(N) direct match at `memory` before building the full `PreconditionMemCtx` graph.
    for declaration in lctx do
      if declaration.isImplementationDetail || isWalkTailAlias declaration then continue
      let type := (← instantiateMVars declaration.type).consumeMData
      if type.isAppOfArity ``Memory.WellFormed 1 then
        if ← exprMemEq type.appArg! memory then
          (← getMainGoal).assign declaration.toExpr
          return
      else if let some #[callMem, _, _] := argumentsOf? type `CIL.Safety.ValidCall 3 then
        if ← exprMemEq callMem memory then
          (← getMainGoal).assign (← mkAppM `CIL.Safety.ValidCall.wellFormed #[declaration.toExpr])
          return
      else if let some #[_, entryMem] := argumentsOf? type `CIL.Safety.EntryMemory 2 then
        if (← exprMemEq entryMem memory) && env.contains `CIL.Safety.EntryMemory.wellFormed then
          (← getMainGoal).assign (← mkAppM `CIL.Safety.EntryMemory.wellFormed #[declaration.toExpr])
          return
      else if let some #[_, _, fMem, _, _, _] := argumentsOf? type `CIL.Safety.LoopFrame 6 then
        if (← exprMemEq fMem memory) && env.contains `CIL.Safety.LoopFrame.wellFormed then
          (← getMainGoal).assign (← mkAppM `CIL.Safety.LoopFrame.wellFormed #[declaration.toExpr])
          return
      else if let some #[_, _, fAfter] := argumentsOf? type `CIL.Safety.FrameInvariants 3 then
        if (← exprMemEq fAfter memory) && env.contains `CIL.Safety.FrameInvariants.formed then
          (← getMainGoal).assign (← mkAppM `CIL.Safety.FrameInvariants.formed #[declaration.toExpr])
          return
      else if let some #[_, updMem, _, _] := argumentsOf? type `CIL.Safety.ConstructStorage 4 then
        if (← exprMemEq updMem memory) && env.contains `CIL.Safety.ConstructStorage.formed then
          let formed ← mkAppM `CIL.Safety.ConstructStorage.formed #[declaration.toExpr]
          (← getMainGoal).assign formed
          return
      else if let .const structName levels := type.getAppFn then
        if structName.getRoot != `CIL && structName != ``Eq && structName != ``And then
          if let some info := getStructureInfo? env structName then
            if info.fieldNames.contains `entryMemory &&
                env.contains `CIL.Safety.EntryMemory.wellFormed then
              try
                let proj ← mkProjection declaration.toExpr `entryMemory
                let pType := (← instantiateMVars (← inferType proj)).consumeMData
                if let some #[_, entryMem] := argumentsOf? pType `CIL.Safety.EntryMemory 2 then
                  if ← exprMemEq entryMem memory then
                    (← getMainGoal).assign (← mkAppM `CIL.Safety.EntryMemory.wellFormed #[proj])
                    return
              catch _ => pure ()
            let wfName := structName ++ `wellFormed
            if env.contains wfName then
              try
                let wf := mkAppN (mkConst wfName levels) (type.getAppArgs.push declaration.toExpr)
                let wfTy := (← instantiateMVars (← inferType wf)).consumeMData
                if wfTy.isAppOfArity ``Memory.WellFormed 1 &&
                    (← exprMemEq wfTy.appArg! memory) then
                  (← getMainGoal).assign wf
                  return
              catch _ => pure ()
            for fieldName in findStructFieldsByHeads env structName
                #[`CIL.Safety.ValidCall, ``Memory.WellFormed] do
              try
                let proj ← mkProjection declaration.toExpr fieldName
                let pType := (← instantiateMVars (← inferType proj)).consumeMData
                if let some #[callMem, _, _] := argumentsOf? pType `CIL.Safety.ValidCall 3 then
                  if ← exprMemEq callMem memory then
                    (← getMainGoal).assign (← mkAppM `CIL.Safety.ValidCall.wellFormed #[proj])
                    return
                else if pType.isAppOfArity ``Memory.WellFormed 1 &&
                    (← exprMemEq pType.appArg! memory) then
                  (← getMainGoal).assign proj
                  return
              catch _ => pure ()
    -- Pass 2: full linear-time BFS across `enterFrame`, `write`, `CallResult`, `EntryMemory`,
    -- `And`, `MethodContract.pre`, and quantified `LoopFrame` facts.
    if let some wf ← (← collectMemoryContext).findFormed? memory then
      (← getMainGoal).assign wf
      return
    throwError "No Memory.WellFormed evidence found in local context"

/-- Closes `frame.activation ≤ memory.nextIdentity` for a frame entered from memory `caller`, whose
    activation is `caller.nextIdentity`, by chaining the context's `nextIdentity` growth facts
    from `caller` or `caller.enterActivation` to `memory`. -/
syntax "cil_activation_issued_side" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_activation_issued_side) => withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let some #[_, _, activation, bound] := argumentsOf? target ``LE.le 4
      | throwError "cil_activation_issued_side: expected an activation bound"
    -- A literal frame's activation reduces to a raw projection of the caller memory.
    let memoryOf (next : Expr) : MetaM (Option Expr) := do
      for form in [next.consumeMData, (← whnfR next).consumeMData, (← whnf next).consumeMData] do
        if let some #[memory] := argumentsOf? form ``Memory.nextIdentity 1 then
          return some memory
        if let .proj structName _ memory := form then
          if structName == ``Memory then return some memory
      return none
    let some caller ← memoryOf activation
      | throwError "cil_activation_issued_side: activation is not a memory's nextIdentity"
    let some memory ← memoryOf bound
      | throwError "cil_activation_issued_side: bound is not a memory's nextIdentity"
    let edges := (← collectMemoryContext).nextLeEdges
    if let some grown ← chainNextIdentityLe edges caller memory then
      (← getMainGoal).assign grown
      return
    let entered := mkApp (mkConst ``Memory.enterActivation) caller
    if let some grown ← chainNextIdentityLe edges entered memory then
      let step ← mkAppM ``Nat.le_succ #[mkApp (mkConst ``Memory.nextIdentity) caller]
      (← getMainGoal).assign (← mkAppM ``Nat.le_trans #[step, grown])
      return
    throwError "cil_activation_issued_side: no nextIdentity growth from the frame's caller"

open Lean Meta in
/-- Normalize `{ r with offset := ... }.allocation` to `r.allocation` without full `whnf`. -/
private def normalizeAlloc (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let some #[ref] := argumentsOf? e ``Reference.allocation 1 then
    let refW ← whnf ref
    if let some #[alloc, _] := argumentsOf? refW ``Reference.mk 2 then
      return alloc.consumeMData
  return e

open Lean Meta in
/-- Chain `MemoryBelow watermark src dst` across edges `(w, a, b, p)`, weakening and composing
    proofs lazily only along edges leaving visited nodes and the winning shortest path. -/
private def chainPreconditionBelow (ctx : PreconditionMemCtx)
    (watermark src dst : Expr) : MetaM (Option Expr) := do
  if ← exprMemEq src dst then return none
  let wMem? := argumentsOf? watermark.consumeMData ``Memory.nextIdentity 1 |>.bind (·[0]?)
  -- Lazily build a `MemoryBelow watermark a b` proof for an edge whose watermark is `w`.
  let rec buildEdge? (w p : Expr) : MetaM (Option Expr) := do
    if w == watermark then return some p
    if let (some wM, some eM) :=
        (wMem?, argumentsOf? w.consumeMData ``Memory.nextIdentity 1 |>.bind (·[0]?)) then
      if ← exprMemEq wM eM then return some p
      if let some lePrf ← chainNextIdentityLe ctx.nextLeEdges wM eM then
        try return some (← mkAppM ``CIL.Safety.MemoryBelow.weaken #[p, lePrf])
        catch _ => return none
      return none
    if ← withNewMCtxDepth (isDefEq w watermark) then return some p
    return none
  let mut frontier : Array (Expr × Array (Expr × Expr)) := #[(src, #[])]
  let mut visited : Array Expr := #[src]
  let mut head := 0
  while head < frontier.size do
    let (cur, curPath) := frontier[head]!
    head := head + 1
    for (w, a, b, p) in ctx.belowEdges do
      unless ← exprMemEq a cur do continue
      let compatible ← do
        if w == watermark then pure true
        else if let (some wM, some eM) :=
            (wMem?, argumentsOf? w.consumeMData ``Memory.nextIdentity 1 |>.bind (·[0]?)) then
          if ← exprMemEq wM eM then pure true
          else pure (← chainNextIdentityLe ctx.nextLeEdges wM eM).isSome
        else withNewMCtxDepth (isDefEq w watermark)
      unless compatible do continue
      let nextPath := curPath.push (w, p)
      if ← exprMemEq b dst then
        let mut acc? : Option Expr := none
        let mut ok := true
        for (ew, ep) in nextPath do
          let some stepPrf ← buildEdge? ew ep | ok := false; break
          acc? ← match acc? with
            | none => pure (some stepPrf)
            | some prev => pure (some (← mkAppM ``CIL.Safety.MemoryBelow.trans #[prev, stepPrf]))
        if ok then
          if let some finalPrf := acc? then return some finalPrf
      if !(← visited.anyM fun v => exprMemEq v b) then
        visited := visited.push b
        frontier := frontier.push (b, nextPath)
  return none

open Lean Meta in
/-- Prove `alloc < watermark` from local `<` hypotheses, `ValidCall.input_bound` / `output_bound`,
    `ConstructStorage.fresh_lt`, `Memory.WellFormed.access_bound` / `form_bound`, and
    `nextIdentity` growth edges, returning immediately on the first direct watermark match. -/
private def proveAllocBoundLt (ctx : PreconditionMemCtx) (alloc watermark : Expr) :
    MetaM (Option Expr) := do
  let env ← getEnv
  let allocN ← normalizeAlloc alloc
  let wMem? := argumentsOf? watermark.consumeMData ``Memory.nextIdentity 1 |>.bind (·[0]?)
  let sameWatermark (w : Expr) : MetaM Bool := do
    if w == watermark then return true
    if let (some wM, some eM) :=
        (wMem?, argumentsOf? w.consumeMData ``Memory.nextIdentity 1 |>.bind (·[0]?)) then
      return ← exprMemEq wM eM
    withNewMCtxDepth (isDefEq w watermark)
  let mut bounds : Array (Expr × Expr) := #[]
  for (proof, dt) in ctx.hyps do
    if let some #[_, _, lhs, rhs] := argumentsOf? dt ``LT.lt 4 then
      let lhsN ← normalizeAlloc lhs
      if ← withNewMCtxDepth (isDefEq lhsN allocN) then
        if ← sameWatermark rhs then return some proof
        bounds := bounds.push (rhs, proof)
    else if let some #[vMem, vIn, vOut] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
      let vNext := mkApp (mkConst ``Memory.nextIdentity) vMem
      if env.contains `CIL.Safety.ValidCall.input_bound then
        let (inItems, _) ← peelListPrefix vIn
        for pos in [:inItems.size] do
          let some (viewW, vRef, _) ← normalizeArgumentView? inItems[pos]! | continue
          let vAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) vRef)
          if vAlloc == allocN || (← withNewMCtxDepth (isDefEq vAlloc allocN)) then
            try
              if let some memPrf ← mkViewMemProof vIn viewW pos then
                let rawP := mkAppN (mkConst `CIL.Safety.ValidCall.input_bound)
                  #[vMem, vIn, vOut, proof, viewW, memPrf]
                let cleanTy ← mkAppM ``LT.lt #[mkApp (mkConst ``Reference.allocation) vRef, vNext]
                let p := mkApp2 (mkConst ``id [Level.zero]) cleanTy rawP
                if ← sameWatermark vNext then return some p
                bounds := bounds.push (vNext, p)
                break
            catch _ => pure ()
      if env.contains `CIL.Safety.ValidCall.output_bound then
        let (outItems, _) ← peelListPrefix vOut
        for pos in [:outItems.size] do
          let some (viewW, vRef, _) ← normalizeArgumentView? outItems[pos]! | continue
          let vAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) vRef)
          if vAlloc == allocN || (← withNewMCtxDepth (isDefEq vAlloc allocN)) then
            try
              if let some memPrf ← mkViewMemProof vOut viewW pos then
                let rawP := mkAppN (mkConst `CIL.Safety.ValidCall.output_bound)
                  #[vMem, vIn, vOut, proof, viewW, memPrf]
                let cleanTy ← mkAppM ``LT.lt #[mkApp (mkConst ``Reference.allocation) vRef, vNext]
                let p := mkApp2 (mkConst ``id [Level.zero]) cleanTy rawP
                if ← sameWatermark vNext then return some p
                bounds := bounds.push (vNext, p)
                break
            catch _ => pure ()
    else if let some #[_, updMem, tempRef, _] :=
        argumentsOf? dt `CIL.Safety.ConstructStorage 4 then
      if env.contains `CIL.Safety.ConstructStorage.fresh_lt then
        let tAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) tempRef)
        if ← withNewMCtxDepth (isDefEq tAlloc allocN) then
          try
            let p ← mkAppM `CIL.Safety.ConstructStorage.fresh_lt #[proof]
            let uNext := mkApp (mkConst ``Memory.nextIdentity) updMem
            if ← sameWatermark uNext then return some p
            bounds := bounds.push (uNext, p)
          catch _ => pure ()
    else if let some (_, lhs, rhs) := dt.eq? then
      if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
        if let some #[aMem, aRef, _, _, _] := argumentsOf? lhs ``CIL.Safety.access 5 then
          let aAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) aRef)
          if ← withNewMCtxDepth (isDefEq aAlloc allocN) then
            if let some wf ← ctx.findFormed? aMem then
              try
                let p ← mkAppM ``Memory.WellFormed.access_bound #[wf, proof]
                let aNext := mkApp (mkConst ``Memory.nextIdentity) aMem
                if ← sameWatermark aNext then return some p
                bounds := bounds.push (aNext, p)
              catch _ => pure ()
        else if let some #[rMem, rRef, _, _] := argumentsOf? lhs ``CIL.Safety.read 4 then
          let rAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) rRef)
          if ← withNewMCtxDepth (isDefEq rAlloc allocN) then
            if let some wf ← ctx.findFormed? rMem then
              try
                let acc ← mkAppM ``CIL.Safety.read_access #[proof]
                let p ← mkAppM ``Memory.WellFormed.access_bound #[wf, acc]
                let rNext := mkApp (mkConst ``Memory.nextIdentity) rMem
                if ← sameWatermark rNext then return some p
                bounds := bounds.push (rNext, p)
              catch _ => pure ()
        else if let some #[fMem, fRef] := argumentsOf? lhs ``CIL.Safety.form 2 then
          let fAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) fRef)
          if ← withNewMCtxDepth (isDefEq fAlloc allocN) then
            if let some wf ← ctx.findFormed? fMem then
              if env.contains `CIL.Safety.Memory.WellFormed.form_bound then
                try
                  let p ← mkAppM `CIL.Safety.Memory.WellFormed.form_bound #[wf, proof]
                  let fNext := mkApp (mkConst ``Memory.nextIdentity) fMem
                  if ← sameWatermark fNext then return some p
                  bounds := bounds.push (fNext, p)
                catch _ => pure ()
  if let some wMem := wMem? then
    let mut triedSrc : Array Expr := #[]
    for (w, ltProof) in bounds do
      if let some #[srcMem] := argumentsOf? w.consumeMData ``Memory.nextIdentity 1 then
        if ← triedSrc.anyM fun s => exprMemEq s srcMem then continue
        triedSrc := triedSrc.push srcMem
        if let some leProof ← chainNextIdentityLe ctx.nextLeEdges srcMem wMem then
          return some (← mkAppM ``Nat.lt_of_lt_of_le #[ltProof, leProof])
  return none

open Lean Meta in
/-- Active map from input-accessor head constants to `@[cil_input_below]` transport lemmas,
    always including `ArgumentView.bytes_below` and `ArgumentView.word_below` when imported. -/
private def effectiveInputBelowMap (env : Environment) : Std.HashMap Name (Array Name) :=
  let addBuiltin (m : Std.HashMap Name (Array Name)) (head decl : Name) :
      Std.HashMap Name (Array Name) :=
    if env.contains decl then
      let cur := m.getD head #[]
      if cur.contains decl then m else m.insert head (cur.push decl)
    else m
  let m := inputBelowLemmas.getState env
  let m := addBuiltin m `CIL.Safety.ArgumentView.bytes `CIL.Safety.ArgumentView.bytes_below
  addBuiltin m `CIL.Safety.ArgumentView.word `CIL.Safety.ArgumentView.word_below

open Lean Meta in
/-- Return `false` when `contract` is a concrete `MethodContract.mk` definition whose `post` body
    cannot mention `beforeFid` or is a conjunction/equality mentioning no head in `lemmaMap`,
    letting `exposeWalkTailNames` skip unfolding `call.post`. -/
private def contractPostMayMentionInputBelow (env : Environment)
    (lemmaMap : Std.HashMap Name (Array Name)) (contract : Expr)
    (beforeFid : FVarId) (inExpr afterMem outExpr : Expr) : Bool :=
  if lemmaMap.isEmpty then false
  else
    let rec peelLam : Expr → Expr
      | .mdata _ e => peelLam e
      | .lam _ _ b _ => peelLam b
      | e => e
    let body? := match contract.consumeMData.getAppFn.consumeMData with
      | .const nm _ => match env.find? nm with
        | some (.defnInfo info) => some (peelLam info.value)
        | _ => none
      | _ => some (peelLam contract)
    match body? with
    | some body =>
      if let some #[_, _, _, _, _, _, postFn] :=
          argumentsOf? body.consumeMData ``CIL.Safety.MethodContract.mk 7 then
        let otherHasBefore :=
          inExpr.containsFVar beforeFid ||
          afterMem.containsFVar beforeFid ||
          outExpr.containsFVar beforeFid
        match postFn.consumeMData with
        | .lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ postBody _) _) _) _ =>
          if !otherHasBefore && !postBody.hasLooseBVar 2 then false
          else if postBody.isAppOfArity ``And 2 || postBody.eq?.isSome then
            (postBody.find? fun e =>
              match e.constName? with
              | some nm => lemmaMap.contains nm
              | none => false).isSome
          else true
        | _ => true
      else true
    | none => true

open Lean in
/-- Replace all syntactic occurrences of a closed `leaf` inside `root` with `repl` in O(|DAG|)
    using a memoization table so shared SIMD/BitVec expressions never expand exponentially. -/
private partial def replaceLeafDAG (root leaf repl : Expr) : Expr :=
  let rec go (e : Expr) (memo : Std.HashMap Expr Expr) : Expr × Std.HashMap Expr Expr :=
    if e == leaf || e.consumeMData == leaf then (repl, memo)
    else if !e.hasFVar then (e, memo)
    else if let some hit := memo[e]? then (hit, memo)
    else
      let (res, memo) := match e with
        | .app fn arg =>
          let (fn', memo) := go fn memo
          let (arg', memo) := go arg memo
          if fn' == fn && arg' == arg then (e, memo) else (mkApp fn' arg', memo)
        | .mdata d b =>
          let (b', memo) := go b memo
          if b' == b then (e, memo) else (.mdata d b', memo)
        | .proj s i b =>
          let (b', memo) := go b memo
          if b' == b then (e, memo) else (.proj s i b', memo)
        | .lam n t b bi =>
          let (t', memo) := go t memo
          let (b', memo) := go b memo
          if t' == t && b' == b then (e, memo) else (.lam n t' b' bi, memo)
        | .forallE n t b bi =>
          let (t', memo) := go t memo
          let (b', memo) := go b memo
          if t' == t && b' == b then (e, memo) else (.forallE n t' b' bi, memo)
        | .letE n t v b nd =>
          let (t', memo) := go t memo
          let (v', memo) := go v memo
          let (b', memo) := go b memo
          if t' == t && v' == v && b' == b then (e, memo) else (.letE n t' v' b' nd, memo)
        | _ => (e, memo)
      (res, memo.insert e res)
  (go root {}).1

open Lean in
/-- Count occurrences of a memory expression in `root`, memoized per distinct subexpression
    so DAG-shared terms (such as deep repeated additions in offsets) are visited in O(|DAG|) time.
    Returns `(count, updatedMemo)` so consecutive queries over related terms share cached counts. -/
private partial def countMemoryOccurrencesDAG (memory : Expr) (root : Expr)
    (memo : Std.HashMap Expr Nat := {}) : Nat × Std.HashMap Expr Nat :=
  if !root.hasFVar then (0, memo)
  else if root == memory then (1, memo)
  else if let some cached := memo[root]? then (cached, memo)
  else
    let (count, memo) := match root with
      | .app fn arg =>
        let (c1, memo) := countMemoryOccurrencesDAG memory fn memo
        let (c2, memo) := countMemoryOccurrencesDAG memory arg memo
        (c1 + c2, memo)
      | .mdata _ b | .proj _ _ b => countMemoryOccurrencesDAG memory b memo
      | .lam _ t b _ | .forallE _ t b _ =>
        let (c1, memo) := countMemoryOccurrencesDAG memory t memo
        let (c2, memo) := countMemoryOccurrencesDAG memory b memo
        (c1 + c2, memo)
      | .letE _ t v b _ =>
        let (c1, memo) := countMemoryOccurrencesDAG memory t memo
        let (c2, memo) := countMemoryOccurrencesDAG memory v memo
        let (c3, memo) := countMemoryOccurrencesDAG memory b memo
        (c1 + c2 + c3, memo)
      | _ => (0, memo)
    (count, memo.insert root count)

open Lean in
/-- Whether a hypothesis type `dt` (recursing through `And` conjunctions) names any `FVarId` in
    `candidateFids` as the destination of a memory transition that `collectMemoryContext` can use
    to derive preservation, including `CIL` bundles with `setup`/`entryMemory` fields. -/
private partial def hasMemoryTransitionTarget (env : Environment)
    (candidateFids : Std.HashSet FVarId) (candFidArr : Array FVarId) (dt : Expr) : Bool :=
  let dt := dt.consumeMData
  let hitTarget (m : Expr) : Bool :=
    match m.consumeMData with
    | .fvar fid => candidateFids.contains fid
    | _ => false
  if let some #[a, b] := argumentsOf? dt ``And 2 then
    hasMemoryTransitionTarget env candidateFids candFidArr a ||
      hasMemoryTransitionTarget env candidateFids candFidArr b
  else if let some #[_, _, dst] := argumentsOf? dt ``MemoryBelow 3 then
    hitTarget dst
  else if let some #[_, dst] := argumentsOf? dt `CIL.Safety.EntryMemory 2 then
    hitTarget dst
  else if let some #[_, _, dst, _, _, _] := argumentsOf? dt `CIL.Safety.LoopFrame 6 then
    hitTarget dst
  else if let some #[_, dst, _, _] := argumentsOf? dt `CIL.Safety.ConstructStorage 4 then
    hitTarget dst
  else if let some #[_, _, _, _, _, _, _, dst, _] :=
      argumentsOf? dt ``CIL.Safety.CallResult 9 then
    hitTarget dst
  else if let some #[_, _, dst] := argumentsOf? dt ``CIL.Safety.Confined 3 then
    hitTarget dst
  else if let some #[_, _, dst] := argumentsOf? dt ``CIL.Safety.FrameInvariants 3 then
    hitTarget dst
  else if dt.isAppOf `CIL.Safety.MethodContract.pre then
    candFidArr.any (fun fid => dt.containsFVar fid)
  else if let some (_, lhs, rhs) := dt.eq? then
    if lhs.consumeMData.isAppOfArity `CIL.Safety.enterFrame 3 ||
        lhs.consumeMData.isAppOfArity ``CIL.Safety.write 4 then
      candFidArr.any (fun fid => rhs.containsFVar fid)
    else false
  else if let .const structName _ := dt.getAppFn then
    if structName != ``Eq && structName != ``And &&
        candFidArr.any (fun fid => dt.containsFVar fid) then
      if structName.getRoot != `CIL then true
      else match getStructureInfo? env structName with
        | some info => info.fieldNames.contains `setup || info.fieldNames.contains `entryMemory
        | none => false
    else false
  else false

open Lean Meta in
/-- Single-pass `Simp.main` fallback rewriting one subterm `sub` to `sub'` using `subEq` with full
    congruence theorems (for rare dependent applications). -/
private def simpOneTransportSubterm (whole sub sub' subEq : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let simpCtx ← Simp.mkContext
    (config := { decide := false, zeta := false, beta := false, eta := false,
                 iota := false, proj := false, singlePass := true, dsimp := false })
    (congrTheorems := (← getSimpCongrTheorems))
  let methods : Simp.Methods := {
    pre := fun e => do
      if e == sub || e.consumeMData == sub then
        return .done { expr := sub', proof? := some subEq }
      return .continue
    dpre := fun e => return .done e }
  let (res, _) ← Simp.main whole simpCtx (methods := methods)
  if res.expr != whole then
    if let some eqP := res.proof? then return some (res.expr, eqP)
  return none

open Lean Meta in
/-- Binder-aware transport pass descending only into subexpressions that contain loose-bvar
    `@[cil_input_below]` candidates (`hasBinderCand`), opening binders via `withLocalDecl` /
    `withLetDecl`, running `rewriteClosedLeaves` on the instantiated body, and re-abstracting via
    `funext`, `forall` congruence, or `let` congruence. -/
private partial def transportInputsUnderBinders
    (hasBinderCand : Expr → Bool)
    (collectLeaves : Expr → Array (Expr × Array Expr) × Array Expr)
    (rewriteClosedLeaves : Expr → Array (Expr × Array Expr) → MetaM (Option (Expr × Expr)))
    (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if !hasBinderCand e then return none
  let rec rewriteInstBody (bodyInst : Expr) : MetaM (Option (Expr × Expr)) := do
    let (innerLeaves, _) := collectLeaves bodyInst
    let mut bCur := bodyInst
    let mut bEq? : Option Expr := none
    if let some (b1, eq1) ← rewriteClosedLeaves bCur innerLeaves then
      bCur := b1
      bEq? := some eq1
    if let some (b2, eq2) ←
        transportInputsUnderBinders hasBinderCand collectLeaves rewriteClosedLeaves bCur then
      bCur := b2
      bEq? ← match bEq? with
        | none => pure (some eq2)
        | some prev => pure (some (← mkEqTrans prev eq2))
    return bEq?.map (bCur, ·)
  match e with
  | .mdata md b =>
    let some (b', eqB) ←
      transportInputsUnderBinders hasBinderCand collectLeaves rewriteClosedLeaves b | return none
    return some (.mdata md b', eqB)
  | .lam n ty body bi =>
    withLocalDecl n bi ty fun fvar => do
      let some (bCur, eqBody) ← rewriteInstBody (body.instantiate1 fvar) | return none
      let lam' ← mkLambdaFVars #[fvar] bCur
      let eqLam ← mkAppM ``funext #[← mkLambdaFVars #[fvar] eqBody]
      return some (lam', eqLam)
  | .forallE _ ty body _ =>
    if !(← isProp e) then return none
    let mut curForall := e
    let mut curForallEq? : Option Expr := none
    if body.hasLooseBVars && hasBinderCand ty then
      let readers ← IO.mkRef (#[] : Array Expr)
      ty.forEach' fun sub => do
        unless hasBinderCand sub do return false
        if !sub.hasLooseBVars && (sub.isLambda || sub.isForall || sub.isLet) then
          readers.modify (·.push sub)
          return false
        return true
      for reader in ← readers.get do
        let some (reader', eqReader) ←
            transportInputsUnderBinders hasBinderCand collectLeaves rewriteClosedLeaves reader
          | continue
        let motive ← withLocalDeclD `reader (← inferType reader) fun x =>
          mkLambdaFVars #[x] (replaceLeafDAG curForall reader x)
        unless ← withTransparency .reducible (isTypeCorrect motive) do continue
        let stepEq ← mkCongrArg motive eqReader
        curForall := replaceLeafDAG curForall reader reader'
        curForallEq? ← match curForallEq? with
          | none => pure (some stepEq)
          | some prev => pure (some (← mkEqTrans prev stepEq))
    if !body.hasLooseBVars && hasBinderCand ty then
      if let some (ty', eqTy) ←
          transportInputsUnderBinders hasBinderCand collectLeaves rewriteClosedLeaves ty then
        if let some (nextF, stepEq) ← simpOneTransportSubterm curForall ty ty' eqTy then
          curForall := nextF
          curForallEq? := some stepEq
    let .forallE n' ty' body' bi' := curForall | return curForallEq?.map (curForall, ·)
    let bodyRes? ← withLocalDecl n' bi' ty' fun fvar => do
      let some (bCur, eqBody) ← rewriteInstBody (body'.instantiate1 fvar) | return none
      let forall' ← mkForallFVars #[fvar] bCur
      let predEq ← mkAppM ``funext #[← mkLambdaFVars #[fvar] eqBody]
      let predTy ← mkArrow ty' (mkSort Level.zero)
      let motive ← withLocalDeclD `p predTy fun pVar => do
        let fBody ← withLocalDecl n' bi' ty' fun xVar =>
          mkForallFVars #[xVar] (mkApp pVar xVar)
        mkLambdaFVars #[pVar] fBody
      let stepEq ← mkCongrArg motive predEq
      let eqTy ← mkEq curForall forall'
      return some (forall', mkApp2 (mkConst ``id [Level.zero]) eqTy stepEq)
    match bodyRes?, curForallEq? with
    | some (f', eq2), some eq1 => return some (f', ← mkEqTrans eq1 eq2)
    | some res, none => return some res
    | none, some eq1 => return some (curForall, eq1)
    | none, none => return none
  | .letE n ty val body _ =>
    let mut curVal := val
    let mut curLet := e
    let mut curLetEq? : Option Expr := none
    if let some (val', eqVal) ←
        transportInputsUnderBinders hasBinderCand collectLeaves rewriteClosedLeaves val then
      let motive := mkLambda n .default ty body
      if ← withTransparency .reducible (isTypeCorrect motive) then
        let nextLet := Expr.letE n ty val' body false
        let stepEq ← mkCongrArg motive eqVal
        let eqTy ← mkEq curLet nextLet
        curVal := val'
        curLet := nextLet
        curLetEq? := some (mkApp2 (mkConst ``id [Level.zero]) eqTy stepEq)
    let bodyRes? ← withLetDecl n ty curVal fun xVar => do
      let some (bCur, eqBody) ← rewriteInstBody (body.instantiate1 xVar) | return none
      let nextLet ← mkLetFVars #[xVar] bCur
      let eqLet ← mkLetFVars #[xVar] eqBody
      let eqTy ← mkEq curLet nextLet
      return some (nextLet, mkApp2 (mkConst ``id [Level.zero]) eqTy eqLet)
    match bodyRes?, curLetEq? with
    | some (l', eq2), some eq1 => return some (l', ← mkEqTrans eq1 eq2)
    | some res, none => return some res
    | none, some eq1 => return some (curLet, eq1)
    | none, none => return none
  | .app fn arg =>
    let fnRes? ← transportInputsUnderBinders hasBinderCand collectLeaves rewriteClosedLeaves fn
    let argRes? ← transportInputsUnderBinders hasBinderCand collectLeaves rewriteClosedLeaves arg
    match fnRes?, argRes? with
    | none, none => return none
    | some (fn', eqFn), none =>
      try
        return some (mkApp fn' arg, ← mkCongrFun eqFn arg)
      catch _ =>
        simpOneTransportSubterm e fn fn' eqFn
    | none, some (arg', eqArg) =>
      try
        return some (mkApp fn arg', ← mkCongrArg fn eqArg)
      catch _ =>
        simpOneTransportSubterm e arg arg' eqArg
    | some (fn', eqFn), some (arg', eqArg) =>
      try
        return some (mkApp fn' arg', ← mkCongr eqFn eqArg)
      catch _ =>
        let mut acc := e
        let mut accEq? : Option Expr := none
        if let some (a1, e1) ← simpOneTransportSubterm acc fn fn' eqFn then
          acc := a1; accEq? := some e1
        if let some (a2, e2) ← simpOneTransportSubterm acc arg arg' eqArg then
          acc := a2
          accEq? ← match accEq? with
            | none => pure (some e2)
            | some prev => pure (some (← mkEqTrans prev e2))
        return accEq?.map (acc, ·)
  | .proj s idx b =>
    let some (b', eqB) ←
      transportInputsUnderBinders hasBinderCand collectLeaves rewriteClosedLeaves b | return none
    let bTy ← inferType b
    let motive ← withLocalDeclD `x bTy fun xVar =>
      mkLambdaFVars #[xVar] (.proj s idx xVar)
    if ← withTransparency .reducible (isTypeCorrect motive) then
      return some (.proj s idx b', ← mkCongrArg motive eqB)
    return none
  | _ => return none

open Lean Meta in
/-- Rewrite a set of closed subexpressions in `root` simultaneously via DAG-memoized structural
    congruence (`congrArg` / `congrFun` / `congr` / `funext` / `forall` / `let`), touching only
    the spine from `root` to rewritten leaves and never running `.default` `isTypeCorrect` or
    `whnf` over unrelated arithmetic or SIMD subterms. Falls back to `simpOneTransportSubterm`
    only on genuinely dependent applications. -/
private partial def rewriteLeavesCongrDAG (root : Expr)
    (rewrites : Array (Expr × Expr × Expr)) : MetaM (Option (Expr × Expr)) := do
  if rewrites.isEmpty then return none
  let mut rwMap : Std.HashMap Expr (Expr × Expr) := {}
  let mut acceptedRewrites : Array (Expr × Expr × Expr) := #[]
  for (leaf, newLeaf, leafEq) in rewrites do
    let leafKey := leaf.consumeMData
    if rwMap.contains leafKey then continue
    let mut destination := newLeaf.consumeMData
    while let some (next, _) := rwMap[destination]? do
      destination := next.consumeMData
    unless destination == leafKey do
      rwMap := rwMap.insert leafKey (newLeaf, leafEq)
      acceptedRewrites := acceptedRewrites.push (leafKey, newLeaf, leafEq)
  if acceptedRewrites.isEmpty then return none
  -- Precompute in O(|DAG|) which subexpressions contain at least one rewritten leaf.
  let hasTarget : Std.HashSet Expr := Id.run do
    let mut visited : Std.HashSet Expr := {}
    let mut hits : Std.HashSet Expr := {}
    let mut stack : Array (Expr × Bool) := #[(root, false)]
    while !stack.isEmpty do
      let (cur, exiting) := stack.back!
      stack := stack.pop
      if !exiting then
        if !cur.hasFVar || visited.contains cur then continue
        visited := visited.insert cur
        let curC := cur.consumeMData
        if rwMap.contains cur || rwMap.contains curC then
          hits := hits.insert cur
          continue
        stack := stack.push (cur, true)
        match cur with
        | .app fn arg => stack := stack.push (fn, false) |>.push (arg, false)
        | .mdata _ b | .proj _ _ b => stack := stack.push (b, false)
        | .lam _ t b _ | .forallE _ t b _ => stack := stack.push (t, false) |>.push (b, false)
        | .letE _ t v b _ => stack := stack.push (t, false) |>.push (v, false) |>.push (b, false)
        | _ => pure ()
      else
        let childHit : Bool := match cur with
          | .app fn arg => hits.contains fn || hits.contains arg
          | .mdata _ b | .proj _ _ b => hits.contains b
          | .lam _ t b _ | .forallE _ t b _ => hits.contains t || hits.contains b
          | .letE _ t v b _ => hits.contains t || hits.contains v || hits.contains b
          | _ => false
        if childHit then hits := hits.insert cur
    return hits
  unless hasTarget.contains root do return none
  let memoRef ← IO.mkRef ({} : Std.HashMap Expr (Option (Expr × Expr)))
  let rec go (e : Expr) (useFilter : Bool) : MetaM (Option (Expr × Expr)) := do
    if let some (newLeaf, leafEq) := rwMap[e]? <|> rwMap[e.consumeMData]? then
      -- Also transport any nested `@[cil_input_below]` leaves inside `newLeaf`'s arguments.
      if newLeaf != e && newLeaf.hasFVar then
        if let some (deeper, deeperEq) ← go newLeaf false then
          return some (deeper, ← mkEqTrans leafEq deeperEq)
      return some (newLeaf, leafEq)
    if !e.hasFVar then return none
    if useFilter && !hasTarget.contains e then return none
    if !e.hasLooseBVars then
      if let some cached := (← memoRef.get)[e]? then return cached
    let res ← match e with
      | .mdata md b =>
        if let some (b', eqB) ← go b useFilter then pure (some (.mdata md b', eqB)) else pure none
      | .app fn arg =>
        let fnRes? ← if !useFilter || hasTarget.contains fn then go fn useFilter else pure none
        let argRes? ← if !useFilter || hasTarget.contains arg then go arg useFilter else pure none
        match fnRes?, argRes? with
        | none, none => pure none
        | some (fn', eqFn), none =>
          try pure (some (mkApp fn' arg, ← mkCongrFun eqFn arg))
          catch _ => simpOneTransportSubterm e fn fn' eqFn
        | none, some (arg', eqArg) =>
          let fnTy ← whnfR (← inferType fn)
          let nonDep := match fnTy with
            | .forallE _ _ body _ => !body.hasLooseBVars
            | _ => false
          if nonDep then
            try pure (some (mkApp fn arg', ← mkCongrArg fn eqArg))
            catch _ => simpOneTransportSubterm e arg arg' eqArg
          else
            simpOneTransportSubterm e arg arg' eqArg
        | some (fn', eqFn), some (arg', eqArg) =>
          let fnTy ← whnfR (← inferType fn)
          let nonDep := match fnTy with
            | .forallE _ _ body _ => !body.hasLooseBVars
            | _ => false
          if nonDep then
            try pure (some (mkApp fn' arg', ← mkCongr eqFn eqArg))
            catch _ =>
              let mut acc := e
              let mut accEq? : Option Expr := none
              if let some (a1, e1) ← simpOneTransportSubterm acc fn fn' eqFn then
                acc := a1; accEq? := some e1
              if let some (a2, e2) ← simpOneTransportSubterm acc arg arg' eqArg then
                acc := a2
                accEq? ← match accEq? with
                  | none => pure (some e2)
                  | some prev => pure (some (← mkEqTrans prev e2))
              pure (accEq?.map (acc, ·))
          else
            let mut acc := e
            let mut accEq? : Option Expr := none
            if let some (a1, e1) ← simpOneTransportSubterm acc fn fn' eqFn then
              acc := a1; accEq? := some e1
            if let some (a2, e2) ← simpOneTransportSubterm acc arg arg' eqArg then
              acc := a2
              accEq? ← match accEq? with
                | none => pure (some e2)
                | some prev => pure (some (← mkEqTrans prev e2))
            pure (accEq?.map (acc, ·))
      | .proj s idx b =>
        if let some (b', eqB) ← go b useFilter then
          let bTy ← inferType b
          let motive ← withLocalDeclD `x bTy fun xVar => mkLambdaFVars #[xVar] (.proj s idx xVar)
          if ← withTransparency .reducible (isTypeCorrect motive) then
            pure (some (.proj s idx b', ← mkCongrArg motive eqB))
          else
            simpOneTransportSubterm e b b' eqB
        else pure none
      | .lam n ty body bi =>
        if !useFilter || hasTarget.contains ty then
          -- Rewriting inside a binder domain is rare; rewrite leaves via `simpOneTransportSubterm`.
          let mut acc := e
          let mut accEq? : Option Expr := none
          for (leaf, newLeaf, leafEq) in acceptedRewrites do
            if let some (nextE, stepEq) ← simpOneTransportSubterm acc leaf newLeaf leafEq then
              acc := nextE
              accEq? ← match accEq? with
                | none => pure (some stepEq)
                | some prev => pure (some (← mkEqTrans prev stepEq))
          pure (accEq?.map (acc, ·))
        else
          withLocalDecl n bi ty fun fvar => do
            if let some (b', eqB) ← go (body.instantiate1 fvar) false then
              let lam' ← mkLambdaFVars #[fvar] b'
              let eqLam ← mkAppM ``funext #[← mkLambdaFVars #[fvar] eqB]
              pure (some (lam', eqLam))
            else pure none
      | .forallE n ty body bi =>
        if !body.hasLooseBVars && (← isProp e) then
          let tyRes? ← if !useFilter || hasTarget.contains ty then go ty useFilter else pure none
          let bodyRes? ← if !useFilter || hasTarget.contains body then go body useFilter
            else pure none
          match tyRes?, bodyRes? with
          | none, none => pure none
          | some (ty', eqTy), none =>
            let tySort ← inferType ty
            let motive := Expr.lam `p tySort (Expr.forallE n (mkBVar 0) body bi) .default
            pure (some (Expr.forallE n ty' body bi, ← mkCongrArg motive eqTy))
          | none, some (body', eqBody) =>
            let motive := Expr.lam `q (mkSort Level.zero)
              (Expr.forallE n ty (mkBVar 1) bi) .default
            pure (some (Expr.forallE n ty body' bi, ← mkCongrArg motive eqBody))
          | some (ty', eqTy), some (body', eqBody) =>
            let tySort ← inferType ty
            let arrowFn := Expr.lam `p tySort
              (Expr.lam `q (mkSort Level.zero)
                (Expr.forallE n (mkBVar 1) (mkBVar 1) bi) .default) .default
            let eq1 ← mkCongrArg arrowFn eqTy
            pure (some (Expr.forallE n ty' body' bi, ← mkCongr eq1 eqBody))
        else if useFilter && !hasTarget.contains ty && (← isProp e) then
          withLocalDecl n bi ty fun fvar => do
            if let some (b', eqB) ← go (body.instantiate1 fvar) false then
              let forall' ← mkForallFVars #[fvar] b'
              let predEq ← mkAppM ``funext #[← mkLambdaFVars #[fvar] eqB]
              let predTy ← mkArrow ty (mkSort Level.zero)
              let motive ← withLocalDeclD `p predTy fun pVar => do
                let fBody ← withLocalDecl n bi ty fun xVar =>
                  mkForallFVars #[xVar] (mkApp pVar xVar)
                mkLambdaFVars #[pVar] fBody
              let stepEq ← mkCongrArg motive predEq
              let eqTy ← mkEq e forall'
              pure (some (forall', mkApp2 (mkConst ``id [Level.zero]) eqTy stepEq))
            else pure none
        else
          let mut acc := e
          let mut accEq? : Option Expr := none
          for (leaf, newLeaf, leafEq) in acceptedRewrites do
            let direct? ← withLocalDeclD `x (← inferType leaf) fun x => do
              let body := replaceLeafDAG acc leaf x
              if body == acc then return none
              let motive ← mkLambdaFVars #[x] body
              unless ← isTypeCorrect motive do return none
              return some (replaceLeafDAG acc leaf newLeaf, ← mkCongrArg motive leafEq)
            let next? ← match direct? with
              | some result => pure (some result)
              | none => simpOneTransportSubterm acc leaf newLeaf leafEq
            if let some (nextE, stepEq) := next? then
              acc := nextE
              accEq? ← match accEq? with
                | none => pure (some stepEq)
                | some prev => pure (some (← mkEqTrans prev stepEq))
          pure (accEq?.map (acc, ·))
      | .letE n ty val body _ =>
        if useFilter && !hasTarget.contains ty then
          let mut curVal := val
          let mut curLet := e
          let mut curEq? : Option Expr := none
          if hasTarget.contains val then
            if let some (val', eqVal) ← go val true then
              let motive := mkLambda n .default ty body
              if ← withTransparency .reducible (isTypeCorrect motive) then
                let nextLet := Expr.letE n ty val' body false
                let stepEq ← mkCongrArg motive eqVal
                let eqTy ← mkEq curLet nextLet
                curVal := val'
                curLet := nextLet
                curEq? := some (mkApp2 (mkConst ``id [Level.zero]) eqTy stepEq)
              else if let some (nextLet, stepEq) ← simpOneTransportSubterm curLet val val' eqVal
                  then
                curVal := val'
                curLet := nextLet
                curEq? := some stepEq
          let bodyRes? ← if hasTarget.contains body then
              withLetDecl n ty curVal fun xVar => do
                if let some (b', eqB) ← go (body.instantiate1 xVar) false then
                  let nextLet ← mkLetFVars #[xVar] b'
                  let eqLet ← mkLetFVars #[xVar] eqB
                  let eqTy ← mkEq curLet nextLet
                  pure (some (nextLet, mkApp2 (mkConst ``id [Level.zero]) eqTy eqLet))
                else pure none
            else pure none
          match bodyRes?, curEq? with
          | some (l', eq2), some eq1 => pure (some (l', ← mkEqTrans eq1 eq2))
          | some res, none => pure (some res)
          | none, some eq1 => pure (some (curLet, eq1))
          | none, none => pure none
        else
          let mut acc := e
          let mut accEq? : Option Expr := none
          for (leaf, newLeaf, leafEq) in acceptedRewrites do
            if let some (nextE, stepEq) ← simpOneTransportSubterm acc leaf newLeaf leafEq then
              acc := nextE
              accEq? ← match accEq? with
                | none => pure (some stepEq)
                | some prev => pure (some (← mkEqTrans prev stepEq))
          pure (accEq?.map (acc, ·))
      | _ => pure none
    if !e.hasLooseBVars then
      memoRef.modify (·.insert e res)
    return res
  let first ← go root true
  let mut acc := (first.map (·.1)).getD root
  let mut eq? := first.map (·.2)
  let hasRemaining : Bool := Id.run do
    let mut seen : Std.HashSet Expr := {}
    let mut stack := #[acc]
    while let some cur := stack.back? do
      stack := stack.pop
      if !cur.hasFVar || seen.contains cur then continue
      seen := seen.insert cur
      if rwMap.contains cur.consumeMData then return true
      match cur with
      | .app fn arg => stack := stack.push arg |>.push fn
      | .mdata _ b | .proj _ _ b => stack := stack.push b
      | .lam _ t b _ | .forallE _ t b _ => stack := stack.push b |>.push t
      | .letE _ t v b _ => stack := stack.push b |>.push v |>.push t
      | _ => pure ()
    return false
  unless hasRemaining do return first
  for (leaf, newLeaf, leafEq) in acceptedRewrites do
    let step? ← withLocalDeclD `x (← inferType leaf) fun x => do
      let body := replaceLeafDAG acc leaf x
      if body == acc then return none
      let motive ← mkLambdaFVars #[x] body
      unless ← isTypeCorrect motive do return none
      return some (replaceLeafDAG acc leaf newLeaf, ← mkCongrArg motive leafEq)
    if let some (next, proof) := step? then
      acc := next
      eq? ← eq?.elim (pure (some proof)) fun prev => some <$> mkEqTrans prev proof
  return eq?.map (acc, ·)

open Lean Meta in
/-- DAG-memoized core for transporting `@[cil_input_below]` terms (such as `ArgumentView.bytes`,
    `ArgumentView.word`, or registered consumer accessors) back to the earliest preserving caller
    memory. A supplied memory restricts the search to that destination. Each activation
    counts as a distinct destination even when its caller is the only memory variable. -/
private def transportInputsCore (onlyMem? : Option Expr) (expr : Expr) :
    MetaM (Option (Expr × Expr)) := do
  if !expr.hasFVar then return none
  let env ← getEnv
  let lemmaMap := effectiveInputBelowMap env
  if lemmaMap.isEmpty then return none
  -- Skip `lctx` scanning altogether when `expr` contains no registered `@[cil_input_below]` head.
  let hasLemmaHead : Bool := Id.run do
    let mut seen : Std.HashSet Expr := {}
    let mut stack := #[expr]
    while let some cur := stack.back? do
      stack := stack.pop
      if !cur.hasFVar || seen.contains cur then continue
      seen := seen.insert cur
      if let some nm := cur.consumeMData.getAppFn.constName? then
        if lemmaMap.contains nm then return true
      match cur with
      | .app fn arg => stack := stack.push arg |>.push fn
      | .mdata _ b | .proj _ _ b => stack := stack.push b
      | .lam _ t b _ | .forallE _ t b _ => stack := stack.push b |>.push t
      | .letE _ t v b _ => stack := stack.push b |>.push v |>.push t
      | _ => pure ()
    return false
  unless hasLemmaHead do return none
  let lctx ← getLCtx
  -- Instantiate metavariables in local declaration types so `storedLocal*` memories introduced by
  -- `obtain` (whose uninstantiated type can be an assigned mvar) are recognized as `Memory`.
  let mut memories : Std.HashSet Expr := {}
  if let some memory := onlyMem? then
    memories := memories.insert memory
  else
    for decl in lctx do
      if decl.isImplementationDetail || isWalkTailAlias decl then continue
      let ty ← if decl.type.hasExprMVar then instantiateMVars decl.type else pure decl.type
      if ty.consumeMData.isConstOf ``Memory then memories := memories.insert decl.toExpr
  let collectMemories (sub : Expr) : Array Expr := Id.run do
    let mut visited : Std.HashSet Expr := {}
    let mut found : Array Expr := #[]
    let mut stack : Array Expr := #[sub]
    while !stack.isEmpty do
      let cur := stack.back!.consumeMData
      stack := stack.pop
      if !cur.hasFVar || visited.contains cur then continue
      visited := visited.insert cur
      if memories.contains cur || (onlyMem?.isNone && !cur.hasLooseBVars &&
          cur.isAppOfArity ``Memory.enterActivation 1) then
        found := found.push cur
        continue
      match cur with
      | .app fn arg => stack := stack.push fn |>.push arg
      | .proj _ _ b => stack := stack.push b
      | .lam _ t b _ | .forallE _ t b _ => stack := stack.push t |>.push b
      | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
      | _ => pure ()
    return found
  -- Single O(|DAG|) pass collecting distinct closed `@[cil_input_below]` leaves in reverse
  -- postorder (so every enclosing read precedes any shared inner read) and recording memories
  -- appearing under binders.
  let collectLeaves (root : Expr) : Array (Expr × Array Expr) × Array Expr := Id.run do
    let mut visited : Std.HashSet Expr := {}
    let mut leafSeen : Std.HashSet Expr := {}
    let mut out : Array (Expr × Array Expr) := #[]
    let mut boundMemories : Array Expr := #[]
    let mut stack := #[(root, false)]
    while !stack.isEmpty do
      let (cur, exiting) := stack.back!
      stack := stack.pop
      if !exiting then
        if !cur.hasFVar || visited.contains cur then continue
        visited := visited.insert cur
        stack := stack.push (cur, true)
        match cur with
        | .app fn arg => stack := stack.push (fn, false) |>.push (arg, false)
        | .mdata _ b | .proj _ _ b => stack := stack.push (b, false)
        | .lam _ t b _ | .forallE _ t b _ => stack := stack.push (t, false) |>.push (b, false)
        | .letE _ t v b _ => stack := stack.push (t, false) |>.push (v, false) |>.push (b, false)
        | _ => pure ()
        continue
      let curC := cur.consumeMData
      let some name := curC.getAppFn.constName? | continue
      unless lemmaMap.contains name do continue
      let targets := collectMemories curC
      if targets.isEmpty then continue
      if curC.hasLooseBVars then
        for target in targets do
          unless boundMemories.contains target do boundMemories := boundMemories.push target
      else if !leafSeen.contains curC then
        leafSeen := leafSeen.insert curC
        out := out.push (curC, targets)
    -- Reverse postorder puts each enclosing read before every read it contains.
    return (out.reverse, boundMemories)
  let (candidates, binderMemories) := collectLeaves expr
  if candidates.isEmpty && binderMemories.isEmpty then return none
  -- An activation supplies its own preservation proof. A memory variable needs an incoming
  -- transition in the context before there is any reason to build the graph.
  let mut targets : Std.HashSet Expr := {}
  for (_, destinations) in candidates do
    for memory in destinations do targets := targets.insert memory
  for memory in binderMemories do targets := targets.insert memory
  let mut candidateFids : Std.HashSet FVarId := {}
  let mut activations : Array Expr := #[]
  for memory in targets do
    if memory.isFVar then candidateFids := candidateFids.insert memory.fvarId!
    else activations := activations.push memory
  if activations.isEmpty then
    let candFidArr := candidateFids.toArray
    let mut anyTransitionTarget := false
    for decl in lctx do
      if decl.isImplementationDetail || isWalkTailAlias decl then continue
      let dt ← if decl.type.hasExprMVar then instantiateMVars decl.type else pure decl.type
      if hasMemoryTransitionTarget env candidateFids candFidArr dt then
        anyTransitionTarget := true
        break
    unless anyTransitionTarget do return none
  let mut ctx ← collectMemoryContext
  -- Nested activations can occur in a postcondition without a named entry equation.
  for destination in activations do
    for entered in enteredFrom destination do
      let some #[caller] := argumentsOf? entered ``Memory.enterActivation 1 | continue
      let watermark := mkApp (mkConst ``Memory.nextIdentity) caller
      if ctx.belowEdges.any (fun (bound, src, dst, _) =>
          bound == watermark && src == caller && dst == entered) &&
          ctx.nextLeEdges.any (fun (src, dst, _) => src == caller && dst == entered) then
        continue
      let setup := mkApp (mkConst ``Memory.enterActivation_setup) caller
      let kept ← mkAppM ``FrameSetup.below #[setup]
      let grows := mkApp (mkConst ``Nat.le_succ) watermark
      ctx := { ctx with
        belowEdges := ctx.belowEdges.push (watermark, caller, entered, kept)
        nextLeEdges := ctx.nextLeEdges.push (caller, entered, grows) }
  -- Collect distinct candidate earlier memories ordered from earliest in `lctx` to latest.
  let mut rawSrcs : Array Expr := #[]
  let pushSrc (arr : Array Expr) (m : Expr) : MetaM (Array Expr) := do
    if ← arr.anyM (fun prev => exprMemEq prev m) then return arr
    return arr.push m
  for (_, src, _, _) in ctx.belowEdges do
    rawSrcs ← pushSrc rawSrcs src
  for (src, _, _, _) in ctx.confinedEdges do
    rawSrcs ← pushSrc rawSrcs src
  for (src, _, _) in ctx.enterSetups do
    rawSrcs ← pushSrc rawSrcs src
  for (_, dt) in ctx.hyps do
    if let some #[vMem, _, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
      rawSrcs ← pushSrc rawSrcs vMem
  let srcRank (m : Expr) : Nat := match m.consumeMData with
    | .fvar fid => match lctx.find? fid with
      | some d => d.index
      | none => lctx.numIndices
    | _ => lctx.numIndices
  let sortedSrcs := rawSrcs.qsort fun a b => srcRank a < srcRank b
  let belowCacheRef ← IO.mkRef ({} : Std.HashMap Expr (Array (Expr × Expr)))
  let ltCacheRef ← IO.mkRef ({} : Std.HashMap (Expr × Expr) (Option Expr))
  let rec belowFor (beforeMem : Expr) : MetaM (Array (Expr × Expr)) := do
    if let some cached := (← belowCacheRef.get)[beforeMem]? then
      return cached
    let mut arr : Array (Expr × Expr) := #[]
    for src in sortedSrcs do
      if ← exprMemEq src beforeMem then continue
      let wm := mkApp (mkConst ``Memory.nextIdentity) src
      if let some belowProof ← chainPreconditionBelow ctx wm src beforeMem then
        arr := arr.push (src, belowProof)
    belowCacheRef.modify (·.insert beforeMem arr)
    return arr
  let rec rewriteClosedLeaves (target : Expr) (leaves : Array (Expr × Array Expr)) :
      MetaM (Option (Expr × Expr)) := do
    if leaves.isEmpty then return none
    let mut rewrites : Array (Expr × Expr × Expr) := #[]
    for (leaf, destinations) in leaves do
      let some headNm := leaf.getAppFn.constName? | continue
      let some lemmas := lemmaMap[headNm]? | continue
      let leafArgs := leaf.getAppArgs
      let mut hit? : Option (Expr × Expr) := none
      for destination in destinations do
        let belowCandidates ← belowFor destination
        if belowCandidates.isEmpty then continue
        for (src, belowProof) in belowCandidates do
          let srcC := src.consumeMData
          if srcC.isFVar && destination.isFVar then
            if srcRank srcC > srcRank destination then
              if (← belowFor srcC).any (fun (m, _) => m.consumeMData == destination) then
                continue
          for lemmaName in lemmas do
            let saved ← saveState
            try
              let c ← mkConstWithFreshMVarLevels lemmaName
              let (mvars, _, concl) ← forallMetaTelescopeReducing (← inferType c)
              let some (_, lhs, rhs) := concl.consumeMData.eq? | saved.restore; continue
              let lhsC := lhs.consumeMData
              let lhsArgs := lhsC.getAppArgs
              -- Match arguments element-wise so a mismatch never unfolds `headNm`.
              unless lhsC.getAppFn.constName? == some headNm &&
                  lhsArgs.size == leafArgs.size do
                saved.restore; continue
              let mut ok := true
              for i in [:lhsArgs.size] do
                let matched ← withReducible (isDefEq lhsArgs[i]! leafArgs[i]!) <||>
                  isDefEq lhsArgs[i]! leafArgs[i]!
                unless matched do
                  ok := false; break
              unless ok do saved.restore; continue
              for mv in mvars do
                if ← mv.mvarId!.isAssigned then continue
                let mvTy := (← instantiateMVars (← mv.mvarId!.getType)).consumeMData
                if mvTy.isAppOfArity ``CIL.Safety.MemoryBelow 3 then
                  unless ← isDefEq mv belowProof do
                    ok := false; break
              unless ok do saved.restore; continue
              for mv in mvars do
                if ← mv.mvarId!.isAssigned then continue
                let mvTy := (← instantiateMVars (← mv.mvarId!.getType)).consumeMData
                if let some #[_, _, alloc, wm] := argumentsOf? mvTy ``LT.lt 4 then
                  let cacheable :=
                    !alloc.hasAnyFVar (fun f => !lctx.contains f) &&
                    !wm.hasAnyFVar (fun f => !lctx.contains f)
                  let ltKey := (alloc, wm)
                  let ltPrf? ← if cacheable then
                    match (← ltCacheRef.get)[ltKey]? with
                    | some cached => pure cached
                    | none =>
                      let p ← proveAllocBoundLt ctx alloc wm
                      ltCacheRef.modify (·.insert ltKey p)
                      pure p
                  else
                    proveAllocBoundLt ctx alloc wm
                  if let some ltPrf := ltPrf? then
                    unless ← isDefEq mv ltPrf do
                      ok := false; break
                  else
                    ok := false; break
                else if mvTy.isAppOfArity ``Eq 3 then
                  if let some (_, a, b) := mvTy.eq? then
                    if ← isDefEq a b then
                      mv.mvarId!.assign (← mkEqRefl a)
                    else
                      ok := false; break
                  else
                    ok := false; break
                else
                  ok := false; break
              unless ok do saved.restore; continue
              let mut allAssigned := true
              for mv in mvars do
                unless ← mv.mvarId!.isAssigned do
                  allAssigned := false; break
              unless allAssigned do saved.restore; continue
              let newLeaf ← instantiateMVars rhs
              let (newCount, countMemo) := countMemoryOccurrencesDAG destination newLeaf
              let (oldCount, _) := countMemoryOccurrencesDAG destination leaf countMemo
              unless newCount < oldCount do
                saved.restore; continue
              let proof ← instantiateMVars (mkAppN c mvars)
              hit? := some (newLeaf, proof)
              break
            catch _ =>
              saved.restore
          if hit?.isSome then break
        if hit?.isSome then break
      if let some (newLeaf, eqProof) := hit? then
        rewrites := rewrites.push (leaf, newLeaf, eqProof)
    if rewrites.isEmpty then return none
    rewriteLeavesCongrDAG target rewrites
  let mut curExpr := expr
  let mut curEq? : Option Expr := none
  if let some (nextExpr, stepEq) ← rewriteClosedLeaves curExpr candidates then
    curExpr := nextExpr
    curEq? := some stepEq
  -- Binder-aware pass: only runs when `@[cil_input_below]` subterms with loose bvars appeared.
  if !binderMemories.isEmpty then
    let mut transportable : Std.HashSet Expr := {}
    for destination in binderMemories do
      if !(← belowFor destination).isEmpty then
        transportable := transportable.insert destination
    if !transportable.isEmpty then
      let hasBinderCand (sub : Expr) : Bool := Id.run do
        let mut visited : Std.HashSet Expr := {}
        let mut stack : Array Expr := #[sub]
        while !stack.isEmpty do
          let cur := stack.back!
          stack := stack.pop
          if !cur.hasFVar || visited.contains cur then continue
          visited := visited.insert cur
          let curC := cur.consumeMData
          if curC.hasLooseBVars then
            if let some nm := curC.getAppFn.constName? then
              if lemmaMap.contains nm then
                let destinations := collectMemories curC
                if destinations.any (transportable.contains ·) then
                  return true
          match cur with
          | .app fn arg => stack := stack.push fn |>.push arg
          | .mdata _ b | .proj _ _ b => stack := stack.push b
          | .lam _ t b _ | .forallE _ t b _ => stack := stack.push t |>.push b
          | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
          | _ => pure ()
        return false
      if let some (nextExpr, stepEq) ←
          transportInputsUnderBinders hasBinderCand collectLeaves rewriteClosedLeaves curExpr then
        curExpr := nextExpr
        curEq? ← match curEq? with
          | none => pure (some stepEq)
          | some prev => pure (some (← mkEqTrans prev stepEq))
  let some finalEq := curEq? | return none
  return some (curExpr, finalEq)

open Lean Meta in
/-- Transport subterms evaluated at `beforeMem` (whose head has a registered `@[cil_input_below]`
    lemma, such as `ArgumentView.bytes`, `ArgumentView.word`, or a consumer wrapper) back to the
    earliest caller memory with `MemoryBelow caller.nextIdentity caller beforeMem`. Returns
    `(rewrittenExpr, eqProof)` only when at least one subterm changed. -/
def transportBelowExpr (beforeMem expr : Expr) : MetaM (Option (Expr × Expr)) :=
  transportInputsCore (some beforeMem.consumeMData) expr

open Lean Meta in
/-- Transport all `@[cil_input_below]` subterms evaluated at any post-entry memory inside `expr`
    back to their earliest preserving caller memory in one DAG-memoized pass. -/
def transportAllInputsExpr (expr : Expr) : MetaM (Option (Expr × Expr)) :=
  transportInputsCore none expr

open Lean Meta in
/-- Transport `@[cil_input_below]` subterms inside a `Prop` fact from `beforeMem` back to caller
    memory, returning `(newType, newProof)` when any subterm changed. -/
def transportBelowFact (beforeMem factProof factType : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (newType, eqProof) ← transportBelowExpr beforeMem factType | return none
  let newProof ← mkEqMP eqProof factProof
  return some (newType, newProof)

open Lean Meta in
/-- Transport `@[cil_input_below]` subterms inside a `Prop` fact across all post-entry memories
    back to caller memory, returning `(newType, newProof)` when any subterm changed. -/
def transportAllInputsFact (factProof factType : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (newType, eqProof) ← transportAllInputsExpr factType | return none
  let newProof ← mkEqMP eqProof factProof
  return some (newType, newProof)

open Lean Elab Tactic Meta in
/-- Rewrites `@[cil_input_below]` terms (such as `ArgumentView.bytes`, `ArgumentView.word`, or
    consumer wrappers) evaluated at any post-entry memory in the main goal back to the earliest
    caller memory preserving them. -/
elab "cil_transport_inputs" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if let some (newTarget, eqProof) ← transportAllInputsExpr target then
    replaceMainGoal [← goal.replaceTargetEq newTarget eqProof]

open Lean Elab Tactic Meta in
/-- Extract `(slotIdx, kindExpr, homeRef, slotEqProof)` for slots of `slots`, using either a
    concrete list or explicit `slots[i]? = some (.bytes kind home)` hypotheses in `ctx.slotEqs`. -/
private def homeSlotWitnesses (ctx : PreconditionMemCtx) (slots : Expr) :
    MetaM (Array (Nat × Expr × Expr × Expr)) := do
  let mut out : Array (Nat × Expr × Expr × Expr) := #[]
  let (items, tail?) ← peelListPrefix slots
  if tail?.isNone && !items.isEmpty then
    for idx in [:items.size] do
      let slot := items[idx]!
      let some #[kindExpr, homeRef] := argumentsOf? (← whnf slot) ``LocalSlot.bytes 2 | continue
      let optSome := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``LocalSlot)
        (mkApp2 (mkConst ``LocalSlot.bytes) kindExpr homeRef)
      try
        let getElemApp ← mkAppM ``GetElem?.getElem? #[slots, mkNatLit idx]
        let slotEqType ← mkEq getElemApp optSome
        let slotEq := mkApp2 (mkConst ``id [Level.zero]) slotEqType (← mkEqRefl optSome)
        out := out.push (idx, kindExpr, homeRef, slotEq)
      catch _ => pure ()
  else
    for (sExpr, idx, kindExpr, homeRef, eqProof) in ctx.slotEqs do
      if ← withNewMCtxDepth (isDefEq sExpr slots) then
        out := out.push (idx, kindExpr, homeRef, eqProof)
  return out

open Lean Elab Tactic Meta in
/-- Prove `alloc1 ≠ alloc2` from direct/symmetric `≠` hypotheses, `WritableHomes.distinct` across
    deduplicated `(lower, slots)` families, `ConstructStorage.fresh_le`, or caller-vs-home
    watermark bounds (`alloc < w ≤ home`). -/
private def proveAllocNe (ctx : PreconditionMemCtx) (alloc1 alloc2 : Expr) :
    TacticM (Option Expr) := do
  let a1 ← normalizeAlloc alloc1
  let a2 ← normalizeAlloc alloc2
  -- 1. Direct or symmetric `Ne` / `Not (Eq ...)` / `Eq ... → False` hypothesis.
  for (proof, dt) in ctx.hyps do
    let eqPair? : Option (Expr × Expr) :=
      if let some #[_, l, r] := argumentsOf? dt ``Ne 3 then some (l, r)
      else if let some #[inner] := argumentsOf? dt ``Not 1 then
        match inner.consumeMData.eq? with
        | some (_, l, r) => some (l, r)
        | none => none
      else match dt with
        | .forallE _ dom body _ =>
          if body.consumeMData.isConstOf ``False then
            match dom.consumeMData.eq? with
            | some (_, l, r) => some (l, r)
            | none => none
          else none
        | _ => none
    if let some (l, r) := eqPair? then
      let lN ← normalizeAlloc l
      let rN ← normalizeAlloc r
      if (← withNewMCtxDepth (isDefEq lN a1)) && (← withNewMCtxDepth (isDefEq rN a2)) then
        return some proof
      if (← withNewMCtxDepth (isDefEq lN a2)) && (← withNewMCtxDepth (isDefEq rN a1)) then
        return some (← mkAppM ``Ne.symm #[proof])
  -- 2. Distinct slots in deduplicated `WritableHomes` (and lower bounds from homes / `newobj`).
  let mut lowerBounds : Array (Expr × Expr × Expr) := #[]
  let mut seenHomes : Array (Expr × Expr) := #[]
  for (proof, dt) in ctx.hyps do
    if let some (whProof, _, lower, slots) ← writableHomesFromPair? proof dt none then
      if ← seenHomes.anyM fun (sl, ss) => do
          if sl == lower && ss == slots then return true
          if ← withNewMCtxDepth (isDefEq sl lower) then withNewMCtxDepth (isDefEq ss slots)
          else return false then
        continue
      seenHomes := seenHomes.push (lower, slots)
      let slotList ← homeSlotWitnesses ctx slots
      let mut idx1? : Option (Nat × Expr × Expr × Expr) := none
      let mut idx2? : Option (Nat × Expr × Expr × Expr) := none
      for (slotIdx, kindExpr, homeRef, slotEq) in slotList do
        let homeAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) homeRef)
        if idx1?.isNone && (← withNewMCtxDepth (isDefEq homeAlloc a1)) then
          idx1? := some (slotIdx, kindExpr, homeRef, slotEq)
        if idx2?.isNone && (← withNewMCtxDepth (isDefEq homeAlloc a2)) then
          idx2? := some (slotIdx, kindExpr, homeRef, slotEq)
      if let (some (i, k1, r1, eq1), some (j, k2, r2, eq2)) := (idx1?, idx2?) then
        if i ≠ j then
          try
            let neIJ ← mkDecideProof (← mkAppM ``Ne #[mkNatLit i, mkNatLit j])
            let prf ← mkAppM ``CIL.Safety.WritableHomes.distinct
              #[whProof, mkNatLit i, mkNatLit j, k1, k2, r1, r2, neIJ, eq1, eq2]
            return some prf
          catch _ => pure ()
      for (slotIdx, kindExpr, homeRef, slotEq) in (#[idx1?, idx2?].filterMap id) do
        try
          let p ← mkAppM ``CIL.Safety.WritableHomes.home_bound
            #[whProof, mkNatLit slotIdx, kindExpr, homeRef, slotEq]
          let hAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) homeRef)
          lowerBounds := lowerBounds.push (lower, hAlloc, p)
        catch _ => pure ()
    else if let some #[callerMem, _, _, homeRef] := argumentsOf? dt `CIL.Safety.EntryHome 4 then
      let hAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) homeRef)
      if (← withNewMCtxDepth (isDefEq hAlloc a1)) || (← withNewMCtxDepth (isDefEq hAlloc a2)) then
        if (← getEnv).contains `CIL.Safety.EntryHome.fresh then
          try
            let p ← mkAppM `CIL.Safety.EntryHome.fresh #[proof]
            lowerBounds := lowerBounds.push
              (mkApp (mkConst ``Memory.nextIdentity) callerMem, hAlloc, p)
          catch _ => pure ()
    else if let some #[callerMem, _, _, _, homeRef] :=
        argumentsOf? dt `CIL.Safety.NumericEntryHome 5 then
      let hAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) homeRef)
      if (← withNewMCtxDepth (isDefEq hAlloc a1)) || (← withNewMCtxDepth (isDefEq hAlloc a2)) then
        if (← getEnv).contains `CIL.Safety.NumericEntryHome.fresh then
          try
            let p ← mkAppM `CIL.Safety.NumericEntryHome.fresh #[proof]
            lowerBounds := lowerBounds.push
              (mkApp (mkConst ``Memory.nextIdentity) callerMem, hAlloc, p)
          catch _ => pure ()
    else if let some #[srcMem, _, tempRef, _] :=
        argumentsOf? dt `CIL.Safety.ConstructStorage 4 then
      let tAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) tempRef)
      if (← withNewMCtxDepth (isDefEq tAlloc a1)) || (← withNewMCtxDepth (isDefEq tAlloc a2)) then
        if (← getEnv).contains `CIL.Safety.ConstructStorage.fresh_le then
          try
            let p ← mkAppM `CIL.Safety.ConstructStorage.fresh_le #[proof]
            lowerBounds := lowerBounds.push
              (mkApp (mkConst ``Memory.nextIdentity) srcMem, tAlloc, p)
          catch _ => pure ()
    else if let some #[_, _, lhs, rhs] := argumentsOf? dt ``LE.le 4 then
      let rN ← normalizeAlloc rhs
      if (← withNewMCtxDepth (isDefEq rN a1)) || (← withNewMCtxDepth (isDefEq rN a2)) then
        lowerBounds := lowerBounds.push (lhs, rN, proof)
  -- 3. Caller allocation `< watermark ≤ home allocation` (deduplicated by `(w, boundedAlloc)`).
  let mut triedPairs : Array (Expr × Expr) := #[]
  for (w, boundedAlloc, leProof) in lowerBounds do
    if ← triedPairs.anyM fun (tw, ta) => do
        if tw == w && ta == boundedAlloc then return true
        if ← withNewMCtxDepth (isDefEq tw w) then withNewMCtxDepth (isDefEq ta boundedAlloc)
        else return false then
      continue
    triedPairs := triedPairs.push (w, boundedAlloc)
    if ← withNewMCtxDepth (isDefEq boundedAlloc a2) then
      if let some ltProof ← proveAllocBoundLt ctx a1 w then
        return some (← mkAppM ``Nat.ne_of_lt #[← mkAppM ``Nat.lt_of_lt_of_le #[ltProof, leProof]])
    if ← withNewMCtxDepth (isDefEq boundedAlloc a1) then
      if let some ltProof ← proveAllocBoundLt ctx a2 w then
        return some (← mkAppM ``Nat.ne_of_gt #[← mkAppM ``Nat.lt_of_lt_of_le #[ltProof, leProof]])
  return none

open Lean Elab Tactic Meta in
/-- Prove `Apart r1 w1 (r2, w2)` from allocation inequality, disjoint constant offsets on the
    same base reference, or existing `Apart` / `WordsDisjoint` hypotheses. -/
private def proveApart (ctx : PreconditionMemCtx) (r1 w1 r2 w2 : Expr) :
    TacticM (Option Expr) := do
  let a1 := mkApp (mkConst ``Reference.allocation) r1
  let a2 := mkApp (mkConst ``Reference.allocation) r2
  let apartTarget ← mkAppM ``CIL.Safety.Apart #[r1, w1, ← mkAppM ``Prod.mk #[r2, w2]]
  if let some neProof ← proveAllocNe ctx a1 a2 then
    try
      let off1 := mkApp (mkConst ``Reference.offset) r1
      let off2 := mkApp (mkConst ``Reference.offset) r2
      let rhsDisj ← mkAppM ``Or #[
        ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off1, w1], off2],
        ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off2, w2], off1]]
      let lhsProp ← mkAppM ``Ne #[a1, a2]
      let prf := mkApp2 (mkConst ``id [Level.zero]) apartTarget
        (mkApp3 (mkConst ``Or.inl) lhsProp rhsDisj neProof)
      return some prf
    catch _ => pure ()
  -- Same allocation with disjoint constant offsets (reduce `r1`/`r2` to `Reference.mk`, not the
  -- `Nat` offset sum, so `splitNatOffset` sees `base.offset + delta` instead of `Nat.succ`).
  let extractOffset (r : Expr) : MetaM Expr := do
    match argumentsOf? (← whnf r) ``Reference.mk 2 with
    | some #[_, o] => return o
    | _ => return mkApp (mkConst ``Reference.offset) r
  let (b1, d1) ← splitNatOffset (← extractOffset r1)
  let (b2, d2) ← splitNatOffset (← extractOffset r2)
  if ← withNewMCtxDepth (isDefEq b1 b2) then
    if let (some w1n, some w2n) := (← getNatValue? (← whnf w1), ← getNatValue? (← whnf w2)) then
      if d1 + w1n ≤ d2 || d2 + w2n ≤ d1 then
        let savedO ← saveState
        try
          let prf ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
            (← `(by
              unfold CIL.Safety.Apart
              dsimp only
              first
              | exact Or.inr (Or.inl (by omega))
              | exact Or.inr (Or.inr (by omega))))
            (some apartTarget)
          let prf ← instantiateMVars prf
          unless prf.hasMVar do return some prf
        catch _ => savedO.restore
  -- Direct or symmetric `Apart` / `WordsDisjoint` hypothesis.
  for (proof, dt) in ctx.hyps do
    if let some #[hr1, hw1, hEntry] := argumentsOf? dt ``CIL.Safety.Apart 3 then
      if let some #[_, _, hr2, hw2] := argumentsOf? (← whnf hEntry) ``Prod.mk 4 then
        if (← withNewMCtxDepth (isDefEq hr1 r1)) && (← withNewMCtxDepth (isDefEq hw1 w1)) &&
            (← withNewMCtxDepth (isDefEq hr2 r2)) && (← withNewMCtxDepth (isDefEq hw2 w2)) then
          return some proof
        if (← withNewMCtxDepth (isDefEq hr1 r2)) && (← withNewMCtxDepth (isDefEq hw1 w2)) &&
            (← withNewMCtxDepth (isDefEq hr2 r1)) && (← withNewMCtxDepth (isDefEq hw2 w1)) then
          try return some (← mkAppM ``CIL.Safety.Apart.symm #[proof]) catch _ => pure ()
    else if let some #[hr1, hr2] := argumentsOf? dt ``CIL.Safety.WordsDisjoint 2 then
      if (← getNatValue? (← whnf w1)) == some 8 && (← getNatValue? (← whnf w2)) == some 8 then
        if (← withNewMCtxDepth (isDefEq hr1 r1)) && (← withNewMCtxDepth (isDefEq hr2 r2)) then
          return some proof
        if (← withNewMCtxDepth (isDefEq hr1 r2)) && (← withNewMCtxDepth (isDefEq hr2 r1)) then
          try return some (← mkAppM ``CIL.Safety.Apart.symm #[proof]) catch _ => pure ()
  return none

open Lean Elab Tactic Meta in
/-- Prove `∀ entry ∈ footprint, Apart r width entry` directly via `forall_mem_nil` /
    `forall_mem_cons` without tactic elaboration, normalizing non-literal footprint lists. -/
private def proveApartAll (ctx : PreconditionMemCtx) (r width footprint : Expr) :
    TacticM (Option Expr) := do
  let (entries, tail?) ← peelListPrefix footprint
  if tail?.isSome then return none
  let mut witnesses : Array Expr := #[]
  for entry in entries do
    let some #[_, _, er, ew] := argumentsOf? (← whnf entry) ``Prod.mk 4 | return none
    let some wProof ← proveApart ctx r width er ew | return none
    witnesses := witnesses.push wProof
  let entryTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
    (mkConst ``Reference) (mkConst ``Nat)
  let pred := Expr.lam `entry entryTy
    (mkApp3 (mkConst ``CIL.Safety.Apart) r width (mkBVar 0)) .default
  return some (← mkForallListMem entryTy pred entries witnesses)

open Lean Meta in
/-- Transport `StaticWorldValid descriptors` to `mem` across multi-hop chains of `enterFrame`,
    `write`, `CallResult.staticWorld`, and `FrameInvariants.staticWorld`. -/
private def transportStaticWorld (ctx : PreconditionMemCtx) (descriptors mem : Expr) :
    MetaM (Option Expr) := do
  let env ← getEnv
  let frontierRef ← IO.mkRef (#[] : Array (Expr × Expr))
  let visitedRef ← IO.mkRef (#[] : Array Expr)
  let descMatches (d : Expr) : MetaM Bool := do
    if d == descriptors then return true
    if ← withReducible (withNewMCtxDepth (isDefEq d descriptors)) then return true
    withNewMCtxDepth (isDefEq d descriptors)
  for (proof, dt) in ctx.hyps do
    if let some #[d, wMem] := argumentsOf? dt `CIL.Safety.StaticWorldValid 2 then
      if ← descMatches d then
        if ← exprMemEq wMem mem then return some proof
        let visited ← visitedRef.get
        if !(← visited.anyM fun v => exprMemEq v wMem) then
          visitedRef.set (visited.push wMem)
          frontierRef.modify (·.push (wMem, proof))
  if (← frontierRef.get).isEmpty then return none
  let pushNext (dst nextProof : Expr) : MetaM (Option Expr) := do
    if ← exprMemEq dst mem then return some nextProof
    let visited ← visitedRef.get
    if !(← visited.anyM fun v => exprMemEq v dst) then
      visitedRef.set (visited.push dst)
      frontierRef.modify (·.push (dst, nextProof))
    return none
  let mut head := 0
  while head < (← frontierRef.get).size do
    let (cur, curProof) := (← frontierRef.get)[head]!
    head := head + 1
    if env.contains `CIL.Safety.enterFrame_preserves_static_world then
      for (caller, entered, setupProof) in ctx.enterSetups do
        unless ← exprMemEq caller cur do continue
        let some fProof ← ctx.findFormed? caller | continue
        try
          let next ← mkAppOptM `CIL.Safety.enterFrame_preserves_static_world
            #[some descriptors, none, none, none, none, none,
              some fProof, some curProof, some setupProof]
          if let some hit ← pushNext entered next then return some hit
        catch _ => pure ()
    if env.contains ``CIL.Safety.write_preserves_static_world then
      for (src, dst, _, _, wProof) in ctx.writeEdges do
        unless ← exprMemEq src cur do continue
        try
          let next ← mkAppOptM ``CIL.Safety.write_preserves_static_world
            #[some descriptors, none, none, none, none, none, some curProof, some wProof]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
    for (prog, src, dst, callProof) in ctx.callEdges do
      unless ← exprMemEq src cur do continue
      let progDescs := mkApp (mkConst `CIL.Safety.programStaticDescriptors) prog
      unless ← descMatches progDescs do continue
      let some fProof ← ctx.findFormed? src | continue
      try
        let next ← mkAppM ``CIL.Safety.CallResult.staticWorld #[callProof, fProof, curProof]
        if let some hit ← pushNext dst next then return some hit
      catch _ => pure ()
    for (prog, src, dst, fiProof) in ctx.frameInvEdges do
      unless ← exprMemEq src cur do continue
      let progDescs := mkApp (mkConst `CIL.Safety.programStaticDescriptors) prog
      unless ← descMatches progDescs do continue
      try
        let next ← mkAppM ``CIL.Safety.FrameInvariants.staticWorld #[fiProof, curProof]
        if let some hit ← pushNext dst next then return some hit
      catch _ => pure ()
  return none

open Lean Elab Tactic Meta in
/-- Transport `ValidCall` from `vMem` to `mem` across multi-hop chains of `enterFrame`, `write`,
    `MemoryBelow` (with watermark weakening), `AccessBelow`, and `Confined` (empty footprint or
    apart inputs), constructing proof terms directly without tactic elaboration. -/
private def transportValidCall (ctx : PreconditionMemCtx) (vProof vMem vIn mem : Expr) :
    TacticM (Option Expr) := do
  let env ← getEnv
  if ← exprMemEq vMem mem then return some vProof
  let frontierRef ← IO.mkRef #[(vMem, vProof)]
  let visitedRef ← IO.mkRef #[vMem]
  let pushNext (dst nextProof : Expr) : MetaM (Option Expr) := do
    if ← exprMemEq dst mem then return some nextProof
    let visited ← visitedRef.get
    if !(← visited.anyM fun v => exprMemEq v dst) then
      visitedRef.set (visited.push dst)
      frontierRef.modify (·.push (dst, nextProof))
    return none
  let mut head := 0
  while head < (← frontierRef.get).size do
    let (cur, curProof) := (← frontierRef.get)[head]!
    head := head + 1
    if env.contains `CIL.Safety.ValidCall.after_enterFrame then
      for (caller, entered, setupProof) in ctx.enterSetups do
        unless ← exprMemEq caller cur do continue
        try
          let next ← mkAppM `CIL.Safety.ValidCall.after_enterFrame #[curProof, setupProof]
          if let some hit ← pushNext entered next then return some hit
        catch _ => pure ()
    if env.contains `CIL.Safety.ValidCall.after_write then
      for (src, dst, _, _, wProof) in ctx.writeEdges do
        unless ← exprMemEq src cur do continue
        try
          let next ← mkAppM `CIL.Safety.ValidCall.after_write #[curProof, wProof]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
    let curNext := mkApp (mkConst ``Memory.nextIdentity) cur
    if env.contains `CIL.Safety.ValidCall.after_memoryBelow then
      for (w, src, dst, belowProof) in ctx.belowEdges do
        unless ← exprMemEq src cur do continue
        let matchedBelow? : Option Expr ← do
          if w == curNext then pure (some belowProof)
          else if let some #[wM] := argumentsOf? w.consumeMData ``Memory.nextIdentity 1 then
            if ← exprMemEq wM cur then pure (some belowProof)
            else match ← chainNextIdentityLe ctx.nextLeEdges cur wM with
              | some lePrf =>
                try pure (some (← mkAppM ``CIL.Safety.MemoryBelow.weaken #[belowProof, lePrf]))
                catch _ => pure none
              | none => pure none
          else if ← withNewMCtxDepth (isDefEq w curNext) then pure (some belowProof)
          else pure none
        let some bProof := matchedBelow? | continue
        let some fDst ← ctx.findFormed? dst | continue
        try
          let next ← mkAppM `CIL.Safety.ValidCall.after_memoryBelow #[curProof, bProof, fDst]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
    if env.contains `CIL.Safety.ValidCall.after_below then
      for (w, src, dst, accBelow) in ctx.accessBelowEdges do
        unless ← exprMemEq src cur do continue
        let covers? : Option Expr ← do
          if w == curNext then pure (some (← mkAppM ``Nat.le_refl #[curNext]))
          else if let some #[wM] := argumentsOf? w.consumeMData ``Memory.nextIdentity 1 then
            chainNextIdentityLe ctx.nextLeEdges cur wM
          else if ← withNewMCtxDepth (isDefEq w curNext) then
            pure (some (← mkAppM ``Nat.le_refl #[curNext]))
          else pure none
        let some covers := covers? | continue
        let some fDst ← ctx.findFormed? dst | continue
        try
          let next ← mkAppM `CIL.Safety.ValidCall.after_below
            #[curProof, accBelow, covers, fDst]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
    if env.contains `CIL.Safety.ValidCall.after_confined then
      let viewTy := mkConst `CIL.Safety.ArgumentView
      let entryTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
        (mkConst ``Reference) (mkConst ``Nat)
      for (src, dst, fp, cProof) in ctx.confinedEdges do
        unless ← exprMemEq src cur do continue
        let some fDst ← ctx.findFormed? dst | continue
        if fp.isAppOf ``List.nil then
          try
            let innerPred := Expr.lam `entry entryTy
              (mkApp3 (mkConst ``CIL.Safety.Apart)
                (mkApp (mkConst `CIL.Safety.ArgumentView.reference) (mkBVar 2))
                (mkApp (mkConst `CIL.Safety.ArgumentView.width) (mkBVar 2))
                (mkBVar 0)) .default
            let innerNil := mkApp2 (mkConst ``CIL.Safety.forall_mem_nil [Level.zero])
              entryTy innerPred
            let apartAll := Expr.lam `input viewTy
              (Expr.lam `_ (mkApp5 (mkConst ``Membership.mem [Level.zero, Level.zero])
                viewTy (mkApp (mkConst ``List [Level.zero]) viewTy)
                (mkApp (mkConst ``List.instMembership [Level.zero]) viewTy)
                vIn (mkBVar 0)) innerNil .default) .default
            let next ← mkAppM `CIL.Safety.ValidCall.after_confined
              #[curProof, cProof, fDst, apartAll]
            if let some hit ← pushNext dst next then return some hit
          catch _ => pure ()
        else
          let (inEntries, inTail?) ← peelListPrefix vIn
          if inTail?.isSome then continue
          let mut inWitnesses : Array Expr := #[]
          let mut allOk := true
          for view in inEntries do
            let some #[vRef, vW] := argumentsOf? (← whnf view) `CIL.Safety.ArgumentView.mk 2
              | allOk := false; break
            let some apartAll ← proveApartAll ctx vRef vW fp | allOk := false; break
            inWitnesses := inWitnesses.push apartAll
          if allOk then
            try
              let outerPred := Expr.lam `input viewTy
                (Expr.forallE `entry entryTy
                  (Expr.forallE `member
                    (mkApp5 (mkConst ``Membership.mem [Level.zero, Level.zero])
                      entryTy (mkApp (mkConst ``List [Level.zero]) entryTy)
                      (mkApp (mkConst ``List.instMembership [Level.zero]) entryTy)
                      fp (mkBVar 0))
                    (mkApp3 (mkConst ``CIL.Safety.Apart)
                      (mkApp (mkConst `CIL.Safety.ArgumentView.reference) (mkBVar 2))
                      (mkApp (mkConst `CIL.Safety.ArgumentView.width) (mkBVar 2))
                      (mkBVar 1)) .default) .default) .default
              let apartPrf ← mkForallListMem viewTy outerPred inEntries inWitnesses
              let next ← mkAppM `CIL.Safety.ValidCall.after_confined
                #[curProof, cProof, fDst, apartPrf]
              if let some hit ← pushNext dst next then return some hit
            catch _ => pure ()
  return none

open Lean Meta in
/-- Transport `WritableHomes` from `hMem` to `mem` across multi-hop chains of `write`, `Confined`,
    and `MemoryBelow` (including weakened higher watermarks). -/
private def transportWritableHomes (ctx : PreconditionMemCtx) (whProof hMem mem : Expr) :
    MetaM (Option Expr) := do
  let env ← getEnv
  if ← exprMemEq hMem mem then return some whProof
  let frontierRef ← IO.mkRef #[(hMem, whProof)]
  let visitedRef ← IO.mkRef #[hMem]
  let pushNext (dst nextProof : Expr) : MetaM (Option Expr) := do
    if ← exprMemEq dst mem then return some nextProof
    let visited ← visitedRef.get
    if !(← visited.anyM fun v => exprMemEq v dst) then
      visitedRef.set (visited.push dst)
      frontierRef.modify (·.push (dst, nextProof))
    return none
  let mut head := 0
  while head < (← frontierRef.get).size do
    let (cur, curProof) := (← frontierRef.get)[head]!
    head := head + 1
    if env.contains `CIL.Safety.WritableHomes.after_write then
      for (src, dst, _, _, wProof) in ctx.writeEdges do
        unless ← exprMemEq src cur do continue
        try
          let next ← mkAppM `CIL.Safety.WritableHomes.after_write #[curProof, wProof]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
    if env.contains `CIL.Safety.WritableHomes.after_confined then
      for (src, dst, _, cProof) in ctx.confinedEdges do
        unless ← exprMemEq src cur do continue
        let some fCur ← ctx.findFormed? cur | continue
        try
          let next ← mkAppM `CIL.Safety.WritableHomes.after_confined #[curProof, cProof, fCur]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
    if env.contains `CIL.Safety.WritableHomes.after_below then
      let curNext := mkApp (mkConst ``Memory.nextIdentity) cur
      for (w, src, dst, belowProof) in ctx.belowEdges do
        unless ← exprMemEq src cur do continue
        let matchedBelow? : Option Expr ← do
          if w == curNext then pure (some belowProof)
          else if let some #[wM] := argumentsOf? w.consumeMData ``Memory.nextIdentity 1 then
            if ← exprMemEq wM cur then pure (some belowProof)
            else match ← chainNextIdentityLe ctx.nextLeEdges cur wM with
              | some lePrf =>
                try pure (some (← mkAppM ``CIL.Safety.MemoryBelow.weaken #[belowProof, lePrf]))
                catch _ => pure none
              | none => pure none
          else if ← withNewMCtxDepth (isDefEq w curNext) then pure (some belowProof)
          else pure none
        let some bProof := matchedBelow? | continue
        let some fCur ← ctx.findFormed? cur | continue
        try
          let next ← mkAppM `CIL.Safety.WritableHomes.after_below #[curProof, fCur, bProof]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
  return none

open Lean Elab Tactic Meta in
/-- Transport `access aMem aRef aWidth 1 true = .ok ()` to `mem` across multi-hop chains of
    `write`, `Confined`, `MemoryBelow`, and `AccessBelow`. -/
private def transportWriteAccess (ctx : PreconditionMemCtx)
    (aProof aMem aRef aWidth mem : Expr) : TacticM (Option Expr) := do
  let env ← getEnv
  if ← exprMemEq aMem mem then return some aProof
  let aAlloc := mkApp (mkConst ``Reference.allocation) aRef
  let frontierRef ← IO.mkRef #[(aMem, aProof)]
  let visitedRef ← IO.mkRef #[aMem]
  let pushNext (dst nextProof : Expr) : MetaM (Option Expr) := do
    if ← exprMemEq dst mem then return some nextProof
    let visited ← visitedRef.get
    if !(← visited.anyM fun v => exprMemEq v dst) then
      visitedRef.set (visited.push dst)
      frontierRef.modify (·.push (dst, nextProof))
    return none
  let mut head := 0
  while head < (← frontierRef.get).size do
    let (cur, curProof) := (← frontierRef.get)[head]!
    head := head + 1
    if env.contains `CIL.Safety.write_preserves_access_below &&
        env.contains `CIL.Safety.AccessBelow.access then
      for (src, dst, _, _, wProof) in ctx.writeEdges do
        unless ← exprMemEq src cur do continue
        let some fCur ← ctx.findFormed? cur | continue
        try
          let bound ← mkAppM ``Memory.WellFormed.access_bound #[fCur, curProof]
          let accB ← mkAppM `CIL.Safety.write_preserves_access_below
            #[wProof, mkApp (mkConst ``Memory.nextIdentity) cur]
          let next ← mkAppM `CIL.Safety.AccessBelow.access #[accB, curProof, bound]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
    for (src, dst, _, cProof) in ctx.confinedEdges do
      unless ← exprMemEq src cur do continue
      let some fCur ← ctx.findFormed? cur | continue
      try
        let bound ← mkAppM ``Memory.WellFormed.access_bound #[fCur, curProof]
        let eqAcc ← mkAppM ``CIL.Safety.Confined.access_write
          #[cProof, aRef, bound, aWidth, mkNatLit 1]
        let next ← mkEqTrans eqAcc curProof
        if let some hit ← pushNext dst next then return some hit
      catch _ => pure ()
    for (w, src, dst, belowProof) in ctx.belowEdges do
      unless ← exprMemEq src cur do continue
      let some bound ← proveAllocBoundLt ctx aAlloc w | continue
      try
        let eqAcc ← mkAppOptM ``CIL.Safety.MemoryBelow.access
          #[none, none, none, some belowProof, some aRef, some bound,
            some aWidth, some (mkNatLit 1), some (mkConst ``Bool.true)]
        let next ← mkEqTrans eqAcc curProof
        if let some hit ← pushNext dst next then return some hit
      catch _ => pure ()
    if env.contains `CIL.Safety.AccessBelow.access then
      for (w, src, dst, accBelow) in ctx.accessBelowEdges do
        unless ← exprMemEq src cur do continue
        let some bound ← proveAllocBoundLt ctx aAlloc w | continue
        try
          let next ← mkAppM `CIL.Safety.AccessBelow.access #[accBelow, curProof, bound]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
  return none

open Lean Meta in
/-- Derive a clean length expression `lenExpr` and proof `bytesExpr.length = lenExpr` structurally
    for `numberBytes`, `List.replicate`, `ArgumentView.bytes`, `sequentialWordBytes`, `++`, and
    short list literals without unfolding `numberBytes` or its numeric argument. -/
private partial def proveBytesLength (bytesExpr : Expr) (fuel : Nat := 8) :
    MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let bC := bytesExpr.consumeMData
  let bR ← if bC.isAppOf ``CIL.Safety.numberBytes || bC.isAppOf ``List.replicate ||
      bC.isAppOf `CIL.Safety.ArgumentView.bytes || bC.isAppOf `CIL.Safety.sequentialWordBytes ||
      bC.isAppOf ``HAppend.hAppend || bC.isAppOf ``List.append ||
      bC.isAppOf ``List.cons || bC.isAppOf ``List.nil then pure bC
    else pure (← withReducible (whnf bC)).consumeMData
  if let some #[val, n] := argumentsOf? bR ``CIL.Safety.numberBytes 2 then
    return some (n, mkApp2 (mkConst ``CIL.Safety.numberBytes_length) val n)
  if let some #[_, n, x] := argumentsOf? bR ``List.replicate 3 then
    try
      return some (n, ← mkAppOptM ``List.length_replicate #[none, some n, some x])
    catch _ => pure ()
  if let some #[view, mem] := argumentsOf? bR `CIL.Safety.ArgumentView.bytes 2 then
    if env.contains `CIL.Safety.ArgumentView.bytes_length then
      try
        let prf ← mkAppM `CIL.Safety.ArgumentView.bytes_length #[view, mem]
        let lenExpr := mkApp (mkConst `CIL.Safety.ArgumentView.width) view
        return some (lenExpr, prf)
      catch _ => pure ()
  if let some #[words] := argumentsOf? bR `CIL.Safety.sequentialWordBytes 1 then
    if env.contains `CIL.Safety.sequentialWordBytes_length then
      try
        let prf ← mkAppM `CIL.Safety.sequentialWordBytes_length #[words]
        let prfTy ← instantiateMVars (← inferType prf)
        if let some (_, _, rhs) := prfTy.consumeMData.eq? then
          let (wordItems, wordTail?) ← peelListPrefix words
          if wordTail?.isNone then
            let lit := mkNatLit (8 * wordItems.size)
            let eqLitTy ← mkEq rhs lit
            let litEq := mkApp2 (mkConst ``id [Level.zero]) eqLitTy (← mkEqRefl lit)
            let full ← mkEqTrans prf litEq
            let byteTy := mkApp (mkConst ``BitVec) (mkNatLit 8)
            let targetTy ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) byteTy bytesExpr) lit
            return some (lit, mkApp2 (mkConst ``id [Level.zero]) targetTy full)
          return some (rhs, prf)
      catch _ => pure ()
  if fuel > 0 then
    let appendPair? : Option (Expr × Expr) :=
      if let some #[_, _, _, _, l, r] := argumentsOf? bR ``HAppend.hAppend 6 then some (l, r)
      else if let some #[_, l, r] := argumentsOf? bR ``List.append 3 then some (l, r)
      else none
    if let some (l, r) := appendPair? then
      if let (some (lLen, lPrf), some (rLen, rPrf)) :=
          (← proveBytesLength l (fuel - 1), ← proveBytesLength r (fuel - 1)) then
        try
          let appEq ← mkAppOptM ``List.length_append #[none, some l, some r]
          let addCongr ← mkAppM ``congrArg #[mkConst ``Nat.add, lPrf]
          let sumEq ← mkAppM ``congr #[addCongr, rPrf]
          let combined ← mkEqTrans appEq sumEq
          let sumExpr ← mkAppM ``HAdd.hAdd #[lLen, rLen]
          if let (some ln, some rn) :=
              (← getNatValue? (← whnf lLen), ← getNatValue? (← whnf rLen)) then
            let lit := mkNatLit (ln + rn)
            let eqLitTy ← mkEq sumExpr lit
            let litEq := mkApp2 (mkConst ``id [Level.zero]) eqLitTy (← mkEqRefl lit)
            let full ← mkEqTrans combined litEq
            let byteTy := mkApp (mkConst ``BitVec) (mkNatLit 8)
            let targetTy ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) byteTy bytesExpr) lit
            return some (lit, mkApp2 (mkConst ``id [Level.zero]) targetTy full)
          return some (sumExpr, combined)
        catch _ => pure ()
  -- Count explicit cons cells without unfolding inner byte expressions.
  let mut cur := bR
  let mut count : Nat := 0
  let mut closed := false
  while count ≤ 64 do
    if cur.isAppOf ``List.nil then
      closed := true
      break
    if let some #[_, _, tl] := argumentsOf? cur ``List.cons 3 then
      count := count + 1
      cur := tl.consumeMData
    else
      break
  if closed then
    let lit := mkNatLit count
    let byteTy := mkApp (mkConst ``BitVec) (mkNatLit 8)
    let lenLhs := mkApp2 (mkConst ``List.length [Level.zero]) byteTy bytesExpr
    if ← withReducible (withNewMCtxDepth (isDefEq lenLhs lit)) then
      let eqTy ← mkEq lenLhs lit
      return some (lit, mkApp2 (mkConst ``id [Level.zero]) eqTy (← mkEqRefl lit))
  -- Check local context for an explicit `bytesExpr.length = w` or `read _ _ w _ = .ok bytesExpr`.
  let byteTy := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let lenLhs := mkApp2 (mkConst ``List.length [Level.zero]) byteTy bytesExpr
  for decl in ← getLCtx do
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    if let some (_, lhs, rhs) := dt.eq? then
      if let some #[_, bs] := argumentsOf? lhs.consumeMData ``List.length 2 then
        if bs == bytesExpr || (← withReducible (withNewMCtxDepth (isDefEq bs bytesExpr))) then
          let rhsC := rhs.consumeMData
          if rhsC != lenLhs then
            let eqTy ← mkEq lenLhs rhsC
            return some (rhsC, mkApp2 (mkConst ``id [Level.zero]) eqTy decl.toExpr)
      if env.contains ``CIL.Safety.read_length then
        if let some #[_, _, rWidth, _] := argumentsOf? lhs.consumeMData ``CIL.Safety.read 4 then
          if let some #[_, _, okBytes] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
            let okC := okBytes.consumeMData
            if okC == bytesExpr || (← withReducible (withNewMCtxDepth (isDefEq okC bytesExpr))) then
              let wC := rWidth.consumeMData
              if !wC.isAppOf ``List.length then
                try
                  let raw ← mkAppM ``CIL.Safety.read_length #[decl.toExpr]
                  let eqTy ← mkEq lenLhs wC
                  return some (wC, mkApp2 (mkConst ``id [Level.zero]) eqTy raw)
                catch _ => pure ()
  -- Unfold one step of a non-CIL consumer byte helper (such as `limbBytes`) and recurse, keeping
  -- the consumer expression un-unfolded on the LHS of the returned length proof.
  if fuel > 0 then
    if let some fnName := bR.getAppFn.constName? then
      if fnName.getRoot != `CIL && fnName != ``List.cons && fnName != ``List.nil &&
          fnName != ``List.replicate && fnName != ``List.append && fnName != ``HAppend.hAppend then
        if let some (.defnInfo _) := env.find? fnName then
          if let some unfolded ← unfoldDefinition? bR then
            let unfolded := unfolded.headBeta.consumeMData
            if unfolded != bR then
              if let some (lenE, lenP) ← proveBytesLength unfolded (fuel - 1) then
                let eqTy ← mkEq lenLhs lenE
                return some (lenE, mkApp2 (mkConst ``id [Level.zero]) eqTy lenP)
  return none

open Lean Meta in
/-- Prove `bytesExpr.length = widthExpr` without running `.default` `isDefEq` on `numberBytes`
    terms (so large SIMD payloads never trigger 16× `numberBytes` kernel unfolding). -/
private def proveBytesLengthEq (bytesExpr widthExpr : Expr) : MetaM (Option Expr) := do
  let byteTy := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let lenLhs := mkApp2 (mkConst ``List.length [Level.zero]) byteTy bytesExpr
  let targetTy ← mkEq lenLhs widthExpr
  if let some (lenExpr, lenPrf) ← proveBytesLength bytesExpr then
    let sameLen ← do
      if lenExpr == widthExpr then pure true
      else if ← withReducible (withNewMCtxDepth (isDefEq lenExpr widthExpr)) then pure true
      else
        match ← getNatValue? (← whnf lenExpr), ← getNatValue? (← whnf widthExpr) with
        | some a, some b => pure (a == b)
        | _, _ => pure false
    if sameLen then
      try
        let eqRestTy ← mkEq lenExpr widthExpr
        let eqRest := mkApp2 (mkConst ``id [Level.zero]) eqRestTy (← mkEqRefl widthExpr)
        let prf ← mkEqTrans lenPrf eqRest
        return some (mkApp2 (mkConst ``id [Level.zero]) targetTy prf)
      catch _ => pure ()
  if ← withReducible (withNewMCtxDepth (isDefEq lenLhs widthExpr)) then
    return some (mkApp2 (mkConst ``id [Level.zero]) targetTy (← mkEqRefl widthExpr))
  -- Check local context for an explicit `bytesExpr.length = widthExpr` hypothesis.
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    if dt == targetTy || (← withReducible (withNewMCtxDepth (isDefEq dt targetTy))) then
      return some decl.toExpr
  return none

open Lean Meta in
/-- Derive a readback proof from a checked `write` proof, rewriting `bytes.length` to its clean
    width via `write_readback_of_len` whenever `proveBytesLength` recognizes `wBytes`. -/
private def writeReadbackWithWidth (wProof wBytes : Expr) : MetaM (Expr × Expr) := do
  if let some (lenExpr, lenPrf) ← proveBytesLength wBytes then
    try
      let rb ← mkAppM ``CIL.Safety.write_readback_of_len #[wProof, lenPrf]
      return (lenExpr, rb)
    catch _ => pure ()
  let rb ← mkAppOptM ``CIL.Safety.write_readback #[none, none, none, none, none, some wProof]
  let wLen := mkApp2 (mkConst ``List.length [Level.zero])
    (mkApp (mkConst ``BitVec) (mkNatLit 8)) wBytes
  return (wLen, rb)

open Lean Elab Tactic Meta in
/-- Transport `read rMem rRef rWidth 1 = .ok bytes` to `mem` across multi-hop chains of
    `MemoryBelow` (any watermark above `rRef.allocation`), disjoint `write`s, and `Confined`
    calls whose footprint is apart from `(rRef, rWidth)`. -/
private def transportRead (ctx : PreconditionMemCtx) (rProof rMem rRef rWidth mem : Expr) :
    TacticM (Option Expr) := do
  if ← exprMemEq rMem mem then return some rProof
  let rAlloc := mkApp (mkConst ``Reference.allocation) rRef
  let frontierRef ← IO.mkRef #[(rMem, rProof)]
  let visitedRef ← IO.mkRef #[rMem]
  let pushNext (dst nextProof : Expr) : MetaM (Option Expr) := do
    if ← exprMemEq dst mem then return some nextProof
    let visited ← visitedRef.get
    if !(← visited.anyM fun v => exprMemEq v dst) then
      visitedRef.set (visited.push dst)
      frontierRef.modify (·.push (dst, nextProof))
    return none
  let mut head := 0
  while head < (← frontierRef.get).size do
    let (cur, curProof) := (← frontierRef.get)[head]!
    head := head + 1
    for (w, src, dst, belowProof) in ctx.belowEdges do
      unless ← exprMemEq src cur do continue
      let some bound ← proveAllocBoundLt ctx rAlloc w | continue
      try
        let eqRead ← mkAppOptM ``CIL.Safety.MemoryBelow.read
          #[none, none, none, some belowProof, some rRef, some bound,
            some rWidth, some (mkNatLit 1)]
        let next ← mkEqTrans eqRead curProof
        if let some hit ← pushNext dst next then return some hit
      catch _ => pure ()
    for (src, dst, targetRef, bytes, wProof) in ctx.writeEdges do
      unless ← exprMemEq src cur do continue
      let apartProof? ← match ← proveBytesLength bytes with
        | some (lenExpr, lenPrf) =>
          match ← proveApart ctx rRef rWidth targetRef lenExpr with
          | some ap =>
            try pure (some (← mkAppM ``CIL.Safety.Apart.of_len_eq #[lenPrf, ap]))
            catch _ => pure none
          | none => pure none
        | none =>
          let targetWidth := mkApp2 (mkConst ``List.length [Level.zero])
            (mkApp (mkConst ``BitVec) (mkNatLit 8)) bytes
          proveApart ctx rRef rWidth targetRef targetWidth
      let some apartProof := apartProof? | continue
      try
        let next ← mkAppM ``CIL.Safety.write_preserves_disjoint_read
          #[wProof, curProof, apartProof]
        if let some hit ← pushNext dst next then return some hit
      catch _ => pure ()
    for (src, dst, fp, cProof) in ctx.confinedEdges do
      unless ← exprMemEq src cur do continue
      let some fCur ← ctx.findFormed? cur | continue
      let some apartAll ← proveApartAll ctx rRef rWidth fp | continue
      try
        let next ← mkAppM ``CIL.Safety.Confined.read_apart #[cProof, fCur, curProof, apartAll]
        if let some hit ← pushNext dst next then return some hit
      catch _ => pure ()
  return none

open Lean Elab Tactic Meta in
/-- Prove `view.word m1 offset = view.word m2 offset` (directed or through a common ancestor)
    or equate `view.word m offset` with an arbitrary expression via `ctx.wordEqs` (`split`
    equalities) and `ArgumentView.word_below`. -/
private def proveWordEq (ctx : PreconditionMemCtx) (lhs rhs : Expr) :
    TacticM (Option Expr) := do
  let env ← getEnv
  unless env.contains `CIL.Safety.ArgumentView.word_below do return none
  let rec proveBetween (view m1 m2 off : Expr) : TacticM (Option Expr) := do
    if ← exprMemEq m1 m2 then
      return some (← mkEqRefl (mkApp3 (mkConst `CIL.Safety.ArgumentView.word) view m1 off))
    let vRef := mkApp (mkConst `CIL.Safety.ArgumentView.reference) view
    let vAlloc := mkApp (mkConst ``Reference.allocation) vRef
    let rec tryDir (mBefore mAfter : Expr) (flip : Bool) : TacticM (Option Expr) := do
      let mut triedW : Array Expr := #[]
      for (w, _, _, _) in ctx.belowEdges do
        if ← triedW.anyM fun tw => withNewMCtxDepth (isDefEq tw w) then continue
        triedW := triedW.push w
        let some belowPrf ← chainPreconditionBelow ctx w mBefore mAfter | continue
        let some boundPrf ← proveAllocBoundLt ctx vAlloc w | continue
        try
          let prf ← mkAppM `CIL.Safety.ArgumentView.word_below #[belowPrf, view, boundPrf, off]
          if flip then return some (← mkEqSymm prf) else return some prf
        catch _ => pure ()
      return none
    if let some hit ← tryDir m2 m1 false then return some hit
    if let some hit ← tryDir m1 m2 true then return some hit
    -- Common ancestor `m0` with `MemoryBelow w m0 m1` and `MemoryBelow w m0 m2`.
    let mut ancestors : Array Expr := #[]
    for (_, src, _, _) in ctx.belowEdges do
      if !(← ancestors.anyM fun a => exprMemEq a src) then
        ancestors := ancestors.push src
    for m0 in ancestors do
      if (← exprMemEq m0 m1) || (← exprMemEq m0 m2) then continue
      if let some p1 ← tryDir m0 m1 false then
        if let some p2 ← tryDir m0 m2 true then
          return some (← mkEqTrans p1 p2)
    return none
  let lhsC := lhs.consumeMData
  let rhsC := rhs.consumeMData
  if let (some #[v1, m1, o1], some #[v2, m2, o2]) :=
      (argumentsOf? lhsC `CIL.Safety.ArgumentView.word 3,
       argumentsOf? rhsC `CIL.Safety.ArgumentView.word 3) then
    if (← withNewMCtxDepth (isDefEq v1 v2)) && (← withNewMCtxDepth (isDefEq o1 o2)) then
      if let some hit ← proveBetween v1 m1 m2 o1 then return some hit
  if let some #[v, m, o] := argumentsOf? lhsC `CIL.Safety.ArgumentView.word 3 then
    for (ev, em, eo, erhs, eProof, isFlipped) in ctx.wordEqs do
      if (← withNewMCtxDepth (isDefEq ev v)) && (← withNewMCtxDepth (isDefEq eo o)) &&
          (← withNewMCtxDepth (isDefEq erhs rhsC)) then
        let eqAtEm ← if isFlipped then mkEqSymm eProof else pure eProof
        if let some bridge ← proveBetween v m em o then
          return some (← mkEqTrans bridge eqAtEm)
  if let some #[v, m, o] := argumentsOf? rhsC `CIL.Safety.ArgumentView.word 3 then
    for (ev, em, eo, erhs, eProof, isFlipped) in ctx.wordEqs do
      if (← withNewMCtxDepth (isDefEq ev v)) && (← withNewMCtxDepth (isDefEq eo o)) &&
          (← withNewMCtxDepth (isDefEq erhs lhsC)) then
        let eqAtEm ← if isFlipped then pure eProof else mkEqSymm eProof
        if let some bridge ← proveBetween v em m o then
          return some (← mkEqTrans eqAtEm bridge)
  return none

open Lean Elab Tactic Meta in
/-- Prove a single disjointness or apartness proposition (`Apart`, `WordsDisjoint`, `Ne`, `Not`,
    `Eq → False`, `Or (Ne ...) _`, or `Outside`) from `ctx`, reducing `Prod`/`ArgumentView`
    projections on references and widths. -/
private def proveDisjointProp (ctx : PreconditionMemCtx) (prop : Expr) :
    TacticM (Option Expr) := do
  let p := prop.consumeMData
  if let some #[r1, w1, entry] := argumentsOf? p ``CIL.Safety.Apart 3 then
    let r1R ← whnfR r1
    let w1R ← whnfR w1
    let entryR ← whnf entry
    if let some #[_, _, r2, w2] := argumentsOf? entryR ``Prod.mk 4 then
      return ← proveApart ctx r1R w1R r2 w2
    let r2 := mkApp (mkConst ``Prod.fst [Level.zero, Level.zero]) entryR
    let w2 := mkApp (mkConst ``Prod.snd [Level.zero, Level.zero]) entryR
    return ← proveApart ctx r1R w1R (← whnfR r2) (← whnfR w2)
  if let some #[r1, r2] := argumentsOf? p ``CIL.Safety.WordsDisjoint 2 then
    return ← proveApart ctx (← whnfR r1) (mkNatLit 8) (← whnfR r2) (mkNatLit 8)
  let nePair? : Option (Expr × Expr) :=
    if let some #[_, l, r] := argumentsOf? p ``Ne 3 then some (l, r)
    else if let some #[inner] := argumentsOf? p ``Not 1 then
      match inner.consumeMData.eq? with
      | some (_, l, r) => some (l, r)
      | none => none
    else match p with
      | .forallE _ dom body _ =>
        if body.consumeMData.isConstOf ``False then
          match dom.consumeMData.eq? with
          | some (_, l, r) => some (l, r)
          | none => none
        else none
      | _ => none
  if let some (l, r) := nePair? then
    return ← proveAllocNe ctx (← whnfR l) (← whnfR r)
  if let some #[leftDisj, rightDisj] := argumentsOf? p ``Or 2 then
    let leftC := leftDisj.consumeMData
    let leftNe? : Option (Expr × Expr) :=
      if let some #[_, l, r] := argumentsOf? leftC ``Ne 3 then some (l, r)
      else if let some #[inner] := argumentsOf? leftC ``Not 1 then
        match inner.consumeMData.eq? with
        | some (_, l, r) => some (l, r)
        | none => none
      else match leftC with
        | .forallE _ dom body _ =>
          if body.consumeMData.isConstOf ``False then
            match dom.consumeMData.eq? with
            | some (_, l, r) => some (l, r)
            | none => none
          else none
        | _ => none
    if let some (l, r) := leftNe? then
      if let some nePrf ← proveAllocNe ctx (← whnfR l) (← whnfR r) then
        return some (mkApp3 (mkConst ``Or.inl) leftDisj rightDisj nePrf)
  if let some #[fp, idExpr, offExpr] := argumentsOf? p ``CIL.Safety.Outside 3 then
    let (entries, tail?) ← peelListPrefix fp
    if tail?.isNone then
      let entryTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
        (mkConst ``Reference) (mkConst ``Nat)
      let mut witnesses : Array Expr := #[]
      let mut ok := true
      for entry in entries do
        let some #[_, _, er, ew] := argumentsOf? (← whnf entry) ``Prod.mk 4
          | ok := false; break
        let eAlloc := mkApp (mkConst ``Reference.allocation) er
        if let some nePrf ← proveAllocNe ctx (← whnfR idExpr) eAlloc then
          let eOff := mkApp (mkConst ``Reference.offset) er
          let rhsDisj ← mkAppM ``Or #[
            ← mkAppM ``LT.lt #[offExpr, eOff],
            ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[eOff, ew], offExpr]]
          let lhsProp ← mkAppM ``Ne #[idExpr, eAlloc]
          witnesses := witnesses.push (mkApp3 (mkConst ``Or.inl) lhsProp rhsDisj nePrf)
        else
          ok := false; break
      if ok then
        let pred := Expr.lam `entry entryTy
          (mkApp2 (mkConst ``Or)
            (mkApp3 (mkConst ``Ne [Level.succ Level.zero]) (mkConst ``Nat) idExpr
              (mkApp (mkConst ``Reference.allocation)
                (mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero])
                  (mkConst ``Reference) (mkConst ``Nat) (mkBVar 0))))
            (mkApp2 (mkConst ``Or)
              (mkApp4 (mkConst ``LT.lt [Level.zero]) (mkConst ``Nat) (mkConst ``instLTNat) offExpr
                (mkApp (mkConst ``Reference.offset)
                  (mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero])
                    (mkConst ``Reference) (mkConst ``Nat) (mkBVar 0))))
              (mkApp4 (mkConst ``LE.le [Level.zero]) (mkConst ``Nat) (mkConst ``instLENat)
                (mkApp6 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero])
                  (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
                  (mkApp2 (mkConst ``instHAdd [Level.zero]) (mkConst ``Nat) (mkConst ``instAddNat))
                  (mkApp (mkConst ``Reference.offset)
                    (mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero])
                      (mkConst ``Reference) (mkConst ``Nat) (mkBVar 0)))
                  (mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero])
                    (mkConst ``Reference) (mkConst ``Nat) (mkBVar 0)))
                offExpr))) .default
        return some (← mkForallListMem entryTy pred entries witnesses)
  return none

open Lean Meta in
/-- Peel `rememberLocal` updates structurally to recover the value stored at `idx` without calling
    `.default` `whnf` on large `BitVec`/vector payloads. -/
private partial def lookupRememberedLocal? (known : Expr) (idx : Nat) : MetaM (Option Expr) := do
  let k := known.consumeMData
  if let some #[inner, slotIdx, valExpr] := argumentsOf? k `CIL.Safety.rememberLocal 3 then
    if let some n ← getNatValue? (← whnfR slotIdx) then
      if n == idx then return some valExpr.consumeMData
      return ← lookupRememberedLocal? inner idx
  if let .lam _ _ body _ := k then
    if body.consumeMData.isAppOfArity ``Option.none 1 then return none
  let app := (← whnf (mkApp k (mkNatLit idx))).consumeMData
  if let some #[_, valExpr] := argumentsOf? app ``Option.some 2 then
    return some valExpr.consumeMData
  return none

open Lean Elab Tactic Meta in
/-- Extract a direct `read` proof for `homeRef` from a `LocalSnapshots sMem sSlots sKnown`
    hypothesis when `homeRef` matches a remembered slot of `sSlots`. -/
private def readFromLocalSnapshots? (ctx : PreconditionMemCtx) (snapProof sMem sSlots sKnown : Expr)
    (targetRef : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let env ← getEnv
  let slotList ← homeSlotWitnesses ctx sSlots
  for (idx, kindExpr, homeRef, slotEq) in slotList do
    if homeRef != targetRef then
      if (← matchViewOffset homeRef targetRef).isNone then continue
    let some valExpr ← lookupRememberedLocal? sKnown idx | continue
    let kindW ← whnf kindExpr
    let valW := valExpr.consumeMData
    let optVal := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``CIL.Value) valW
    let knownEqType ← mkEq (mkApp sKnown (mkNatLit idx)) optVal
    let knownEq := mkApp2 (mkConst ``id [Level.zero]) knownEqType (← mkEqRefl optVal)
    let lemma? : Option (Name × Nat) :=
      if kindW.isConstOf ``CIL.LocalKind.word64 && valW.isAppOfArity ``CIL.Value.i64 1 then
        some (`CIL.Safety.LocalSnapshots.read_word64, 8)
      else if kindW.isConstOf ``CIL.LocalKind.vector128 && valW.isAppOfArity ``CIL.Value.v128 1 then
        some (`CIL.Safety.LocalSnapshots.read_vector128, 16)
      else if kindW.isConstOf ``CIL.LocalKind.vector256 && valW.isAppOfArity ``CIL.Value.v256 1 then
        some (`CIL.Safety.LocalSnapshots.read_vector256, 32)
      else if kindW.isConstOf ``CIL.LocalKind.vector512 && valW.isAppOfArity ``CIL.Value.v512 1 then
        some (`CIL.Safety.LocalSnapshots.read_vector512, 64)
      else none
    if let some (lemNm, wNat) := lemma? then
      if env.contains lemNm then
        try
          let prf ← mkAppM lemNm #[snapProof, knownEq, slotEq]
          return some (sMem, homeRef, mkNatLit wNat, prf)
        catch _ => pure ()
  return none

open Lean Elab Tactic Meta in
/-- Derive an atomic precondition conjunct that is not directly a top-level assumption, sharing
    `ctxRef` across all conjuncts of a single call and checking direct current-memory hypotheses
    before constructing `PreconditionMemCtx`. -/
private def closePreconditionConjunct (mvar : MVarId)
    (ctxRef : IO.Ref (Option PreconditionMemCtx)) : TacticM Bool := do
  let saved ← saveState
  try
    mvar.withContext do
      let env ← getEnv
      let target := (← instantiateMVars (← mvar.getType)).consumeMData
      let getCtx : TacticM PreconditionMemCtx := do
        if let some c ← ctxRef.get then return c
        let c ← collectMemoryContext
        ctxRef.set (some c)
        return c
      -- 1. `mem.WellFormed` (fast newest-first direct scan before unpacking full context).
      if target.isAppOfArity ``Memory.WellFormed 1 then
        let mem := target.appArg!
        let lctx ← getLCtx
        for step in [:lctx.numIndices] do
          let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
          if decl.isImplementationDetail then continue
          let dt := (← instantiateMVars decl.type).consumeMData
          if dt.isAppOfArity ``Memory.WellFormed 1 then
            if ← exprMemEq dt.appArg! mem then mvar.assign decl.toExpr; return true
          else if let some #[vMem, _, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
            if ← exprMemEq vMem mem then
              mvar.assign (← mkAppM `CIL.Safety.ValidCall.wellFormed #[decl.toExpr]); return true
          else if let some #[_, eMem] := argumentsOf? dt `CIL.Safety.EntryMemory 2 then
            if (← exprMemEq eMem mem) && env.contains `CIL.Safety.EntryMemory.wellFormed then
              mvar.assign (← mkAppM `CIL.Safety.EntryMemory.wellFormed #[decl.toExpr]); return true
          else if let some #[_, _, fMem, _, _, _] := argumentsOf? dt `CIL.Safety.LoopFrame 6 then
            if (← exprMemEq fMem mem) && env.contains `CIL.Safety.LoopFrame.wellFormed then
              mvar.assign (← mkAppM `CIL.Safety.LoopFrame.wellFormed #[decl.toExpr]); return true
          else if let some #[_, _, dstMem] := argumentsOf? dt ``CIL.Safety.FrameInvariants 3 then
            if ← exprMemEq dstMem mem then
              mvar.assign (← mkAppM ``CIL.Safety.FrameInvariants.formed #[decl.toExpr]); return true
          else if let some #[_, updMem, _, _] := argumentsOf? dt `CIL.Safety.ConstructStorage 4
              then
            if (← exprMemEq updMem mem) && env.contains `CIL.Safety.ConstructStorage.formed then
              mvar.assign (← mkAppM `CIL.Safety.ConstructStorage.formed #[decl.toExpr])
              return true
        if let some fProof ← (← getCtx).findFormed? mem then
          mvar.assign fProof
          return true
        return false
      -- 2. `StaticWorldValid descriptors mem` (fast direct scan, then multi-hop transport).
      if let some #[descriptors, mem] := argumentsOf? target `CIL.Safety.StaticWorldValid 2 then
        let lctx ← getLCtx
        for step in [:lctx.numIndices] do
          let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
          if decl.isImplementationDetail then continue
          let dt := (← instantiateMVars decl.type).consumeMData
          if let some #[d, wMem] := argumentsOf? dt `CIL.Safety.StaticWorldValid 2 then
            if ← exprMemEq wMem mem then
              if d == descriptors || (← withReducible (withNewMCtxDepth (isDefEq d descriptors)))
                  then
                mvar.assign decl.toExpr
                return true
        if let some proof ← transportStaticWorld (← getCtx) descriptors mem then
          let savedA ← saveState
          if ← isDefEq (← inferType proof) target then
            mvar.assign proof
            return true
          savedA.restore
        return false
      -- 3 & 4. Allocation inequalities, `Apart`, `WordsDisjoint`, `Or`, `Outside`,
      --        `List.Pairwise`, and 2- or 4-binder quantified list apartness/inequality.
      if target.isAppOf ``Ne || target.isAppOf ``Not || target.isAppOf ``CIL.Safety.Apart ||
          target.isAppOf ``CIL.Safety.WordsDisjoint || target.isAppOf ``Or ||
          target.isAppOf ``CIL.Safety.Outside then
        if let some prf ← proveDisjointProp (← getCtx) target then
          let savedA ← saveState
          if ← isDefEq (← inferType prf) target then
            mvar.assign prf
            return true
          savedA.restore
      if let some #[elemTy, rel, xs] := argumentsOf? target ``List.Pairwise 3 then
        let ctx ← getCtx
        let (items, tail?) ← peelListPrefix xs
        if tail?.isNone then
          let mut pairProofs : Array (Array Expr) := #[]
          let mut allOk := true
          for i in [:items.size] do
            let mut row : Array Expr := #[]
            for j in [(i + 1):items.size] do
              let pairProp := (mkApp2 rel items[i]! items[j]!).headBeta
              let some pp ← proveDisjointProp ctx pairProp | allOk := false; break
              row := row.push pp
            if !allOk then break
            pairProofs := pairProofs.push row
          if allOk then
            let savedP ← saveState
            try
              let mut accProof := mkApp2 (mkConst ``List.Pairwise.nil [Level.zero]) elemTy rel
              let mut accList := mkApp (mkConst ``List.nil [Level.zero]) elemTy
              for rev in [:items.size] do
                let i := items.size - 1 - rev
                let a := items[i]!
                let tailItems := items.extract (i + 1) items.size
                let pred := Expr.lam `b elemTy ((mkApp2 rel a (mkBVar 0)).headBeta) .default
                let headAll ← mkForallListMem elemTy pred tailItems pairProofs[i]!
                accProof := mkApp6 (mkConst ``List.Pairwise.cons [Level.zero])
                  elemTy rel a accList headAll accProof
                accList := mkApp3 (mkConst ``List.cons [Level.zero]) elemTy a accList
              if ← isDefEq (← inferType accProof) target then
                mvar.assign accProof
                return true
            catch _ => pure ()
            savedP.restore
      if target.isForall then
        let ctx ← getCtx
        if let some prf ← proveDisjointProp ctx target then
          let savedA ← saveState
          if ← isDefEq (← inferType prf) target then
            mvar.assign prf
            return true
          savedA.restore
        let savedF ← saveState
        try
          let resolved ← forallTelescope target fun xs body => do
            if xs.size == 2 then
              let memTy := (← instantiateMVars (← inferType xs[1]!)).consumeMData
              if let some #[elemTy, _, _, listExpr, elem] := argumentsOf? memTy ``Membership.mem 5
                  then
                if ← withNewMCtxDepth (isDefEq elem xs[0]!) then
                  let (items, tail?) ← peelListPrefix listExpr
                  if tail?.isNone then
                    let mut witnesses : Array Expr := #[]
                    let mut ok := true
                    for item in items do
                      let inst := body.replaceFVar xs[0]! item
                      let some w ← proveDisjointProp ctx inst | ok := false; break
                      witnesses := witnesses.push w
                    if ok then
                      let pred := Expr.lam `x elemTy (body.abstract #[xs[0]!]) .default
                      return some (← mkForallListMem elemTy pred items witnesses)
            else if xs.size == 4 then
              let memTy1 := (← instantiateMVars (← inferType xs[1]!)).consumeMData
              let memTy2 := (← instantiateMVars (← inferType xs[3]!)).consumeMData
              if let (some #[ty1, _, _, list1, e1], some #[ty2, _, _, list2, e2]) :=
                  (argumentsOf? memTy1 ``Membership.mem 5,
                   argumentsOf? memTy2 ``Membership.mem 5) then
                if (← withNewMCtxDepth (isDefEq e1 xs[0]!)) &&
                    (← withNewMCtxDepth (isDefEq e2 xs[2]!)) then
                  let (items1, tail1?) ← peelListPrefix list1
                  let (items2, tail2?) ← peelListPrefix list2
                  if tail1?.isNone && tail2?.isNone then
                    let mut outerWitnesses : Array Expr := #[]
                    let mut ok := true
                    for a in items1 do
                      let mut innerWitnesses : Array Expr := #[]
                      for b in items2 do
                        let inst := (body.replaceFVar xs[0]! a).replaceFVar xs[2]! b
                        let some w ← proveDisjointProp ctx inst | ok := false; break
                        innerWitnesses := innerWitnesses.push w
                      if !ok then break
                      let innerPred := Expr.lam `b ty2
                        ((body.replaceFVar xs[0]! a).abstract #[xs[2]!]) .default
                      let innerPrf ← mkForallListMem ty2 innerPred items2 innerWitnesses
                      outerWitnesses := outerWitnesses.push innerPrf
                    if ok then
                      let outerPred := Expr.lam `a ty1
                        (Expr.forallE `b ty2
                          (Expr.forallE `hb
                            (mkApp5 (mkConst ``Membership.mem [Level.zero, Level.zero])
                              ty2 (mkApp (mkConst ``List [Level.zero]) ty2)
                              (mkApp (mkConst ``List.instMembership [Level.zero]) ty2)
                              list2 (mkBVar 0))
                            (body.abstract #[xs[0]!, xs[2]!, xs[3]!]) .default) .default) .default
                      return some (← mkForallListMem ty1 outerPred items1 outerWitnesses)
            return none
          if let some prf := resolved then
            if ← isDefEq (← inferType prf) target then
              mvar.assign prf
              return true
        catch _ => pure ()
        savedF.restore
      -- 5. `ArgumentView.word` equality (directed, common-ancestor, or via `split` equalities)
      if let some (_, lhs, rhs) := target.eq? then
        if lhs.consumeMData.isAppOf `CIL.Safety.ArgumentView.word ||
            rhs.consumeMData.isAppOf `CIL.Safety.ArgumentView.word then
          if let some prf ← proveWordEq (← getCtx) lhs rhs then
            let savedW ← saveState
            if ← isDefEq (← inferType prf) target then
              mvar.assign prf
              return true
            savedW.restore
      -- 6. `read mem ref width 1 = .ok rhs`
      if let some (_, lhs, rhs) := target.eq? then
        if let some #[_, _, rhsBytes] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
          if let some #[mem, ref, widthExpr, alignExpr] :=
              argumentsOf? lhs ``CIL.Safety.read 4 then
            if (← getNatValue? (← whnf alignExpr)) == some 1 then
              let widthNat? ← getNatValue? (← whnf widthExpr)
              let rec tryAssignRead (readProof : Expr) : TacticM Bool := do
                let savedR ← saveState
                let rTy := (← instantiateMVars (← inferType readProof)).consumeMData
                let rhsBytesR ← whnfR rhsBytes
                let mut curProof := readProof
                let mut curTy := rTy
                -- Unify or bridge `numberBytes (BitVec.toNat w) 8` (for ghost mvars and `split`
                -- equalities on `ArgumentView.word`) without unfolding `numberBytes`.
                if let some #[tVal, tW] := argumentsOf? rhsBytesR ``numberBytes 2 then
                  let tValR ← whnfR tVal
                  if let some #[tBitWidth, tBv] := argumentsOf? tValR ``BitVec.toNat 2 then
                    let tBvR ← whnfR tBv
                    if let some (_, _, pRhs) := rTy.eq? then
                      if let some #[_, _, pBytes] :=
                          argumentsOf? (← whnfR pRhs) ``Except.ok 3 then
                        if let some #[pVal, _] := argumentsOf? (← whnfR pBytes) ``numberBytes 2
                            then
                          if let some #[_, pBv] :=
                              argumentsOf? (← whnfR pVal) ``BitVec.toNat 2 then
                            if tBvR.isMVar then
                              discard <| isDefEq tBvR pBv
                            else if (← getNatValue? (← whnf tBitWidth)) == some 64 then
                              let sameBv := pBv == tBvR ||
                                (← withReducible (withNewMCtxDepth (isDefEq pBv tBvR)))
                              unless sameBv do
                                if let some wEq ← proveWordEq (← getCtx) pBv tBvR then
                                  try
                                    let bvTy := mkApp (mkConst ``BitVec) (mkNatLit 64)
                                    let fn := Expr.lam `w bvTy
                                      (mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
                                        (mkConst ``CIL.Safety.Fault)
                                        (mkApp (mkConst ``List [Level.zero])
                                          (mkApp (mkConst ``BitVec) (mkNatLit 8)))
                                        (mkApp2 (mkConst ``numberBytes)
                                          (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) (mkBVar 0))
                                          tW)) .default
                                    let congr ← mkCongrArg fn wEq
                                    curProof ← mkEqTrans readProof congr
                                    let nextTy ← inferType curProof
                                    curTy := (← instantiateMVars nextTy).consumeMData
                                  catch _ => pure ()
                let allowDefaultEq ← do
                  if let (some (_, _, cRhs), some (_, _, tRhs)) := (curTy.eq?, target.eq?) then
                    if !cRhs.hasMVar && !tRhs.hasMVar then
                      pure (← checkEqBounded cRhs tRhs).isNone
                    else pure true
                  else pure true
                if curTy == target || (← withReducible (isDefEq curTy target)) ||
                    (allowDefaultEq && (← isDefEq curTy target)) then
                  mvar.assign curProof
                  return true
                savedR.restore
                return false
              -- Fast newest-first direct pass over top-level `read`, `write_readback`, and
              -- `LocalSnapshots` at `mem` before constructing `PreconditionMemCtx`.
              let lctx ← getLCtx
              for step in [:lctx.numIndices] do
                let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
                if decl.isImplementationDetail then continue
                let dt := (← instantiateMVars decl.type).consumeMData
                if let some (_, rlhs, rrhs) := dt.eq? then
                  if let some #[rMem, rRef, rWidth, rAlign] :=
                      argumentsOf? rlhs ``CIL.Safety.read 4 then
                    if (← exprMemEq rMem mem) && (← whnfR rrhs).isAppOfArity ``Except.ok 3 &&
                        (← getNatValue? (← whnf rAlign)) == some 1 then
                      if let some (_, true) ← matchViewOffset rRef ref then
                        if rWidth == widthExpr ||
                            (← withReducible (withNewMCtxDepth (isDefEq rWidth widthExpr))) ||
                            (← withNewMCtxDepth (isDefEq rWidth widthExpr)) then
                          if ← tryAssignRead decl.toExpr then return true
                  else if let some #[_, wRef, wBytes, wAlign] :=
                      argumentsOf? rlhs ``CIL.Safety.write 4 then
                    if let some #[_, _, dstMem] := argumentsOf? (← whnfR rrhs) ``Except.ok 3 then
                      if (← exprMemEq dstMem mem) && (← getNatValue? (← whnf wAlign)) == some 1 then
                        if let some (_, true) ← matchViewOffset wRef ref then
                          let savedW ← saveState
                          try
                            if let some lenPrf ← proveBytesLengthEq wBytes widthExpr then
                              let rb ← mkAppM ``CIL.Safety.write_readback_of_len
                                #[decl.toExpr, lenPrf]
                              if ← tryAssignRead rb then return true
                          catch _ => pure ()
                          savedW.restore
                else if let some #[sMem, sSlots, sKnown] :=
                    argumentsOf? dt `CIL.Safety.LocalSnapshots 3 then
                  if ← exprMemEq sMem mem then
                    for (idx, slotExpr) in ← (try listEntries sSlots catch _ => pure #[]) do
                      let some #[kindExpr, homeRef] :=
                          argumentsOf? (← whnf slotExpr) ``LocalSlot.bytes 2 | continue
                      if homeRef != ref then
                        let some (_, true) ← matchViewOffset homeRef ref | continue
                      let some valExpr ← lookupRememberedLocal? sKnown idx | continue
                      let kindW ← whnf kindExpr
                      let valW := valExpr.consumeMData
                      let lemma? : Option (Name × Nat) :=
                        if kindW.isConstOf ``CIL.LocalKind.word64 &&
                            valW.isAppOfArity ``CIL.Value.i64 1 then
                          some (`CIL.Safety.LocalSnapshots.read_word64, 8)
                        else if kindW.isConstOf ``CIL.LocalKind.vector128 &&
                            valW.isAppOfArity ``CIL.Value.v128 1 then
                          some (`CIL.Safety.LocalSnapshots.read_vector128, 16)
                        else if kindW.isConstOf ``CIL.LocalKind.vector256 &&
                            valW.isAppOfArity ``CIL.Value.v256 1 then
                          some (`CIL.Safety.LocalSnapshots.read_vector256, 32)
                        else if kindW.isConstOf ``CIL.LocalKind.vector512 &&
                            valW.isAppOfArity ``CIL.Value.v512 1 then
                          some (`CIL.Safety.LocalSnapshots.read_vector512, 64)
                        else none
                      if let some (lemNm, wNat) := lemma? then
                        if env.contains lemNm && widthNat? == some wNat then
                          let savedS ← saveState
                          try
                            let optVal := mkApp2 (mkConst ``Option.some [Level.zero])
                              (mkConst ``CIL.Value) valW
                            let knownEqType ← mkEq (mkApp sKnown (mkNatLit idx)) optVal
                            let knownEq := mkApp2 (mkConst ``id [Level.zero])
                              knownEqType (← mkEqRefl optVal)
                            let optSome := mkApp2 (mkConst ``Option.some [Level.zero])
                              (mkConst ``LocalSlot)
                              (mkApp2 (mkConst ``LocalSlot.bytes) kindExpr homeRef)
                            let getElemApp ← mkAppM ``GetElem?.getElem? #[sSlots, mkNatLit idx]
                            let slotEqType ← mkEq getElemApp optSome
                            let slotEq := mkApp2 (mkConst ``id [Level.zero])
                              slotEqType (← mkEqRefl optSome)
                            let prf ← mkAppM lemNm #[decl.toExpr, knownEq, slotEq]
                            if ← tryAssignRead prf then return true
                          catch _ => pure ()
                          savedS.restore
              let ctx ← getCtx
              -- 6a. Direct or transported `read` hypotheses (including `write_readback`,
              --     `NumericEntryHome.loaded`, `ConstructStorage.zeroed`, `LocalSnapshots`).
              --     Check current-memory candidates before transporting stale earlier ones.
              let mut directCands : Array (Expr × Expr × Expr × Expr) := #[]
              let mut earlierCands : Array (Expr × Expr × Expr × Expr) := #[]
              let pushCand (dir ear : Array (Expr × Expr × Expr × Expr))
                  (entry : Expr × Expr × Expr × Expr) :
                  MetaM (Array (Expr × Expr × Expr × Expr) × Array (Expr × Expr × Expr × Expr)) :=
                do
                  if ← exprMemEq entry.1 mem then return (dir.push entry, ear)
                  else return (dir, ear.push entry)
              for (proof, dt) in ctx.hyps do
                if let some (_, rlhs, rrhs) := dt.eq? then
                  if (← whnfR rrhs).isAppOfArity ``Except.ok 3 then
                    if let some #[rMem, rRef, rWidth, rAlign] :=
                        argumentsOf? rlhs ``CIL.Safety.read 4 then
                      if (← getNatValue? (← whnf rAlign)) == some 1 then
                        (directCands, earlierCands) ←
                          pushCand directCands earlierCands (rMem, rRef, rWidth, proof)
                else if let some #[_, eMem, kindExpr, _, homeRef] :=
                    argumentsOf? dt `CIL.Safety.NumericEntryHome 5 then
                  if env.contains `CIL.Safety.NumericEntryHome.loaded then
                    try
                      let loaded ← mkAppM `CIL.Safety.NumericEntryHome.loaded #[proof]
                      let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
                      (directCands, earlierCands) ←
                        pushCand directCands earlierCands (eMem, homeRef, wExpr, loaded)
                    catch _ => pure ()
                else if let some #[_, updMem, tempRef, sizeExpr] :=
                    argumentsOf? dt `CIL.Safety.ConstructStorage 4 then
                  if env.contains `CIL.Safety.ConstructStorage.zeroed then
                    try
                      let zeroed ← mkAppM `CIL.Safety.ConstructStorage.zeroed #[proof]
                      (directCands, earlierCands) ←
                        pushCand directCands earlierCands (updMem, tempRef, sizeExpr, zeroed)
                    catch _ => pure ()
                else if let some #[sMem, sSlots, sKnown] :=
                    argumentsOf? dt `CIL.Safety.LocalSnapshots 3 then
                  if let some hit ← readFromLocalSnapshots? ctx proof sMem sSlots sKnown ref then
                    (directCands, earlierCands) ← pushCand directCands earlierCands hit
              for (_, dstMem, wRef, wBytes, wProof) in ctx.writeEdges do
                if (← matchViewOffset wRef ref).isSome then
                  try
                    let (wLen, rb) ← writeReadbackWithWidth wProof wBytes
                    (directCands, earlierCands) ←
                      pushCand directCands earlierCands (dstMem, wRef, wLen, rb)
                  catch _ => pure ()
              let candidateReads := directCands.reverse ++ earlierCands.reverse
              for (rMem, rRef, rWidth, rProof) in candidateReads do
                let some (deltaExpr, isExactRef) ← matchViewOffset rRef ref | continue
                let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                let some carried ← transportRead ctx rProof rMem rRef rWidth mem | continue
                if isExactRef && (rWidth == widthExpr ||
                    (← withReducible (withNewMCtxDepth (isDefEq rWidth widthExpr))) ||
                    (← withNewMCtxDepth (isDefEq rWidth widthExpr))) then
                  if ← tryAssignRead carried then return true
                if let (some wNat, some rwNat) := (widthNat?, ← getNatValue? (← whnf rWidth)) then
                  if 0 < wNat && deltaNat + wNat ≤ rwNat then
                    if let some formedProof ← ctx.findFormed? mem then
                      let savedS ← saveState
                      try
                        let fT ← Term.exprToSyntax formedProof
                        let rT ← Term.exprToSyntax carried
                        let wT := Syntax.mkNumLit (toString wNat)
                        let slicedT ← if isExactRef && deltaNat == 0 then
                            pure (Syntax.mkApp (mkCIdent ``CIL.Safety.read_slice_bytes_zero)
                              #[fT, rT, wT,
                                ← `(by (try dsimp only); first | decide | omega),
                                ← `(by (try dsimp only); first | decide | omega)])
                          else
                            let dT := Syntax.mkNumLit (toString deltaNat)
                            pure (Syntax.mkApp (mkCIdent ``CIL.Safety.read_slice_bytes)
                              #[fT, rT, dT, wT,
                                ← `(by (try dsimp only); first | decide | omega),
                                ← `(by (try dsimp only); first | decide | omega)])
                        let sliced ← Term.withoutErrToSorry <| Term.withSynthesize <|
                          Term.elabTerm slicedT none
                        let sliced ← instantiateMVars sliced
                        if !sliced.hasMVar && (← tryAssignRead sliced) then return true
                      catch _ => pure ()
                      savedS.restore
              -- 6b. 8-byte word reads from `ValidCall` input views (direct or transported).
              if widthNat? == some 8 && env.contains `CIL.Safety.ValidCall.input_word_read then
                for (vProof, dt) in ctx.hyps do
                  let some #[vMem, vIn, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 | continue
                  let (inItems, _) ← peelListPrefix vIn
                  for pos in [:inItems.size] do
                    let some (viewW, viewed, vwExpr) ← normalizeArgumentView? inItems[pos]!
                      | continue
                    let some (deltaExpr, isExactRef) ← matchViewOffset viewed ref | continue
                    let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                    let some vwNat ← getNatValue? (← whnf vwExpr) | continue
                    unless deltaNat + 8 ≤ vwNat do continue
                    let some memPrf ← mkViewMemProof vIn viewW pos | continue
                    let rec buildWordRead (callProof : Expr) : TacticM (Option Expr) := do
                      let savedW ← saveState
                      try
                        let prf ← if isExactRef && deltaNat == 0 &&
                            env.contains `CIL.Safety.ValidCall.input_word_read_zero then
                          let boundPrf ← mkDecideProof
                            (← mkAppM ``LE.le #[mkNatLit 8, mkNatLit vwNat])
                          mkAppM `CIL.Safety.ValidCall.input_word_read_zero
                            #[callProof, viewW, memPrf, boundPrf]
                        else
                          let boundPrf ← mkDecideProof
                            (← mkAppM ``LE.le #[mkNatLit (deltaNat + 8), mkNatLit vwNat])
                          mkAppM `CIL.Safety.ValidCall.input_word_read
                            #[callProof, viewW, memPrf, mkNatLit deltaNat, boundPrf]
                        return some prf
                      catch _ => savedW.restore; return none
                    if let some baseRead ← buildWordRead vProof then
                      if let some carried ← transportRead ctx baseRead vMem ref (mkNatLit 8) mem
                          then
                        if ← tryAssignRead carried then return true
                    if !(← exprMemEq vMem mem) then
                      if let some carriedCall ← transportValidCall ctx vProof vMem vIn mem then
                        if let some memRead ← buildWordRead carriedCall then
                          if ← tryAssignRead memRead then return true
      -- 7. `access mem ref width 1 writing = .ok ()`
      if let some (_, lhs, rhs) := target.eq? then
        if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
          if let some #[mem, ref, widthExpr, alignExpr, writingExpr] :=
              argumentsOf? lhs ``CIL.Safety.access 5 then
            if (← getNatValue? (← whnf alignExpr)) == some 1 then
              let isWrite := (← whnf writingExpr).isConstOf ``Bool.true
              let widthNat? ← getNatValue? (← whnf widthExpr)
              let getFormedAtMem := do (← getCtx).findFormed? mem
              if !isWrite then
                let ctx ← getCtx
                -- 7a. `read_access` from direct or transported reads (exact or sliced).
                for (proof, dt) in ctx.hyps do
                  if let some (_, rlhs, rrhs) := dt.eq? then
                    if (← whnfR rrhs).isAppOfArity ``Except.ok 3 then
                      if let some #[rMem, rRef, rWidth, rAlign] :=
                          argumentsOf? rlhs ``CIL.Safety.read 4 then
                        if (← getNatValue? (← whnf rAlign)) == some 1 then
                          let some (deltaExpr, isExactRef) ← matchViewOffset rRef ref | continue
                          let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                          let some carried ← transportRead ctx proof rMem rRef rWidth mem | continue
                          if isExactRef && (← withNewMCtxDepth (isDefEq rWidth widthExpr)) then
                            let prf ← mkAppM ``CIL.Safety.read_access #[carried]
                            if ← isDefEq (← inferType prf) target then
                              mvar.assign prf
                              return true
                          if let (some wNat, some rwNat) :=
                              (widthNat?, ← getNatValue? (← whnf rWidth)) then
                            if 0 < wNat && deltaNat + wNat ≤ rwNat then
                              if let some formedProof ← getFormedAtMem then
                                let savedTry ← saveState
                                try
                                  let fT ← Term.exprToSyntax formedProof
                                  let rT ← Term.exprToSyntax carried
                                  let wT := Syntax.mkNumLit (toString wNat)
                                  let slicedT ← if isExactRef && deltaNat == 0 then
                                    pure (Syntax.mkApp
                                      (mkCIdent ``CIL.Safety.read_slice_bytes_zero)
                                      #[fT, rT, wT,
                                        ← `(by (try dsimp only); first | decide | omega),
                                        ← `(by (try dsimp only); first | decide | omega)])
                                  else
                                    let dT := Syntax.mkNumLit (toString deltaNat)
                                    pure (Syntax.mkApp (mkCIdent ``CIL.Safety.read_slice_bytes)
                                      #[fT, rT, dT, wT,
                                        ← `(by (try dsimp only); first | decide | omega),
                                        ← `(by (try dsimp only); first | decide | omega)])
                                  let prf ← Term.withoutErrToSorry <| Term.withSynthesize <|
                                    Term.elabTerm (← `(CIL.Safety.read_access $slicedT))
                                      (some target)
                                  let prf ← instantiateMVars prf
                                  unless prf.hasMVar do
                                    mvar.assign prf
                                    return true
                                  savedTry.restore
                                catch _ => savedTry.restore
                -- 7b. Readable access from direct or transported `ValidCall` input views.
                if env.contains `CIL.Safety.ValidCall.input_snapshot then
                  for (vProof, dt) in ctx.hyps do
                    let some #[vMem, vIn, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 | continue
                    let (inItems, _) ← peelListPrefix vIn
                    for pos in [:inItems.size] do
                      let some (viewW, viewed, vwExpr) ← normalizeArgumentView? inItems[pos]!
                        | continue
                      let some (deltaExpr, isExactRef) ← matchViewOffset viewed ref | continue
                      let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                      let some carriedCall ← transportValidCall ctx vProof vMem vIn mem | continue
                      let some memPrf ← mkViewMemProof vIn viewW pos | continue
                      let savedTry ← saveState
                      try
                        let snapPrf ← mkAppM `CIL.Safety.ValidCall.input_snapshot
                          #[carriedCall, viewW, memPrf]
                        if isExactRef && (← withNewMCtxDepth (isDefEq vwExpr widthExpr)) then
                          let prf ← mkAppM ``CIL.Safety.read_access #[snapPrf]
                          if ← isDefEq (← inferType prf) target then
                            mvar.assign prf
                            return true
                        if let (some wNat, some vwNat) :=
                            (widthNat?, ← getNatValue? (← whnf vwExpr)) then
                          if 0 < wNat && deltaNat + wNat ≤ vwNat then
                            if let some formedProof ← getFormedAtMem then
                              let fT ← Term.exprToSyntax formedProof
                              let snapT ← Term.exprToSyntax snapPrf
                              let wT := Syntax.mkNumLit (toString wNat)
                              let slicedT ← if isExactRef && deltaNat == 0 then
                                  pure (Syntax.mkApp (mkCIdent ``CIL.Safety.read_slice_bytes_zero)
                                    #[fT, snapT, wT,
                                      ← `(by (try dsimp only); first | decide | omega),
                                      ← `(by (try dsimp only); first | decide | omega)])
                                else
                                  let dT := Syntax.mkNumLit (toString deltaNat)
                                  pure (Syntax.mkApp (mkCIdent ``CIL.Safety.read_slice_bytes)
                                    #[fT, snapT, dT, wT,
                                      ← `(by (try dsimp only); first | decide | omega),
                                      ← `(by (try dsimp only); first | decide | omega)])
                              let prf ← Term.withoutErrToSorry <| Term.withSynthesize <|
                                Term.elabTerm (← `(CIL.Safety.read_access $slicedT)) (some target)
                              let prf ← instantiateMVars prf
                              unless prf.hasMVar do
                                mvar.assign prf
                                return true
                        savedTry.restore
                      catch _ => savedTry.restore
                return false
              -- Writable access: try direct `ValidCall` outputs and matching homes first,
              -- computing `collectMemoryContext` lazily only when unpacking/transport is needed.
              let rec tryValidCalls (valids : Array (Expr × Expr)) : TacticM Bool := do
                for (vProof, outputs) in valids do
                  let (outItems, _) ← peelListPrefix outputs
                  for pos in [:outItems.size] do
                    let some (viewW, viewed, viewWidthExpr) ← normalizeArgumentView? outItems[pos]!
                      | continue
                    let some (deltaExpr, isExactRef) ← matchViewOffset viewed ref | continue
                    let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                    let some memPrf ← mkViewMemProof outputs viewW pos | continue
                    let savedTry ← saveState
                    try
                      if isExactRef && (← withNewMCtxDepth (isDefEq viewWidthExpr widthExpr)) then
                        let proof ← mkAppM `CIL.Safety.ValidCall.writable
                          #[vProof, viewW, memPrf]
                        if ← isDefEq (← inferType proof) target then
                          mvar.assign proof
                          return true
                      if let some wNat := widthNat? then
                        if let some vwNat ← getNatValue? (← whnf viewWidthExpr) then
                          if 0 < wNat && deltaNat + wNat ≤ vwNat then
                            let posPrf ← mkDecideProof
                              (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit wNat])
                            let proof ← if isExactRef && deltaNat == 0 &&
                                env.contains `CIL.Safety.ValidCall.output_slice_zero then
                              let inPrf ← mkDecideProof
                                (← mkAppM ``LE.le #[mkNatLit wNat, mkNatLit vwNat])
                              mkAppM `CIL.Safety.ValidCall.output_slice_zero
                                #[vProof, viewW, memPrf, mkNatLit wNat, posPrf, inPrf]
                            else if env.contains `CIL.Safety.ValidCall.output_slice then
                              let inPrf ← mkDecideProof
                                (← mkAppM ``LE.le #[mkNatLit (deltaNat + wNat), mkNatLit vwNat])
                              mkAppM `CIL.Safety.ValidCall.output_slice
                                #[vProof, viewW, memPrf, mkNatLit deltaNat, mkNatLit wNat,
                                  posPrf, inPrf]
                            else throwError "No output_slice lemma"
                            if ← isDefEq (← inferType proof) target then
                              mvar.assign proof
                              return true
                      savedTry.restore
                    catch _ => savedTry.restore
                return false
              let rec trySliceWrite (baseRef baseWidthExpr baseAcc : Expr) : TacticM Bool := do
                let some (deltaExpr, isExactRef) ← matchViewOffset baseRef ref | return false
                let some deltaNat ← getNatValue? (← whnf deltaExpr) | return false
                if isExactRef && (← withNewMCtxDepth (isDefEq baseWidthExpr widthExpr)) then
                  if ← isDefEq (← inferType baseAcc) target then
                    mvar.assign baseAcc
                    return true
                let some wNat := widthNat? | return false
                let some bwNat ← getNatValue? (← whnf baseWidthExpr) | return false
                unless 0 < wNat && deltaNat + wNat ≤ bwNat do return false
                let some formedProof ← getFormedAtMem | return false
                let savedTry ← saveState
                try
                  let posPrf ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit wNat])
                  let proof ← if isExactRef && deltaNat == 0 then
                      let inPrf ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit wNat, mkNatLit bwNat])
                      mkAppM ``CIL.Safety.access_slice_zero
                        #[formedProof, baseAcc, mkNatLit wNat, posPrf, inPrf]
                    else
                      let inPrf ← mkDecideProof
                        (← mkAppM ``LE.le #[mkNatLit (deltaNat + wNat), mkNatLit bwNat])
                      mkAppM ``CIL.Safety.access_slice
                        #[formedProof, baseAcc, mkNatLit deltaNat, mkNatLit wNat, posPrf, inPrf]
                  if ← isDefEq (← inferType proof) target then
                    mvar.assign proof
                    return true
                  savedTry.restore
                  return false
                catch _ => savedTry.restore; return false
              -- Fast newest-first pass over top-level declarations before unpacking.
              let mut directValids : Array (Expr × Expr) := #[]
              let lctx ← getLCtx
              for step in [:lctx.numIndices] do
                let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
                if decl.isImplementationDetail then continue
                let dt := (← instantiateMVars decl.type).consumeMData
                if let some #[vMem, _, outputs] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
                  if ← exprMemEq vMem mem then
                    directValids := directValids.push (decl.toExpr, outputs)
                else if let some (_, alhs, arhs) := dt.eq? then
                  if let some #[aMem, aRef, aWidth, aAlign, aWr] :=
                      argumentsOf? alhs ``CIL.Safety.access 5 then
                    if (← exprMemEq aMem mem) && (← whnfR arhs).isAppOfArity ``Except.ok 3 &&
                        (← getNatValue? (← whnf aAlign)) == some 1 &&
                        (← whnf aWr).isConstOf ``Bool.true then
                      if ← trySliceWrite aRef aWidth decl.toExpr then return true
              if ← tryValidCalls directValids then return true
              -- Full pass over unpacked hypotheses with multi-hop `ValidCall`, `WritableHomes`,
              -- `EntryHome`, `NumericEntryHome`, `ConstructStorage`, and `access` transport.
              let ctx ← getCtx
              let mut unpackedDirect : Array (Expr × Expr) := #[]
              let mut earlierValids : Array (Expr × Expr × Expr × Expr) := #[]
              for (proof, dt) in ctx.hyps do
                if let some #[vMem, vIn, outputs] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
                  if ← exprMemEq vMem mem then
                    unpackedDirect := unpackedDirect.push (proof, outputs)
                  else
                    earlierValids := earlierValids.push (proof, vMem, vIn, outputs)
                if env.contains `CIL.Safety.WritableHomes.writable_at then
                  if let some (whProof, hMem, _, slots) ← writableHomesFromPair? proof dt none then
                    for (_, kindExpr, homeRef, slotEq) in ← homeSlotWitnesses ctx slots do
                      if (← matchViewOffset homeRef ref).isNone then continue
                      let some whAtMem ← transportWritableHomes ctx whProof hMem mem | continue
                      let savedTry ← saveState
                      try
                        let baseAcc ←
                          mkAppM `CIL.Safety.WritableHomes.writable_at #[whAtMem, slotEq]
                        let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
                        if ← trySliceWrite homeRef wExpr baseAcc then return true
                        savedTry.restore
                      catch _ => savedTry.restore
                if let some #[_, eMem, kindExpr, homeRef] :=
                    argumentsOf? dt `CIL.Safety.EntryHome 4 then
                  if env.contains `CIL.Safety.EntryHome.writable &&
                      (← matchViewOffset homeRef ref).isSome then
                    try
                      let acc ← mkAppM `CIL.Safety.EntryHome.writable #[proof]
                      let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
                      if let some accAtMem ← transportWriteAccess ctx acc eMem homeRef wExpr mem
                          then
                        if ← trySliceWrite homeRef wExpr accAtMem then return true
                    catch _ => pure ()
                else if let some #[_, eMem, kindExpr, _, homeRef] :=
                    argumentsOf? dt `CIL.Safety.NumericEntryHome 5 then
                  if env.contains `CIL.Safety.NumericEntryHome.writable &&
                      (← matchViewOffset homeRef ref).isSome then
                    try
                      let acc ← mkAppM `CIL.Safety.NumericEntryHome.writable #[proof]
                      let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
                      if let some accAtMem ← transportWriteAccess ctx acc eMem homeRef wExpr mem
                          then
                        if ← trySliceWrite homeRef wExpr accAtMem then return true
                    catch _ => pure ()
                else if let some #[_, updMem, tempRef, sizeExpr] :=
                    argumentsOf? dt `CIL.Safety.ConstructStorage 4 then
                  if env.contains `CIL.Safety.ConstructStorage.writable &&
                      (← matchViewOffset tempRef ref).isSome then
                    try
                      let acc ← mkAppM `CIL.Safety.ConstructStorage.writable #[proof]
                      if let some accAtMem ←
                          transportWriteAccess ctx acc updMem tempRef sizeExpr mem then
                        if ← trySliceWrite tempRef sizeExpr accAtMem then return true
                    catch _ => pure ()
                if let some (_, alhs, arhs) := dt.eq? then
                  if (← whnfR arhs).isAppOfArity ``Except.ok 3 then
                    if let some #[aMem, aRef, aWidth, aAlign, aWr] :=
                        argumentsOf? alhs ``CIL.Safety.access 5 then
                      if (← getNatValue? (← whnf aAlign)) == some 1 &&
                          (← whnf aWr).isConstOf ``Bool.true &&
                          (← matchViewOffset aRef ref).isSome then
                        if let some accAtMem ← transportWriteAccess ctx proof aMem aRef aWidth mem
                            then
                          if ← trySliceWrite aRef aWidth accAtMem then return true
              if ← tryValidCalls unpackedDirect then return true
              if !earlierValids.isEmpty then
                for (vProof, vMem, vIn, outputs) in earlierValids do
                  let (outItems, _) ← peelListPrefix outputs
                  let hasCandidate ← outItems.anyM fun view => do
                    match argumentsOf? (← whnf view) `CIL.Safety.ArgumentView.mk 2 with
                    | some #[viewed, _] => pure (← matchViewOffset viewed ref).isSome
                    | _ => pure false
                  unless hasCandidate do continue
                  let mut carried? ← transportValidCall ctx vProof vMem vIn mem
                  if carried?.isNone && env.contains `CIL.Safety.ValidCall.outputs_only then
                    try
                      let nilViews := mkApp (mkConst ``List.nil [Level.zero])
                        (mkConst `CIL.Safety.ArgumentView)
                      let outOnly ← mkAppM `CIL.Safety.ValidCall.outputs_only #[vProof]
                      carried? ← transportValidCall ctx outOnly vMem nilViews mem
                    catch _ => pure ()
                  if let some carried := carried? then
                    if ← tryValidCalls #[(carried, outputs)] then return true
      -- 8. Direct match against unpacked hypotheses (e.g. fields of `CallingConditions` or
      --    `CallResult.post`), using safe head/FVar filtering.
      let ctx ← getCtx
      let targetHead? := match target.eq? with
        | some (_, lhs, _) => lhs.consumeMData.getAppFn.constName?
        | none => target.getAppFn.constName?
      let targetMemRef? : Option (Expr × Expr) := match target.eq? with
        | some (_, lhs, _) =>
          let l := lhs.consumeMData
          if l.isAppOfArity ``CIL.Safety.read 4 || l.isAppOfArity ``CIL.Safety.access 5 ||
              l.isAppOfArity ``CIL.Safety.form 2 then
            some (l.getAppArgs[0]!, l.getAppArgs[1]!)
          else none
        | none => none
      for (proof, dType) in ctx.hyps do
        let dHead? := match dType.eq? with
          | some (_, lhs, _) => lhs.consumeMData.getAppFn.constName?
          | none => dType.getAppFn.constName?
        if targetHead?.isSome && dHead?.isSome && targetHead? != dHead? then continue
        if let some (tMem, tRef) := targetMemRef? then
          let some (_, dlhs, _) := dType.eq? | continue
          let dl := dlhs.consumeMData
          if dl.getAppNumArgs < 2 then continue
          let dMem := dl.getAppArgs[0]!.consumeMData
          let dRef := dl.getAppArgs[1]!.consumeMData
          let tMemC := tMem.consumeMData
          let tRefC := tRef.consumeMData
          if tMemC.isFVar && dMem.isFVar && tMemC != dMem then
            if !(← tMemC.fvarId!.isLetVar) && !(← dMem.fvarId!.isLetVar) then continue
          if tRefC.isFVar && dRef.isFVar && tRefC != dRef then
            if !(← tRefC.fvarId!.isLetVar) && !(← dRef.fvarId!.isLetVar) then continue
        let savedRed ← saveState
        if dType == target || (← withReducible (isDefEq dType target)) then
          mvar.assign proof
          return true
        savedRed.restore
        if let (some (_, dLhs, dRhs), some (_, tLhs, tRhs)) := (dType.eq?, target.eq?) then
          if !dLhs.hasMVar && !tLhs.hasMVar && (← checkEqBounded dLhs tLhs).isSome then continue
          if !dRhs.hasMVar && !tRhs.hasMVar && (← checkEqBounded dRhs tRhs).isSome then continue
        let savedH ← saveState
        if ← isDefEq dType target then
          mvar.assign proof
          return true
        savedH.restore
      saved.restore
      return false
  catch _ =>
    saved.restore
    return false

open Lean Elab Tactic Meta in
/-- Discharge a `ValidCall memory inputs outputs` goal lazily, checking direct current-memory
    evidence first and only transporting earlier `ValidCall`s, reads, writes, or `WritableHomes`
    for items not already covered at `memory`. Supports non-literal view lists and abstract tails
    via `ValidCall.with_readable_input` / `ValidCall.with_writable_output`. -/
private def closeValidCallGoal (mvar : MVarId)
    (ctxRef : IO.Ref (Option PreconditionMemCtx)) : TacticM Bool := do
  let saved ← saveState
  try
    mvar.withContext do
      let env ← getEnv
      let rawTarget ← reduceContractPreType (← instantiateMVars (← mvar.getType))
      let some #[mem, inputsExpr, outputsExpr] := argumentsOf? rawTarget `CIL.Safety.ValidCall 3
        | return false
      if ← closeConjunctByHead mvar then return true
      -- Fast O(1)-context path for single-output `ValidCall mem [] [⟨ref, w⟩]` (common on
      -- `ldloca` helper calls in multi-call snapshot walks): discharge directly from newest-first
      -- `Memory.WellFormed` and `access ... true = .ok ()` before unpacking the full context.
      if env.contains `CIL.Safety.ValidCall.of_writable then
        let (inFast, inFastTail?) ← peelListPrefix inputsExpr
        let (outFast, outFastTail?) ← peelListPrefix outputsExpr
        if inFast.isEmpty && inFastTail?.isNone && outFast.size == 1 && outFastTail?.isNone then
          if let some (_, outRef, outW) ← normalizeArgumentView? outFast[0]! then
            let outWNat? ← getNatValue? (← whnf outW)
            let lctx ← getLCtx
            let mut fastFormed? : Option Expr := none
            let mut fastWritable? : Option Expr := none
            for step in [:lctx.numIndices] do
              let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
              if decl.isImplementationDetail || isWalkTailAlias decl then continue
              let dt := (← instantiateMVars decl.type).consumeMData
              if fastFormed?.isNone && dt.isAppOfArity ``Memory.WellFormed 1 then
                if ← exprMemEq dt.appArg! mem then fastFormed? := some decl.toExpr
              else if fastWritable?.isNone then
                if let some (_, lhs, rhs) := dt.eq? then
                  if let some #[aMem, aRef, aW, _, aWr] :=
                      argumentsOf? lhs.consumeMData ``CIL.Safety.access 5 then
                    if (← whnfR aWr).isConstOf ``Bool.true &&
                        (← whnfR rhs).isAppOfArity ``Except.ok 3 &&
                        (← exprMemEq aMem mem) &&
                        (aRef == outRef ||
                          (← withReducible (withNewMCtxDepth (isDefEq aRef outRef)))) then
                      let wOk ← if aW == outW then pure true
                        else match outWNat?, ← getNatValue? (← whnf aW) with
                          | some a, some b => pure (a == b)
                          | _, _ => withNewMCtxDepth (isDefEq aW outW)
                      if wOk then fastWritable? := some decl.toExpr
              if fastFormed?.isSome && fastWritable?.isSome then break
            if let (some fPrf, some wPrf) := (fastFormed?, fastWritable?) then
              let savedFast ← saveState
              try
                let vPrf ← mkAppM `CIL.Safety.ValidCall.of_writable #[fPrf, wPrf]
                if ← isDefEq (← inferType vPrf) (← instantiateMVars (← mvar.getType)) then
                  mvar.assign vPrf
                  return true
                savedFast.restore
              catch _ => savedFast.restore
      let ctx ← match ← ctxRef.get with
        | some c => pure c
        | none =>
          let c ← collectMemoryContext
          ctxRef.set (some c)
          pure c
      let some formedProof ← ctx.findFormed? mem | return false
      let (inItems, inTail?) ← peelListPrefix inputsExpr
      let (outItems, outTail?) ← peelListPrefix outputsExpr
      let viewTy := mkConst `CIL.Safety.ArgumentView
      -- Partition `ctx.hyps` cheaply without eager transport or `WritableHomes` elaboration.
      let mut directValids : Array (Expr × Expr × Expr) := #[]
      let mut earlierValids : Array (Expr × Expr × Expr × Expr) := #[]
      let mut directReads : Array (Expr × Expr × Expr × Expr) := #[]
      let mut directExistsReads : Array (Expr × Expr × Expr) := #[]
      let mut earlierReads : Array (Expr × Expr × Expr × Expr × Expr) := #[]
      let mut directWrites : Array (Expr × Expr × Expr) := #[]
      let mut earlierWrites : Array (Expr × Expr × Expr × Expr) := #[]
      let mut homeSources : Array (Expr × Expr × Expr) := #[]
      let mut snapshotSources : Array (Expr × Expr × Expr × Expr) := #[]
      for (proof, dt) in ctx.hyps do
        if let some #[vMem, vIn, vOut] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
          if ← exprMemEq vMem mem then
            directValids := directValids.push (proof, vIn, vOut)
          else
            earlierValids := earlierValids.push (proof, vMem, vIn, vOut)
        if !outItems.isEmpty && env.contains `CIL.Safety.WritableHomes.writable_at then
          if let some (whProof, hMem, _, slots) ← writableHomesFromPair? proof dt none then
            homeSources := homeSources.push (whProof, hMem, slots)
        if let some #[_, eMem, kindExpr, homeRef] := argumentsOf? dt `CIL.Safety.EntryHome 4 then
          if env.contains `CIL.Safety.EntryHome.writable then
            try
              let accProof ← mkAppM `CIL.Safety.EntryHome.writable #[proof]
              let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
              if ← exprMemEq eMem mem then
                directWrites := directWrites.push (homeRef, wExpr, accProof)
              else earlierWrites := earlierWrites.push (eMem, homeRef, wExpr, accProof)
            catch _ => pure ()
        else if let some #[_, eMem, kindExpr, _, homeRef] :=
            argumentsOf? dt `CIL.Safety.NumericEntryHome 5 then
          let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
          if env.contains `CIL.Safety.NumericEntryHome.writable then
            try
              let accProof ← mkAppM `CIL.Safety.NumericEntryHome.writable #[proof]
              if ← exprMemEq eMem mem then
                directWrites := directWrites.push (homeRef, wExpr, accProof)
              else earlierWrites := earlierWrites.push (eMem, homeRef, wExpr, accProof)
            catch _ => pure ()
          if env.contains `CIL.Safety.NumericEntryHome.loaded then
            try
              let loadedProof ← mkAppM `CIL.Safety.NumericEntryHome.loaded #[proof]
              let lType := (← instantiateMVars (← inferType loadedProof)).consumeMData
              if let some (_, _, rhs) := lType.eq? then
                if let some #[_, _, bytes] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                  if ← exprMemEq eMem mem then
                    directReads := directReads.push (homeRef, wExpr, bytes, loadedProof)
                  else
                    earlierReads := earlierReads.push (eMem, homeRef, wExpr, bytes, loadedProof)
            catch _ => pure ()
        else if let some #[_, updMem, tempRef, sizeExpr] :=
            argumentsOf? dt `CIL.Safety.ConstructStorage 4 then
          if env.contains `CIL.Safety.ConstructStorage.writable then
            try
              let accProof ← mkAppM `CIL.Safety.ConstructStorage.writable #[proof]
              if ← exprMemEq updMem mem then
                directWrites := directWrites.push (tempRef, sizeExpr, accProof)
              else earlierWrites := earlierWrites.push (updMem, tempRef, sizeExpr, accProof)
            catch _ => pure ()
          if env.contains `CIL.Safety.ConstructStorage.zeroed then
            try
              let zeroed ← mkAppM `CIL.Safety.ConstructStorage.zeroed #[proof]
              let repBytes := mkApp2 (mkConst ``List.replicate [Level.zero])
                (mkApp (mkConst ``BitVec) (mkNatLit 8)) sizeExpr
              let zeroByte := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0)
              let zBytes := mkApp repBytes zeroByte
              if ← exprMemEq updMem mem then
                directReads := directReads.push (tempRef, sizeExpr, zBytes, zeroed)
              else earlierReads := earlierReads.push (updMem, tempRef, sizeExpr, zBytes, zeroed)
            catch _ => pure ()
        else if let some #[sMem, sSlots, sKnown] :=
            argumentsOf? dt `CIL.Safety.LocalSnapshots 3 then
          snapshotSources := snapshotSources.push (proof, sMem, sSlots, sKnown)
        else if let some #[_, lamBody] := argumentsOf? dt ``Exists 2 then
          if let .lam _ _ body _ := lamBody.consumeMData then
            if let some (_, rlhs, rrhs) := body.consumeMData.eq? then
              if let some #[rMem, rRef, rWidth, rAlign] :=
                  argumentsOf? rlhs.consumeMData ``CIL.Safety.read 4 then
                if !rMem.hasLooseBVars && !rRef.hasLooseBVars && !rWidth.hasLooseBVars &&
                    (← exprMemEq rMem mem) && (← getNatValue? (← whnf rAlign)) == some 1 &&
                    rrhs.consumeMData.isAppOfArity ``Except.ok 3 then
                  directExistsReads := directExistsReads.push (rRef, rWidth, proof)
        if let some (_, lhs, rhs) := dt.eq? then
          if let some #[rMem, rRef, rWidth, rAlign] := argumentsOf? lhs ``CIL.Safety.read 4 then
            if (← getNatValue? (← whnf rAlign)) == some 1 then
              if let some #[_, _, bytes] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                if ← exprMemEq rMem mem then
                  directReads := directReads.push (rRef, rWidth, bytes, proof)
                else
                  earlierReads := earlierReads.push (rMem, rRef, rWidth, bytes, proof)
          else if let some #[aMem, aRef, aWidth, aAlign, aWr] :=
              argumentsOf? lhs ``CIL.Safety.access 5 then
            if (← getNatValue? (← whnf aAlign)) == some 1 &&
                (← whnf aWr).isConstOf ``Bool.true &&
                (← whnfR rhs).isAppOfArity ``Except.ok 3 then
              if ← exprMemEq aMem mem then
                directWrites := directWrites.push (aRef, aWidth, proof)
              else
                earlierWrites := earlierWrites.push (aMem, aRef, aWidth, proof)
      -- Add `write_readback` for write edges targeting `mem` (or earlier memories lazily).
      for (_, dstMem, wRef, wBytes, wProof) in ctx.writeEdges do
        try
          let rb ← mkAppOptM ``CIL.Safety.write_readback
            #[none, none, none, none, none, some wProof]
          let wLen := mkApp2 (mkConst ``List.length [Level.zero])
            (mkApp (mkConst ``BitVec) (mkNatLit 8)) wBytes
          if ← exprMemEq dstMem mem then
            directReads := directReads.push (wRef, wLen, wBytes, rb)
          else
            earlierReads := earlierReads.push (dstMem, wRef, wLen, wBytes, rb)
        catch _ => pure ()
      let transportedValidsRef ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
      let transportedIdxRef ← IO.mkRef (#[] : Array Nat)
      let rec getTransportedValid (idx : Nat) : TacticM (Option (Expr × Expr × Expr)) := do
        let (vProof, vMem, vIn, vOut) := earlierValids[idx]!
        if (← transportedIdxRef.get).contains idx then
          for tv in ← transportedValidsRef.get do
            if tv.2.1 == vIn && tv.2.2 == vOut then return some tv
          return none
        transportedIdxRef.modify (·.push idx)
        if let some carried ← transportValidCall ctx vProof vMem vIn mem then
          let entry := (carried, vIn, vOut)
          transportedValidsRef.modify (·.push entry)
          return some entry
        return none
      let transportedOutValidsRef ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
      let transportedOutIdxRef ← IO.mkRef (#[] : Array Nat)
      let rec getTransportedOutValid (idx : Nat) : TacticM (Option (Expr × Expr × Expr)) := do
        let (vProof, vMem, _, vOut) := earlierValids[idx]!
        let nilViews := mkApp (mkConst ``List.nil [Level.zero]) (mkConst `CIL.Safety.ArgumentView)
        if (← transportedOutIdxRef.get).contains idx then
          for tv in ← transportedOutValidsRef.get do
            if tv.2.2 == vOut then return some tv
          return none
        transportedOutIdxRef.modify (·.push idx)
        if env.contains `CIL.Safety.ValidCall.outputs_only then
          try
            let outOnly ← mkAppM `CIL.Safety.ValidCall.outputs_only #[vProof]
            if let some carried ← transportValidCall ctx outOnly vMem nilViews mem then
              let entry := (carried, nilViews, vOut)
              transportedOutValidsRef.modify (·.push entry)
              return some entry
          catch _ => pure ()
        return none
      let rec mkReadSliceWitness (rProof rRef rWidth targetRef targetWidth : Expr) :
          TacticM (Option Expr) := do
        let some (deltaExpr, isExactRef) ← matchViewOffset rRef targetRef | return none
        let some deltaNat ← getNatValue? (← whnf deltaExpr) | return none
        if isExactRef && (← withNewMCtxDepth (isDefEq rWidth targetWidth)) then
          return some rProof
        let some wNat ← getNatValue? (← whnf targetWidth) | return none
        let some rwNat ← getNatValue? (← whnf rWidth) | return none
        unless 0 < wNat && deltaNat + wNat ≤ rwNat do return none
        let savedS ← saveState
        try
          let posPrf ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit wNat])
          let sliced ← if isExactRef && deltaNat == 0 then
              let inPrf ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit wNat, mkNatLit rwNat])
              mkAppM ``CIL.Safety.read_slice_bytes_zero
                #[formedProof, rProof, mkNatLit wNat, posPrf, inPrf]
            else
              let inPrf ← mkDecideProof
                (← mkAppM ``LE.le #[mkNatLit (deltaNat + wNat), mkNatLit rwNat])
              mkAppM ``CIL.Safety.read_slice_bytes
                #[formedProof, rProof, mkNatLit deltaNat, mkNatLit wNat, posPrf, inPrf]
          return some sliced
        catch _ => savedS.restore; return none
      let rec mkExistsRead (readPrf : Expr) : MetaM (Option Expr) := do
        try
          let rTy := (← instantiateMVars (← inferType readPrf)).consumeMData
          let some (_, lhs, rhs) := rTy.eq? | return none
          let some #[_, _, bytes] := argumentsOf? (← whnfR rhs) ``Except.ok 3 | return none
          let bytesListTy :=
            mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
          let eqTy := mkApp2 (mkConst ``Except [Level.zero, Level.zero])
            (mkConst ``CIL.Safety.Fault) bytesListTy
          let pred := Expr.lam `bs bytesListTy
            (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) eqTy lhs
              (mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
                (mkConst ``CIL.Safety.Fault) bytesListTy (mkBVar 0))) .default
          return some (mkApp4 (mkConst ``Exists.intro [Level.succ Level.zero])
            bytesListTy pred bytes readPrf)
        catch _ => return none
      let rec findReadableWitness (item : Expr) : TacticM (Option Expr) := do
        let itemW ← whnf item
        let itemRefWidth? := argumentsOf? itemW `CIL.Safety.ArgumentView.mk 2
        -- 1. Direct `ValidCall` exact match.
        let rec tryValidExact (valids : Array (Expr × Expr × Expr)) : TacticM (Option Expr) := do
          for (vDecl, vIn, _) in valids do
            let (vInItems, _) ← peelListPrefix vIn
            for pos in [:vInItems.size] do
              if ← withNewMCtxDepth (isDefEq vInItems[pos]! item) then
                if let some memPrf ← mkViewMemProof vIn item pos then
                  try return some (← mkAppM `CIL.Safety.ValidCall.readable #[vDecl, item, memPrf])
                  catch _ => pure ()
          return none
        if let some hit ← tryValidExact directValids then return some hit
        if let some hit ← tryValidExact (← transportedValidsRef.get) then return some hit
        -- 2. Direct `∃ bytes, read mem ref width 1 = .ok bytes` or `read` (exact or slice).
        if let some #[ref, width] := itemRefWidth? then
          for (eRef, eWidth, eProof) in directExistsReads do
            if (← withNewMCtxDepth (isDefEq eRef ref)) &&
                (← withNewMCtxDepth (isDefEq eWidth width)) then
              return some eProof
          for (rRef, rWidth, _, rDecl) in directReads do
            if let some rPrf ← mkReadSliceWitness rDecl rRef rWidth ref width then
              if let some ex ← mkExistsRead rPrf then return some ex
          -- 3. Direct `ValidCall` input view slice.
          let rec tryValidSlice (valids : Array (Expr × Expr × Expr)) : TacticM (Option Expr) := do
            if env.contains `CIL.Safety.ValidCall.input_snapshot then
              for (vDecl, vIn, _) in valids do
                let (vInItems, _) ← peelListPrefix vIn
                for pos in [:vInItems.size] do
                  let some (vItemW, viewed, vwExpr) ← normalizeArgumentView? vInItems[pos]!
                    | continue
                  if (← matchViewOffset viewed ref).isNone then continue
                  if let some memPrf ← mkViewMemProof vIn vItemW pos then
                    try
                      let snap ← mkAppM `CIL.Safety.ValidCall.input_snapshot
                        #[vDecl, vItemW, memPrf]
                      if let some rPrf ← mkReadSliceWitness snap viewed vwExpr ref width then
                        if let some ex ← mkExistsRead rPrf then return some ex
                    catch _ => pure ()
            return none
          if let some hit ← tryValidSlice directValids then return some hit
          if let some hit ← tryValidSlice (← transportedValidsRef.get) then return some hit
          -- 4. Lazy `LocalSnapshots` read at `mem` (or transported).
          for (sProof, sMem, sSlots, sKnown) in snapshotSources do
            if let some (rMem, rRef, rWidth, rProof) ←
                readFromLocalSnapshots? ctx sProof sMem sSlots sKnown ref then
              if let some carried ← transportRead ctx rProof rMem rRef rWidth mem then
                if let some rPrf ← mkReadSliceWitness carried rRef rWidth ref width then
                  if let some ex ← mkExistsRead rPrf then return some ex
          -- 5. Lazy `earlierValidCalls` (only transport if `vIn` mentions a covering view).
          for idx in [:earlierValids.size] do
            let (_, _, vIn, _) := earlierValids[idx]!
            let (vInItems, _) ← peelListPrefix vIn
            let covers ← vInItems.anyM fun vItem => do
              if ← withNewMCtxDepth (isDefEq vItem item) then return true
              match argumentsOf? (← whnf vItem) `CIL.Safety.ArgumentView.mk 2 with
              | some #[viewed, _] => pure (← matchViewOffset viewed ref).isSome
              | _ => pure false
            unless covers do continue
            if let some tv ← getTransportedValid idx then
              if let some hit ← tryValidExact #[tv] then return some hit
              if let some hit ← tryValidSlice #[tv] then return some hit
            else if env.contains `CIL.Safety.ValidCall.input_snapshot then
              let (vProof, vMem, _, _) := earlierValids[idx]!
              for pos in [:vInItems.size] do
                let some (vItemW, viewed, vwExpr) ← normalizeArgumentView? vInItems[pos]! | continue
                if (← matchViewOffset viewed ref).isNone then continue
                if let some memPrf ← mkViewMemProof vIn vItemW pos then
                  try
                    let snap ← mkAppM `CIL.Safety.ValidCall.input_snapshot #[vProof, vItemW, memPrf]
                    if let some carried ← transportRead ctx snap vMem viewed vwExpr mem then
                      if let some rPrf ← mkReadSliceWitness carried viewed vwExpr ref width then
                        if let some ex ← mkExistsRead rPrf then return some ex
                  catch _ => pure ()
          -- 6. Lazy `earlierReads` (check `matchViewOffset` BEFORE `transportRead`).
          for (rMem, rRef, rWidth, _, rDecl) in earlierReads do
            if (← matchViewOffset rRef ref).isNone then continue
            if let some carried ← transportRead ctx rDecl rMem rRef rWidth mem then
              if let some rPrf ← mkReadSliceWitness carried rRef rWidth ref width then
                if let some ex ← mkExistsRead rPrf then return some ex
        return none
      let rec mkWriteSliceWitness (aProof aRef aWidth targetRef targetWidth : Expr) :
          TacticM (Option Expr) := do
        let some (deltaExpr, isExactRef) ← matchViewOffset aRef targetRef | return none
        let some deltaNat ← getNatValue? (← whnf deltaExpr) | return none
        if isExactRef && (← withNewMCtxDepth (isDefEq aWidth targetWidth)) then
          return some aProof
        let some wNat ← getNatValue? (← whnf targetWidth) | return none
        let some awNat ← getNatValue? (← whnf aWidth) | return none
        unless 0 < wNat && deltaNat + wNat ≤ awNat do return none
        let savedS ← saveState
        try
          let posPrf ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit wNat])
          let sliced ← if isExactRef && deltaNat == 0 then
              let inPrf ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit wNat, mkNatLit awNat])
              mkAppM ``CIL.Safety.access_slice_zero
                #[formedProof, aProof, mkNatLit wNat, posPrf, inPrf]
            else
              let inPrf ← mkDecideProof
                (← mkAppM ``LE.le #[mkNatLit (deltaNat + wNat), mkNatLit awNat])
              mkAppM ``CIL.Safety.access_slice
                #[formedProof, aProof, mkNatLit deltaNat, mkNatLit wNat, posPrf, inPrf]
          return some sliced
        catch _ => savedS.restore; return none
      let rec findWritableWitness (item : Expr) : TacticM (Option Expr) := do
        let itemW ← whnf item
        let itemRefWidth? := argumentsOf? itemW `CIL.Safety.ArgumentView.mk 2
        let rec tryValidOut (valids : Array (Expr × Expr × Expr)) : TacticM (Option Expr) := do
          for (vDecl, _, vOut) in valids do
            let (vOutItems, _) ← peelListPrefix vOut
            for pos in [:vOutItems.size] do
              let vItem := vOutItems[pos]!
              if ← withNewMCtxDepth (isDefEq vItem item) then
                if let some memPrf ← mkViewMemProof vOut item pos then
                  try return some (← mkAppM `CIL.Safety.ValidCall.writable #[vDecl, item, memPrf])
                  catch _ => pure ()
              if let some #[ref, width] := itemRefWidth? then
                let some (vItemW, viewed, vwExpr) ← normalizeArgumentView? vItem | continue
                let some (deltaExpr, isExactRef) ← matchViewOffset viewed ref | continue
                let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                let some wNat ← getNatValue? (← whnf width) | continue
                let some vwNat ← getNatValue? (← whnf vwExpr) | continue
                if 0 < wNat && deltaNat + wNat ≤ vwNat then
                  if let some memPrf ← mkViewMemProof vOut vItemW pos then
                    try
                      let posPrf ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit wNat])
                      if isExactRef && deltaNat == 0 &&
                          env.contains `CIL.Safety.ValidCall.output_slice_zero then
                        let inPrf ← mkDecideProof
                          (← mkAppM ``LE.le #[mkNatLit wNat, mkNatLit vwNat])
                        return some (← mkAppM `CIL.Safety.ValidCall.output_slice_zero
                          #[vDecl, vItemW, memPrf, mkNatLit wNat, posPrf, inPrf])
                      else if env.contains `CIL.Safety.ValidCall.output_slice then
                        let inPrf ← mkDecideProof
                          (← mkAppM ``LE.le #[mkNatLit (deltaNat + wNat), mkNatLit vwNat])
                        return some (← mkAppM `CIL.Safety.ValidCall.output_slice
                          #[vDecl, vItemW, memPrf, mkNatLit deltaNat, mkNatLit wNat, posPrf, inPrf])
                    catch _ => pure ()
          return none
        -- 1. Direct `ValidCall` outputs and direct writes.
        if let some hit ← tryValidOut directValids then return some hit
        if let some hit ← tryValidOut (← transportedValidsRef.get) then return some hit
        if let some #[ref, width] := itemRefWidth? then
          for (aRef, aWidth, aDecl) in directWrites do
            if let some hit ← mkWriteSliceWitness aDecl aRef aWidth ref width then return some hit
          -- 2. Lazy `WritableHomes` (match slot reference FIRST before transporting).
          for (whProof, hMem, slots) in homeSources do
            for (_, kindExpr, homeRef, slotEq) in ← homeSlotWitnesses ctx slots do
              if (← matchViewOffset homeRef ref).isNone then continue
              if let some whAtMem ← transportWritableHomes ctx whProof hMem mem then
                try
                  let accPrf ← mkAppM `CIL.Safety.WritableHomes.writable_at #[whAtMem, slotEq]
                  let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
                  if let some hit ← mkWriteSliceWitness accPrf homeRef wExpr ref width then
                    return some hit
                catch _ => pure ()
          -- 3. Lazy `earlierWrites` (match reference FIRST before `transportWriteAccess`).
          for (aMem, aRef, aWidth, aDecl) in earlierWrites do
            if (← matchViewOffset aRef ref).isNone then continue
            if let some accAtMem ← transportWriteAccess ctx aDecl aMem aRef aWidth mem then
              if let some hit ← mkWriteSliceWitness accAtMem aRef aWidth ref width then
                return some hit
          -- 4. Lazy `earlierValidCalls` (only transport if `vOut` mentions a covering view).
          for idx in [:earlierValids.size] do
            let (_, _, _, vOut) := earlierValids[idx]!
            let (vOutItems, _) ← peelListPrefix vOut
            let covers ← vOutItems.anyM fun vItem => do
              if ← withNewMCtxDepth (isDefEq vItem item) then return true
              match argumentsOf? (← whnf vItem) `CIL.Safety.ArgumentView.mk 2 with
              | some #[viewed, _] => pure (← matchViewOffset viewed ref).isSome
              | _ => pure false
            unless covers do continue
            if let some tv ← getTransportedValid idx then
              if let some hit ← tryValidOut #[tv] then return some hit
            if let some tv ← getTransportedOutValid idx then
              if let some hit ← tryValidOut #[tv] then return some hit
        return none
      -- Solve optional abstract tails from an existing `ValidCall` at `mem` (or transported).
      let rec findTailProof (tail? : Option Expr) (isInput : Bool) :
          TacticM (Option (Expr × Expr)) := do
        let some tailExpr := tail? | return none
        let checkValid (vDecl vList : Expr) : MetaM (Option (Expr × Expr)) := do
          if ← withNewMCtxDepth (isDefEq vList tailExpr) then
            let projName := if isInput then `CIL.Safety.ValidCall.readable
              else `CIL.Safety.ValidCall.writable
            return some (tailExpr, ← mkAppM projName #[vDecl])
          return none
        for (vDecl, vIn, vOut) in directValids do
          if let some hit ← checkValid vDecl (if isInput then vIn else vOut) then return some hit
        for (vDecl, vIn, vOut) in ← transportedValidsRef.get do
          if let some hit ← checkValid vDecl (if isInput then vIn else vOut) then return some hit
        for idx in [:earlierValids.size] do
          let (_, _, vIn, vOut) := earlierValids[idx]!
          if ← withNewMCtxDepth (isDefEq (if isInput then vIn else vOut) tailExpr) then
            if let some (vDecl, tIn, tOut) ← getTransportedValid idx then
              if let some hit ← checkValid vDecl (if isInput then tIn else tOut) then
                return some hit
            if !isInput then
              if let some (vDecl, _, tOut) ← getTransportedOutValid idx then
                if let some hit ← checkValid vDecl tOut then return some hit
        return none
      let inTailProof? ← if inTail?.isSome then
          let some hit ← findTailProof inTail? true | return false
          pure (some hit)
        else pure none
      let outTailProof? ← if outTail?.isSome then
          let some hit ← findTailProof outTail? false | return false
          pure (some hit)
        else pure none
      let mut inWitnesses : Array Expr := #[]
      for item in inItems do
        let some w ← findReadableWitness item | return false
        inWitnesses := inWitnesses.push w
      let mut outWitnesses : Array Expr := #[]
      for item in outItems do
        let some w ← findWritableWitness item | return false
        outWitnesses := outWitnesses.push w
      let bytesListTy := mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
      let inPred := Expr.lam `input viewTy
        (mkApp2 (mkConst ``Exists [Level.succ Level.zero]) bytesListTy
          (Expr.lam `bytes bytesListTy
            (mkApp3 (mkConst ``Eq [Level.succ Level.zero])
              (mkApp2 (mkConst ``Except [Level.zero, Level.zero])
                (mkConst ``CIL.Safety.Fault) bytesListTy)
              (mkApp4 (mkConst ``CIL.Safety.read) mem
                (mkApp (mkConst `CIL.Safety.ArgumentView.reference) (mkBVar 1))
                (mkApp (mkConst `CIL.Safety.ArgumentView.width) (mkBVar 1))
                (mkNatLit 1))
              (mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
                (mkConst ``CIL.Safety.Fault) bytesListTy (mkBVar 0))) .default)) .default
      let outPred := Expr.lam `output viewTy
        (mkApp3 (mkConst ``Eq [Level.succ Level.zero])
          (mkApp2 (mkConst ``Except [Level.zero, Level.zero])
            (mkConst ``CIL.Safety.Fault) (mkConst ``Unit))
          (mkApp5 (mkConst ``CIL.Safety.access) mem
            (mkApp (mkConst `CIL.Safety.ArgumentView.reference) (mkBVar 0))
            (mkApp (mkConst `CIL.Safety.ArgumentView.width) (mkBVar 0))
            (mkNatLit 1) (mkConst ``Bool.true))
          (mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero])
            (mkConst ``CIL.Safety.Fault) (mkConst ``Unit) (mkConst ``Unit.unit))) .default
      let readableProof ← mkForallListMem viewTy inPred inItems inWitnesses inTailProof?
      let writableProof ← mkForallListMem viewTy outPred outItems outWitnesses outTailProof?
      let validProof ← mkAppM `CIL.Safety.ValidCall.mk #[formedProof, readableProof, writableProof]
      if ← isDefEq (← inferType validProof) rawTarget then
        mvar.assign validProof
        return true
      saved.restore
      return false
  catch _ =>
    saved.restore
    return false

open Lean Meta in
/-- Return `false` when `contract` is a concrete `MethodContract.mk` definition whose `post` body
    is syntactically a conjunction or equality mentioning none of `SpanView.validate`, `read`, or
    `form`, so `carryNonSnapshotCallFacts` can skip unfolding `call.post`. -/
private def contractPostMayMentionFacts (env : Environment) (contract : Expr) : Bool :=
  let rec peelLam : Expr → Expr
    | .mdata _ e => peelLam e
    | .lam _ _ b _ => peelLam b
    | e => e
  let body? := match contract.consumeMData.getAppFn.consumeMData with
    | .const nm _ => match env.find? nm with
      | some (.defnInfo info) => some (peelLam info.value)
      | _ => none
    | _ => some (peelLam contract)
  match body? with
  | some body =>
    if let some #[_, _, _, _, _, _, postFn] :=
        argumentsOf? body.consumeMData ``CIL.Safety.MethodContract.mk 7 then
      let postBody := peelLam postFn
      if postBody.isAppOfArity ``And 2 || postBody.eq?.isSome then
        (postBody.find? fun e =>
          e.isConstOf `CIL.Safety.SpanView.validate ||
          e.isConstOf ``CIL.Safety.read ||
          e.isConstOf ``CIL.Safety.form).isSome
      else true
    else true
  | none => true

open Lean Elab Tactic Meta in
/-- Check cheaply whether the instruction at `pcExpr` in `program[methodIdx]?` is syntactically
    `CIL.Instruction.ret` without unfolding large program or method definitions via `whnf`. -/
private def nextOpIsRetCheap (program methodIdx pcExpr : Expr) : MetaM Bool := do
  let some pcNat ← getNatValue? pcExpr.consumeMData | return false
  let lctx ← getLCtx
  let mut body? : Option Expr := none
  -- Check `lctx` for an existing `program[methodIdx]? = some body` lookup equation.
  for step in [:lctx.numIndices] do
    let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
    if decl.isImplementationDetail then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    if let some (_, lhs, rhs) := dt.eq? then
      if let some #[_, _, _, _, _, coll, idx] :=
          argumentsOf? lhs.consumeMData ``GetElem?.getElem? 7 then
        if coll == program && idx == methodIdx then
          if let some #[_, b] := argumentsOf? (← whnfR rhs) ``Option.some 2 then
            body? := some b
            break
  if body?.isNone then
    if let some mNat ← getNatValue? methodIdx.consumeMData then
      let mut cur := program.consumeMData
      let mut i := 0
      while i < mNat do
        let some #[_, _, tl] := argumentsOf? cur ``List.cons 3 | break
        cur := tl.consumeMData
        i := i + 1
      if i == mNat then
        if let some #[_, hd, _] := argumentsOf? cur ``List.cons 3 then
          body? := some hd
  let some body := body? | return false
  -- Check `lctx` for `body.code[pc]? = some .ret`.
  let codeExpr := mkApp (mkConst ``CIL.Method.code) body
  for step in [:lctx.numIndices] do
    let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
    if decl.isImplementationDetail then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    if let some (_, lhs, rhs) := dt.eq? then
      if let some #[_, _, _, _, _, coll, idx] :=
          argumentsOf? lhs.consumeMData ``GetElem?.getElem? 7 then
        if (coll == codeExpr) && (idx == pcExpr) then
          if let some #[_, op] := argumentsOf? (← whnfR rhs) ``Option.some 2 then
            return op.consumeMData.isConstOf ``CIL.Instruction.ret
  let bodyC := body.consumeMData
  if let some #[_, codeList, _, _, _, _, _, _, _, _, _] := argumentsOf? bodyC ``CIL.Method.mk 11
      then
    let mut cur := codeList.consumeMData
    let mut i := 0
    while i < pcNat do
      let some #[_, _, tl] := argumentsOf? cur ``List.cons 3 | return false
      cur := tl.consumeMData
      i := i + 1
    if let some #[_, op, _] := argumentsOf? cur ``List.cons 3 then
      return op.consumeMData.isConstOf ``CIL.Instruction.ret
  return false

open Lean Meta in
/-- Return `false` when `contract` is a concrete `MethodContract.mk` definition whose `post`
    lambda body is syntactically a conjunction or equality that can neither equate the post-call
    memory (`after`, de Bruijn index 1) to `before` (index 2) nor fix the output (index 0). -/
private def contractPostMayRewriteTarget (env : Environment) (contract : Expr) : Bool :=
  let rec peelContractLam : Expr → Expr
    | .mdata _ e => peelContractLam e
    | .lam _ _ b _ => peelContractLam b
    | e => e
  let body? := match contract.consumeMData.getAppFn.consumeMData with
    | .const nm _ => match env.find? nm with
      | some (.defnInfo info) => some (peelContractLam info.value)
      | _ => none
    | _ => some (peelContractLam contract)
  let mayReduceToBVar0 (e : Expr) : Bool :=
    e == .bvar 0 || (e.hasLooseBVar 0 && match e.getAppFn.consumeMData with
      | .const nm _ => match env.find? nm with
        | some (.defnInfo _) => true
        | _ => false
      | .lam .. | .letE .. | .proj .. => true
      | _ => false)
  match body? with
  | some body =>
    if let some #[_, _, _, _, _, _, postFn] :=
        argumentsOf? body.consumeMData ``CIL.Safety.MethodContract.mk 7 then
      match postFn.consumeMData with
      | .lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ postBody _) _) _) _ => Id.run do
        let mut work : Array Expr := #[postBody]
        while !work.isEmpty do
          let e := work.back!.consumeMData
          work := work.pop
          if let some #[l, r] := argumentsOf? e ``And 2 then
            work := work.push r
            work := work.push l
          else if let some (eqTy, lhs, rhs) := e.eq? then
            let l := lhs.consumeMData
            let r := rhs.consumeMData
            if (l == .bvar 1 && r == .bvar 2) || (l == .bvar 2 && r == .bvar 1) then
              return true
            if (mayReduceToBVar0 l && !r.hasLooseBVar 0) ||
                (mayReduceToBVar0 r && !l.hasLooseBVar 0) then
              return true
            let tyHead := eqTy.consumeMData.getAppFn.consumeMData
            let maybeMemTy := tyHead.isConstOf ``Memory || match tyHead with
              | .const nm _ => match env.find? nm with
                | some (.defnInfo _) => true
                | _ => false
              | _ => true
            let hasReducibleMemSide :=
              (l.hasLooseBVar 1 || l.hasLooseBVar 2 || r.hasLooseBVar 1 || r.hasLooseBVar 2) &&
              (!l.isBVar || !r.isBVar)
            if maybeMemTy && hasReducibleMemSide then
              return true
          else if !e.isConstOf ``True && !e.isConstOf ``False then
            return true
        return false
      | _ => true
    else true
  | none => true

/-- Replace a value inside the active stack of a contract-stepping `run` goal along an equality. -/
theorem run_exists_replace_value {α : Type} {a b : α}
    {program : CIL.Program} {method pc : Nat}
    {args : List Value} {frame : Frame} {stack : α → List Value}
    {memory : Memory} {post : Memory → List Value → Prop}
    (eq : a = b)
    (next : ∃ fuel result returned,
      run program fuel method pc args frame (stack b) memory = .ok (result, returned) ∧
      post result returned) :
    ∃ fuel result returned,
      run program fuel method pc args frame (stack a) memory = .ok (result, returned) ∧
      post result returned :=
  eq ▸ next

#print axioms run_exists_replace_value

/-- Replace the active memory of a contract-stepping `run` goal along an equality. -/
theorem run_exists_replace_memory
    {program : CIL.Program} {method pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value}
    {m₁ m₂ : Memory} {post : Memory → List Value → Prop}
    (eq : m₁ = m₂)
    (next : ∃ fuel result returned,
      run program fuel method pc args frame stack m₂ = .ok (result, returned) ∧
      post result returned) :
    ∃ fuel result returned,
      run program fuel method pc args frame stack m₁ = .ok (result, returned) ∧
      post result returned :=
  eq ▸ next

#print axioms run_exists_replace_memory

/-- Replace both a stack value and the active memory of a contract-stepping `run` goal. -/
theorem run_exists_replace_value_memory {α : Type} {a b : α}
    {program : CIL.Program} {method pc : Nat}
    {args : List Value} {frame : Frame} {stack : α → List Value}
    {m₁ m₂ : Memory} {post : Memory → List Value → Prop}
    (eqVal : a = b) (eqMem : m₁ = m₂)
    (next : ∃ fuel result returned,
      run program fuel method pc args frame (stack b) m₂ = .ok (result, returned) ∧
      post result returned) :
    ∃ fuel result returned,
      run program fuel method pc args frame (stack a) m₁ = .ok (result, returned) ∧
      post result returned :=
  eqVal ▸ eqMem ▸ next

#print axioms run_exists_replace_value_memory

open Lean in
/-- Reduce literal `Prod.fst (a, b)` / `Prod.snd (a, b)` projections in `e` without unfolding
    definitions, running `dsimp`, or breaking DAG pointer sharing on projection-free subtrees. -/
private partial def simplifyPairProjs (e : Expr) : Expr :=
  if (e.find? fun s => s.isProj || s.isConstOf ``Prod.fst || s.isConstOf ``Prod.snd).isNone then
    e
  else match e with
  | .mdata d x => .mdata d (simplifyPairProjs x)
  | .proj ``Prod 0 x =>
    let x' := simplifyPairProjs x
    match x'.consumeMData.getAppFnArgs with
    | (``Prod.mk, #[_, _, a, _]) => a
    | _ => .proj ``Prod 0 x'
  | .proj ``Prod 1 x =>
    let x' := simplifyPairProjs x
    match x'.consumeMData.getAppFnArgs with
    | (``Prod.mk, #[_, _, _, b]) => b
    | _ => .proj ``Prod 1 x'
  | .proj s i x => .proj s i (simplifyPairProjs x)
  | .app .. =>
    match e.getAppFnArgs with
    | (``Prod.fst, #[_, _, p]) =>
      let p' := simplifyPairProjs p
      match p'.consumeMData.getAppFnArgs with
      | (``Prod.mk, #[_, _, a, _]) => a
      | _ => mkAppN e.getAppFn #[e.getAppArgs[0]!, e.getAppArgs[1]!, p']
    | (``Prod.snd, #[_, _, p]) =>
      let p' := simplifyPairProjs p
      match p'.consumeMData.getAppFnArgs with
      | (``Prod.mk, #[_, _, _, b]) => b
      | _ => mkAppN e.getAppFn #[e.getAppArgs[0]!, e.getAppArgs[1]!, p']
    | _ =>
      let fn := simplifyPairProjs e.getAppFn
      let args := e.getAppArgs.map simplifyPairProjs
      mkAppN fn args
  | .lam n t b bi => .lam n t (simplifyPairProjs b) bi
  | .forallE n t b bi => .forallE n t (simplifyPairProjs b) bi
  | .letE n t v b nd => .letE n t (simplifyPairProjs v) (simplifyPairProjs b) nd
  | _ => e

open Lean Elab Tactic Meta in
/-- When a newly composed `CallResult` proves `output = e` and/or `after = before` in `call.post`,
    rewrite the active goal target with `output = e` and (when present) `after = before` while
    keeping `called`, `output`, and `call` intact in the local context. When `after = before` holds,
    also unpacks remaining `SpanView.validate`, `read`, or `form` conjuncts restated at `before`;
    otherwise lifts any such conjunct mentioning `output` across `output = e`.
    Returns `true` iff `after = before` was rewritten. -/
private def rewriteCallPostTarget (callName : Name) : TacticM Bool := withMainContext do
  let some callDecl := (← getLCtx).findFromUserName? callName | return false
  let callType := (← instantiateMVars callDecl.type).consumeMData
  let some #[inTy, outTy, contract, progExpr, mIdxExpr, inExpr, beforeMem, afterMem, outExpr] :=
      argumentsOf? callType ``CIL.Safety.CallResult 9 | return false
  let afterC := afterMem.consumeMData
  let afterFVar? : Option FVarId :=
    if afterC.isFVar && !beforeMem.containsFVar afterC.fvarId! then some afterC.fvarId! else none
  let outC := outExpr.consumeMData
  let outFVar? : Option FVarId := if outC.isFVar then some outC.fvarId! else none
  if afterFVar?.isNone && outFVar?.isNone then return false
  let env ← getEnv
  if !contractPostMayRewriteTarget env contract then return false
  let saved ← saveState
  try
    let rawPost := mkAppN (mkConst ``CIL.Safety.CallResult.post)
      #[inTy, outTy, contract, progExpr, mIdxExpr, inExpr, beforeMem, afterMem, outExpr,
        callDecl.toExpr]
    let postTy := mkAppN (mkConst ``CIL.Safety.MethodContract.post)
      #[inTy, outTy, contract, inExpr, beforeMem, afterMem, outExpr]
    let postW ← reduceContractPostType postTy
    let mut work : Array (Expr × Expr) :=
      #[(mkApp2 (mkConst ``id [Level.zero]) postW rawPost, postW)]
    let mut memEq? : Option Expr := none
    let mut outEq? : Option (Expr × Expr) := none
    let mut outFstEq? : Option (Expr × Expr) := none
    let mut outSndEq? : Option (Expr × Expr) := none
    let mut extraFacts : Array (Expr × Expr) := #[]
    let rec matchOutProj? (outFVar : FVarId) (e : Expr) : MetaM (Option Nat) := do
      let ec := e.consumeMData
      if ec == mkFVar outFVar then return some 0
      unless ec.containsFVar outFVar do return none
      let check (x : Expr) : Option Nat :=
        let xc := x.consumeMData
        if xc == mkFVar outFVar then some 0
        else match xc with
          | .proj ``Prod 0 inner => if inner.consumeMData == mkFVar outFVar then some 1 else none
          | .proj ``Prod 1 inner => if inner.consumeMData == mkFVar outFVar then some 2 else none
          | _ => match xc.getAppFnArgs with
            | (``Prod.fst, #[_, _, inner]) =>
              if inner.consumeMData == mkFVar outFVar then some 1 else none
            | (``Prod.snd, #[_, _, inner]) =>
              if inner.consumeMData == mkFVar outFVar then some 2 else none
            | _ => none
      if let some tag := check ec then return some tag
      let ew := (← whnf ec).consumeMData
      if let some tag := check ew then return some tag
      match ew with
      | .proj ``Prod 0 inner =>
        if (← whnf inner).consumeMData == mkFVar outFVar then return some 1 else return none
      | .proj ``Prod 1 inner =>
        if (← whnf inner).consumeMData == mkFVar outFVar then return some 2 else return none
      | _ => match ew.getAppFnArgs with
        | (``Prod.fst, #[_, _, inner]) =>
          if (← whnf inner).consumeMData == mkFVar outFVar then return some 1 else return none
        | (``Prod.snd, #[_, _, inner]) =>
          if (← whnf inner).consumeMData == mkFVar outFVar then return some 2 else return none
        | _ => return none
    while !work.isEmpty do
      let (proof, rawPt) := work.back!
      work := work.pop
      let mut pt := (← instantiateMVars rawPt).consumeMData
      let mut curProof := proof
      if !(pt.isAppOfArity ``And 2) && pt.eq?.isNone &&
          !(pt.isConstOf ``True) && !(pt.isConstOf ``False) && !pt.isForall then
        let needsWhnf := match pt.getAppFn.consumeMData with
          | .const nm _ => match env.find? nm with
            | some (.defnInfo _) => true
            | _ => false
          | .lam .. | .letE .. | .proj .. => true
          | _ => false
        if needsWhnf then
          let ptW := (← whnf pt).consumeMData
          if ptW != pt then
            pt := ptW
            curProof := mkApp2 (mkConst ``id [Level.zero]) pt curProof
      if let some #[l, r] := argumentsOf? pt ``And 2 then
        work := work.push (mkApp3 (mkConst ``And.right) l r curProof, r)
        work := work.push (mkApp3 (mkConst ``And.left) l r curProof, l)
      else if let some (eqTy, lhs, rhs) := pt.eq? then
        let l := lhs.consumeMData
        let r := rhs.consumeMData
        -- Comparing a returned flag with the entry memory can evaluate its entire condition.
        if memEq?.isNone && afterFVar?.isSome && (← whnf eqTy).isConstOf ``Memory then
          if (← exprMemEq l afterMem) && (← exprMemEq r beforeMem) then
            let typedEq ← if l == afterMem && r == beforeMem then pure curProof
              else pure (mkApp2 (mkConst ``id [Level.zero]) (← mkEq afterMem beforeMem) curProof)
            memEq? := some typedEq
            continue
          else if (← exprMemEq l beforeMem) && (← exprMemEq r afterMem) then
            let symm ← mkEqSymm curProof
            let typedEq ← if r == afterMem && l == beforeMem then pure symm
              else pure (mkApp2 (mkConst ``id [Level.zero]) (← mkEq afterMem beforeMem) symm)
            memEq? := some typedEq
            continue
        if outEq?.isNone then
          if let some outFVar := outFVar? then
            let mut hit? : Option (Nat × Expr × Expr × Bool) := none
            if !r.containsFVar outFVar then
              if let some tag ← matchOutProj? outFVar l then
                hit? := some (tag, l, r, false)
            if hit?.isNone && !l.containsFVar outFVar then
              if let some tag ← matchOutProj? outFVar r then
                hit? := some (tag, r, l, true)
            if let some (tag, rawSide, val, flip) := hit? then
              let eqP ← if flip then mkEqSymm curProof else pure curProof
              let valSimp := simplifyPairProjs val
              match tag with
              | 0 =>
                let typedEq ← if rawSide == mkFVar outFVar then pure eqP
                  else pure (mkApp2 (mkConst ``id [Level.zero])
                    (← mkEq (mkFVar outFVar) valSimp) eqP)
                outEq? := some (typedEq, valSimp)
              | 1 =>
                if outFstEq?.isNone then outFstEq? := some (eqP, valSimp)
              | 2 =>
                if outSndEq?.isNone then outSndEq? := some (eqP, valSimp)
              | _ => pure ()
              continue
        if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
          let isTargetMem ←
            if let some #[_, m] := argumentsOf? l `CIL.Safety.SpanView.validate 2 then
              pure ((← exprMemEq m afterMem) || (← exprMemEq m beforeMem))
            else if let some #[m, _, _, _] := argumentsOf? l ``CIL.Safety.read 4 then
              pure ((← exprMemEq m afterMem) || (← exprMemEq m beforeMem))
            else if let some #[m, _] := argumentsOf? l ``CIL.Safety.form 2 then
              pure ((← exprMemEq m afterMem) || (← exprMemEq m beforeMem))
            else pure false
          if isTargetMem then
            extraFacts := extraFacts.push (curProof, pt)
    if outEq?.isNone then
      if let (some outFVar, some (fstP, fstVal), some (sndP, sndVal)) :=
          (outFVar?, outFstEq?, outSndEq?) then
        let outTyW := (← whnf outTy).consumeMData
        if let .const ``Prod [uA, uB] := outTyW.getAppFn then
          if let some #[α, β] := argumentsOf? outTyW ``Prod 2 then
            let pairVal := mkApp4 (mkConst ``Prod.mk [uA, uB]) α β fstVal sndVal
            let prodExt := mkApp6 (mkConst ``Prod.ext [uA, uB])
              α β (mkFVar outFVar) pairVal fstP sndP
            let eqTy ← mkEq (mkFVar outFVar) pairVal
            let prodExtTyped :=
              if outTyW == outTy then prodExt
              else mkApp2 (mkConst ``id [Level.zero]) eqTy prodExt
            outEq? := some (prodExtTyped, pairVal)
    if let (some (outEq, outRhs), some _) := (outEq?, outFVar?) then
      if let some (newRhs, rwEq) ← transportAllInputsExpr outRhs then
        outEq? := some (← mkEqTrans outEq rwEq, newRhs)
    if memEq?.isNone && outEq?.isNone then
      saved.restore
      return false
    -- Fast path for standard `∃ fuel result returned, run ... = .ok (result, returned) ∧ post`
    -- contract-stepping goals: replaces `output` in `stack` and/or `afterMem` without copying
    -- the full goal into an `Eq.ndrec` motive or running `isTypeCorrect` over the full goal.
    let rec tryFastRunReplace : TacticM (Option (Bool × Bool)) := do
      let goal ← getMainGoal
      let target := (← instantiateMVars (← goal.getType)).consumeMData
      let some #[_, fuelLam] := argumentsOf? target ``Exists 2 | return none
      let .lam fuelName fuelTy fuelBody fuelBi := fuelLam.consumeMData | return none
      let some #[_, resLam] := argumentsOf? fuelBody.consumeMData ``Exists 2 | return none
      let .lam resName resTy resBody resBi := resLam.consumeMData | return none
      let some #[_, retLam] := argumentsOf? resBody.consumeMData ``Exists 2 | return none
      let .lam retName retTy retBody retBi := retLam.consumeMData | return none
      let some #[eqExpr, postBody] := argumentsOf? retBody.consumeMData ``And 2 | return none
      if postBody.hasLooseBVar 2 then return none
      let some (eqTy, lhs, rhs) := eqExpr.consumeMData.eq? | return none
      let some #[rProg, rFuel, rMethod, rPc, rArgs, rFrame, rStack, rMem] :=
          argumentsOf? lhs.consumeMData ``CIL.Safety.run 8 | return none
      unless rFuel == .bvar 2 do return none
      let some #[_, _, pairRhs] := argumentsOf? rhs.consumeMData ``Except.ok 3 | return none
      let some #[_, _, pRes, pRet] := argumentsOf? pairRhs.consumeMData ``Prod.mk 4 | return none
      unless pRes == .bvar 1 && pRet == .bvar 0 do return none
      let outHit? : Option (FVarId × Expr × Expr) := match outEq?, outFVar? with
        | some (eqP, rhs), some fv =>
          if rStack.containsFVar fv && !rProg.containsFVar fv && !rMethod.containsFVar fv &&
              !rPc.containsFVar fv && !rArgs.containsFVar fv && !rFrame.containsFVar fv &&
              !rMem.containsFVar fv && !postBody.containsFVar fv then
            some (fv, rhs, eqP)
          else none
        | _, _ => none
      let memHit? : Option (FVarId × Expr) := match memEq?, afterFVar? with
        | some eqP, some fv =>
          if rMem == mkFVar fv && !rProg.containsFVar fv && !rMethod.containsFVar fv &&
              !rPc.containsFVar fv && !rArgs.containsFVar fv && !rFrame.containsFVar fv &&
              !rStack.containsFVar fv && !postBody.containsFVar fv then
            some (fv, eqP)
          else none
        | _, _ => none
      let postFn := Expr.lam resName resTy (Expr.lam retName retTy postBody retBi) resBi
      let mkRunTarget (newStack newMem : Expr) : Expr :=
        let newRun := mkAppN (mkConst ``CIL.Safety.run)
          #[rProg, rFuel, rMethod, rPc, rArgs, rFrame, newStack, newMem]
        let newEq := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) eqTy newRun rhs
        let newAnd := mkApp2 (mkConst ``And) newEq postBody
        mkApp2 (mkConst ``Exists [Level.succ Level.zero]) fuelTy
          (.lam fuelName fuelTy
            (mkApp2 (mkConst ``Exists [Level.succ Level.zero]) resTy
              (.lam resName resTy
                (mkApp2 (mkConst ``Exists [Level.succ Level.zero]) retTy
                  (.lam retName retTy newAnd retBi)) resBi)) fuelBi)
      match outHit?, memHit? with
      | some (outFv, outRhs, outEqP), some (_, memEqP) =>
        let stackFn := Expr.lam `x outTy (rStack.abstract #[mkFVar outFv]) .default
        let newStack := simplifyPairProjs (rStack.replaceFVarId outFv outRhs)
        let newGoal ← mkFreshExprSyntheticOpaqueMVar (mkRunTarget newStack beforeMem)
          (← goal.getTag)
        let proof := mkAppN (mkConst ``run_exists_replace_value_memory)
          #[outTy, mkFVar outFv, outRhs, rProg, rMethod, rPc, rArgs, rFrame, stackFn,
            afterMem, beforeMem, postFn, outEqP, memEqP, newGoal]
        goal.assign proof
        replaceMainGoal [newGoal.mvarId!]
        return some (true, true)
      | some (outFv, outRhs, outEqP), none =>
        if memEq?.isSome then return none
        let stackFn := Expr.lam `x outTy (rStack.abstract #[mkFVar outFv]) .default
        let newStack := simplifyPairProjs (rStack.replaceFVarId outFv outRhs)
        let newGoal ← mkFreshExprSyntheticOpaqueMVar (mkRunTarget newStack rMem) (← goal.getTag)
        let proof := mkAppN (mkConst ``run_exists_replace_value)
          #[outTy, mkFVar outFv, outRhs, rProg, rMethod, rPc, rArgs, rFrame, stackFn,
            rMem, postFn, outEqP, newGoal]
        goal.assign proof
        replaceMainGoal [newGoal.mvarId!]
        return some (true, false)
      | none, some (_, memEqP) =>
        if outEq?.isSome &&
            (match outFVar? with | some fv => target.containsFVar fv | none => false) then
          return none
        let newGoal ← mkFreshExprSyntheticOpaqueMVar (mkRunTarget rStack beforeMem) (← goal.getTag)
        let proof := mkAppN (mkConst ``run_exists_replace_memory)
          #[rProg, rMethod, rPc, rArgs, rFrame, rStack, afterMem, beforeMem, postFn,
            memEqP, newGoal]
        goal.assign proof
        replaceMainGoal [newGoal.mvarId!]
        return some (false, true)
      | none, none => return none
    let rec replaceGoalFVar (fvar : FVarId) (rhs eqProof : Expr) : TacticM Bool := do
      let goal ← getMainGoal
      let target ← instantiateMVars (← goal.getType)
      unless target.containsFVar fvar do return false
      let varTy ← instantiateMVars (← inferType (mkFVar fvar))
      let body := target.abstract #[mkFVar fvar]
      let motive := Expr.lam `x varTy body .default
      if ← isTypeCorrect motive then
        let newTarget := simplifyPairProjs (body.instantiate1 rhs)
        let symm ← mkEqSymm eqProof
        let newGoal ← mkFreshExprSyntheticOpaqueMVar newTarget (← goal.getTag)
        let proof ← mkEqNDRec motive newGoal symm
        goal.assign proof
        replaceMainGoal [newGoal.mvarId!]
        return true
      let rwRes ← goal.rewrite target eqProof
      replaceMainGoal [← goal.replaceTargetEq rwRes.eNew rwRes.eqProof]
      return true
    let mut outRewritten := false
    let mut memRewritten := false
    if let some (oRw, mRw) ← tryFastRunReplace then
      outRewritten := oRw
      memRewritten := mRw
    else
      if let (some (outEq, outRhs), some outFVar) := (outEq?, outFVar?) then
        try
          outRewritten ← replaceGoalFVar outFVar outRhs outEq
        catch _ => pure ()
      if let (some memEq, some afterFVar) := (memEq?, afterFVar?) then
        discard <| replaceGoalFVar afterFVar beforeMem memEq
        memRewritten := true
    if let (some memEq, some afterFVar) := (memEq?, afterFVar?) then
      for (factProof, factType) in extraFacts do
        try
          let mut curProof := factProof
          let mut curType := factType
          if curType.containsFVar afterFVar then
            let motive :=
              Expr.lam `m (mkConst ``Memory) (curType.abstract #[mkFVar afterFVar]) .default
            curProof ← mkEqNDRec motive curProof memEq
            curType := curType.replaceFVarId afterFVar beforeMem
          if let (some (outEq, outRhs), some outFVar) := (outEq?, outFVar?) then
            if curType.containsFVar outFVar then
              let motive :=
                Expr.lam `v outTy (curType.abstract #[mkFVar outFVar]) .default
              curProof ← mkEqNDRec motive curProof outEq
              curType := curType.replaceFVarId outFVar outRhs
              if curType.containsFVar afterFVar then
                let motiveMem :=
                  Expr.lam `m (mkConst ``Memory) (curType.abstract #[mkFVar afterFVar]) .default
                curProof ← mkEqNDRec motiveMem curProof memEq
                curType := curType.replaceFVarId afterFVar beforeMem
          if let some (tTy, tPrf) ← transportAllInputsFact curProof curType then
            curType := tTy
            curProof := tPrf
          let nm ← mkFreshUserName `cilOutputFact
          replaceMainGoal [(← addFact (← getMainGoal) nm curType curProof).2]
        catch _ => pure ()
    else if let (some (outEq, outRhs), some outFVar) := (outEq?, outFVar?) then
      for (factProof, factType) in extraFacts do
        if factType.containsFVar outFVar then
          try
            let motive :=
              Expr.lam `v outTy (factType.abstract #[mkFVar outFVar]) .default
            let mut curProof ← mkEqNDRec motive factProof outEq
            let mut curType := factType.replaceFVarId outFVar outRhs
            if let some (tTy, tPrf) ← transportAllInputsFact curProof curType then
              curType := tTy
              curProof := tPrf
            let nm ← mkFreshUserName `cilOutputFact
            replaceMainGoal [(← addFact (← getMainGoal) nm curType curProof).2]
          catch _ => pure ()
    if outRewritten then
      let postTarget ← instantiateMVars (← getMainTarget)
      if (postTarget.find? (·.isConstOf ``HAppend.hAppend)).isSome then
        evalTactic (← `(tactic| cil_stack_cleanup))
    return memRewritten
  catch _ =>
    saved.restore
    return false

open Lean Elab Tactic Meta in
/-- In non-snapshot mode, unpack `SpanView.validate`, `read`, and `form` from `call.post` and,
    for empty-footprint calls, lazily carry `WellFormed`, `MemoryBelow`, `ValidCall` (via
    `cilOutputCall`), `StaticWorldValid`, and bare `read`/`form` to `afterMem` using direct
    kernel proof terms without tactic elaboration. -/
private def carryNonSnapshotCallFacts (callName : Name) : TacticM Unit := withMainContext do
  let some callDecl := (← getLCtx).findFromUserName? callName | return
  let callType := (← instantiateMVars callDecl.type).consumeMData
  let some #[_, _, contract, prog, _, _, beforeMem, afterMem, _] :=
      argumentsOf? callType ``CIL.Safety.CallResult 9 | return
  let env ← getEnv
  -- Unpack `SpanView.validate`, `read`, and `form` at `afterMem` from `call.post`.
  if contractPostMayMentionFacts env contract then
    let savedPost ← saveState
    try
      let rawPost ← mkAppM ``CIL.Safety.CallResult.post #[callDecl.toExpr]
      let postTy ← instantiateMVars (← inferType rawPost)
      let postW ← reduceContractPostType postTy
      let mut work : Array (Expr × Expr) :=
        #[(mkApp2 (mkConst ``id [Level.zero]) postW rawPost, postW)]
      while !work.isEmpty do
        let (p, rawPt) := work.back!
        work := work.pop
        let pt := (← instantiateMVars rawPt).consumeMData
        if let some #[l, r] := argumentsOf? pt ``And 2 then
          work := work.push (mkApp3 (mkConst ``And.right) l r p, r)
          work := work.push (mkApp3 (mkConst ``And.left) l r p, l)
        else if let some (_, lhs, rhs) := pt.eq? then
          if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
            let l := lhs.consumeMData
            let isTargetMem ← do
              if let some #[_, m] := argumentsOf? l `CIL.Safety.SpanView.validate 2 then
                exprMemEq m afterMem
              else if let some #[m, _, _, _] := argumentsOf? l ``CIL.Safety.read 4 then
                exprMemEq m afterMem
              else if let some #[m, _] := argumentsOf? l ``CIL.Safety.form 2 then
                exprMemEq m afterMem
              else pure false
            if isTargetMem then
              let (finalTy, finalPrf) ← match ← transportAllInputsFact p pt with
                | some pair => pure pair
                | none => pure (pt, p)
              let nm ← mkFreshUserName `cilOutputFact
              replaceMainGoal [(← addFact (← getMainGoal) nm finalTy finalPrf).2]
    catch _ => savedPost.restore
  -- Scan `lctx` cheaply for facts directly at `beforeMem`, skipping decls that cannot mention it.
  let mut formedBefore? : Option Expr := none
  let mut validBefores : Array (Expr × Expr) := #[]
  let mut readBefores : Array (Expr × Expr × Expr) := #[]
  let mut formBefores : Array Expr := #[]
  let mut worldBefores : Array (Expr × Expr) := #[]
  let beforeFVar? : Option FVarId ← match beforeMem.consumeMData with
    | .fvar fid =>
      if ← fid.isLetVar then pure none else pure (some fid)
    | _ => pure none
  for decl in ← getLCtx do
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    if let some fid := beforeFVar? then
      if !decl.type.containsFVar fid then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    if dt.isAppOfArity ``Memory.WellFormed 1 then
      if formedBefore?.isNone && (← exprMemEq dt.appArg! beforeMem) then
        formedBefore? := some decl.toExpr
    else if let some #[vMem, vIn, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
      if ← exprMemEq vMem beforeMem then
        validBefores := validBefores.push (decl.toExpr, vIn)
    else if let some #[d, wMem] := argumentsOf? dt ``StaticWorldValid 2 then
      if ← exprMemEq wMem beforeMem then
        worldBefores := worldBefores.push (d, decl.toExpr)
    else if let some (_, hlhs, hrhs) := dt.eq? then
      let l := hlhs.consumeMData
      if let some #[rMem, rRef, rWidth, _] := argumentsOf? l ``CIL.Safety.read 4 then
        if (← exprMemEq rMem beforeMem) && (← whnfR hrhs).isAppOfArity ``Except.ok 3 then
          readBefores := readBefores.push (decl.toExpr, rRef, rWidth)
      else if let some #[fMem, _] := argumentsOf? l ``CIL.Safety.form 2 then
        if (← exprMemEq fMem beforeMem) && (← whnfR hrhs).isAppOfArity ``Except.ok 3 then
          formBefores := formBefores.push decl.toExpr
    else
      let carryTargets := #[``Memory.WellFormed, `CIL.Safety.ValidCall, ``StaticWorldValid]
      if propTypeMayHaveHead env dt carryTargets then
        for (head, subProof, subType) in ← extractByHeadFromProof decl.toExpr dt carryTargets do
          if head == ``Memory.WellFormed then
            if formedBefore?.isNone && (← exprMemEq subType.appArg! beforeMem) then
              formedBefore? := some subProof
          else if head == `CIL.Safety.ValidCall then
            if let some #[vMem, vIn, _] := argumentsOf? subType `CIL.Safety.ValidCall 3 then
              if ← exprMemEq vMem beforeMem then
                validBefores := validBefores.push (subProof, vIn)
          else if head == ``StaticWorldValid then
            if let some #[d, wMem] := argumentsOf? subType ``StaticWorldValid 2 then
              if ← exprMemEq wMem beforeMem then
                worldBefores := worldBefores.push (d, subProof)
  if validBefores.isEmpty && readBefores.isEmpty &&
      formBefores.isEmpty && worldBefores.isEmpty then
    return
  -- Skip empty-footprint carry completely when the next instruction is cheaply known to be a
  -- scalar or void `ret` that reads no memory.
  let skipEmptyCarry ← withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let some runApp := headRunTerm? target | return false
    let args := runApp.getAppArgs
    let stackW ← whnfD args[6]!
    let isScalarOrNilStack ← do
      if stackW.isAppOf ``List.nil then pure true
      else if let some #[_, hd, tl] := argumentsOf? stackW ``List.cons 3 then
        pure ((← whnfD tl).isAppOf ``List.nil && (← whnfD hd).isAppOf ``Value.scalar)
      else pure false
    if !isScalarOrNilStack then return false
    nextOpIsRetCheap args[0]! args[2]! args[3]!
  if skipEmptyCarry then return
  let savedEmpty ← saveState
  try
    let framed ← mkAppM ``CIL.Safety.CallResult.framed #[callDecl.toExpr]
    let framedTy ← instantiateMVars (← inferType framed)
    let framedW ← match ← unfoldDefinition? framedTy.consumeMData with
      | some u => pure u.headBeta
      | none => pure framedTy
    let some #[fp, _, _] := argumentsOf? framedW ``CIL.Safety.Confined 3 | return
    let fpR ← reduceContractFootprint fp
    unless fpR.isAppOf ``List.nil do return
    if formedBefore?.isNone then
      if let some (v0, _) := validBefores[0]? then
        formedBefore? := some (← mkAppM `CIL.Safety.ValidCall.wellFormed #[v0])
    let entryTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
      (mkConst ``Reference) (mkConst ``Nat)
    let framedClean := mkApp2 (mkConst ``id [Level.zero])
      (mkApp3 (mkConst ``CIL.Safety.Confined)
        (mkApp (mkConst ``List.nil [Level.zero]) entryTy)
        beforeMem afterMem)
      framed
    let carriedValidRef ← IO.mkRef false
    if !validBefores.isEmpty then
      let mut formedAfter? : Option Expr := none
      if let some fBefore := formedBefore? then
        let wfAfter ← mkAppM ``CIL.Safety.CallResult.wellFormed #[callDecl.toExpr, fBefore]
        let wfTy ← instantiateMVars (← inferType wfAfter)
        let nm ← mkFreshUserName `callFormed
        let (fv, g) ← addFact (← getMainGoal) nm wfTy wfAfter
        replaceMainGoal [g]
        formedAfter? := some (mkFVar fv)
      let belowPrf ← mkAppM ``CIL.Safety.Confined.nil_memoryBelow #[framedClean]
      let belowTy ← instantiateMVars (← inferType belowPrf)
      let belowNm ← mkFreshUserName `callBelow
      replaceMainGoal [(← addFact (← getMainGoal) belowNm belowTy belowPrf).2]
      if let some fAfter := formedAfter? then
        if env.contains `CIL.Safety.ValidCall.after_confined then
          withMainContext do
            let viewTy := mkConst `CIL.Safety.ArgumentView
            let innerPred := Expr.lam `entry entryTy
              (mkApp3 (mkConst ``CIL.Safety.Apart)
                (mkApp (mkConst `CIL.Safety.ArgumentView.reference) (mkBVar 2))
                (mkApp (mkConst `CIL.Safety.ArgumentView.width) (mkBVar 2))
                (mkBVar 0)) .default
            let innerNil := mkApp2 (mkConst ``CIL.Safety.forall_mem_nil [Level.zero])
              entryTy innerPred
            for (vProof, vIn) in validBefores do
              let savedV ← saveState
              try
                let apartAll := Expr.lam `input viewTy
                  (Expr.lam `_ (mkApp5 (mkConst ``Membership.mem [Level.zero, Level.zero])
                    viewTy (mkApp (mkConst ``List [Level.zero]) viewTy)
                    (mkApp (mkConst ``List.instMembership [Level.zero]) viewTy)
                    vIn (mkBVar 0)) innerNil .default) .default
                let nextV ← mkAppM `CIL.Safety.ValidCall.after_confined
                  #[vProof, framedClean, fAfter, apartAll]
                let nextVTy ← instantiateMVars (← inferType nextV)
                let nm ← mkFreshUserName `cilOutputCall
                replaceMainGoal [(← addFact (← getMainGoal) nm nextVTy nextV).2]
                carriedValidRef.set true
              catch _ => savedV.restore
    let carriedValid ← carriedValidRef.get
    if let some fBefore := formedBefore? then
      withMainContext do
        if !readBefores.isEmpty then
          for (rProof, rRef, rWidth) in readBefores do
            let savedR ← saveState
            try
              let pred := Expr.lam `entry entryTy
                (mkApp3 (mkConst ``CIL.Safety.Apart) rRef rWidth (mkBVar 0)) .default
              let apartNil := mkApp2 (mkConst ``CIL.Safety.forall_mem_nil [Level.zero])
                entryTy pred
              let nextR ← mkAppM ``CIL.Safety.Confined.read_apart
                #[framedClean, fBefore, rProof, apartNil]
              let nm ← mkFreshUserName `cilOutputRead
              replaceMainGoal [(← addFact (← getMainGoal) nm
                (← instantiateMVars (← inferType nextR)) nextR).2]
            catch _ => savedR.restore
        if !carriedValid && !formBefores.isEmpty && env.contains `CIL.Safety.Confined.form then
          for fProof in formBefores do
            let savedF ← saveState
            try
              let nextF ← mkAppM `CIL.Safety.Confined.form #[framedClean, fBefore, fProof]
              let nm ← mkFreshUserName `cilOutputFact
              replaceMainGoal [(← addFact (← getMainGoal) nm
                (← instantiateMVars (← inferType nextF)) nextF).2]
            catch _ => savedF.restore
        if !worldBefores.isEmpty then
          let progDescs := mkApp (mkConst `CIL.Safety.programStaticDescriptors) prog
          for (d, wProof) in worldBefores do
            if d == progDescs || (← withReducible (withNewMCtxDepth (isDefEq d progDescs))) then
              let savedW ← saveState
              try
                let nextW ← mkAppM ``CIL.Safety.CallResult.staticWorld
                  #[callDecl.toExpr, fBefore, wProof]
                let nm ← mkFreshUserName `callWorld
                replaceMainGoal [(← addFact (← getMainGoal) nm
                  (← instantiateMVars (← inferType nextW)) nextW).2]
                break
              catch _ => savedW.restore
    pure ()
  catch _ => savedEmpty.restore

open Lean Elab Tactic Meta in
/-- Extract equality proofs `output = rhs` from `CallResult.post` hypotheses in scope whose
    `output` free variable occurs in `stackExpr`, for fallback rewriting when `ret` or a
    subsequent step cannot reduce an abstract call result. When `abstractStackOnly` is `true`,
    restricts extraction to `List Value`, `List (BitVec _)`, `Value`, or `CIL.Value` call outputs
    so non-`ret` steps do not retry with unrelated scalar equalities. -/
def callPostOutputEqs (stackExpr : Expr) (abstractStackOnly : Bool := false) :
    TacticM (Array Term) := withMainContext do
  let stackExpr ← instantiateMVars stackExpr
  let mut eqs : Array Term := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    let some #[_, outTy, _, _, _, _, _, _, outExpr] := argumentsOf? dt ``CIL.Safety.CallResult 9
      | continue
    if abstractStackOnly then
      let outTyC := (← whnfR outTy).consumeMData
      let isAbstractStack ←
        if outTyC.isConstOf ``CIL.Safety.Value || outTyC.isConstOf ``CIL.Value then
          pure true
        else if outTyC.isAppOfArity ``List 1 then do
          let elemTy := (← whnfR outTyC.appArg!).consumeMData
          pure (elemTy.isConstOf ``CIL.Safety.Value || elemTy.isAppOfArity ``BitVec 1)
        else
          pure false
      unless isAbstractStack do continue
    let outC := outExpr.consumeMData
    if !outC.isFVar then continue
    let outFVar := outC.fvarId!
    if !stackExpr.containsFVar outFVar then continue
    try
      let rawPost ← mkAppM ``CIL.Safety.CallResult.post #[decl.toExpr]
      let postTy ← instantiateMVars (← inferType rawPost)
      let postW ← reduceContractPostType postTy
      let mut work : Array (Expr × Expr) :=
        #[(mkApp2 (mkConst ``id [Level.zero]) postW rawPost, postW)]
      while !work.isEmpty do
        let (proof, rawPt) := work.back!
        work := work.pop
        let pt := (← instantiateMVars rawPt).consumeMData
        if let some #[l, r] := argumentsOf? pt ``And 2 then
          work := work.push (mkApp3 (mkConst ``And.right) l r proof, r)
          work := work.push (mkApp3 (mkConst ``And.left) l r proof, l)
        else if let some (_, lhs, rhs) := pt.eq? then
          let l := lhs.consumeMData
          let r := rhs.consumeMData
          if l == mkFVar outFVar && !r.containsFVar outFVar then
            let finalP ← match ← transportAllInputsExpr r with
              | some (_, rwEq) => mkEqTrans proof rwEq
              | none => pure proof
            eqs := eqs.push (← Term.exprToSyntax finalP)
          else if r == mkFVar outFVar && !l.containsFVar outFVar then
            let sym ← mkEqSymm proof
            let finalP ← match ← transportAllInputsExpr l with
              | some (_, rwEq) => mkEqTrans sym rwEq
              | none => pure sym
            eqs := eqs.push (← Term.exprToSyntax finalP)
    catch _ => pure ()
  return eqs

open Lean Elab Tactic Meta in
/-- Discharge a contract call's `permitted` precondition goal using direct head matching,
    shared `PreconditionMemCtx`, `ValidCall`/conjunct solvers, and `simp` over `facts`.
    Returns remaining open subgoals (empty when fully discharged); when `input?` has no ghost
    metavariables and not every conjunct closes, restores `permitted` untouched. -/
def dischargePreconditionGoal (permitted : MVarId) (input? : Option Expr)
    (facts : Array Term) : TacticM (List MVarId) := do
  let ctxRef ← IO.mkRef (none : Option PreconditionMemCtx)
  let hadGhostMVar ← match input? with
    | some inp => pure (← instantiateMVars inp).hasExprMVar
    | none => pure false
  let closedDirectly ← if hadGhostMVar then pure false else do
    if ← closeConjunctByHead permitted then pure true
    else closeValidCallGoal permitted ctxRef
  if closedDirectly then return []
  let beforePrecondition ← saveState
  let closedBySimpOnly ←
    if facts.isEmpty then pure false
    else try
        let rem ← withoutRecover <| Tactic.run permitted do
          evalTactic (← `(tactic| simp only [$[$facts:term],*]))
        if rem.isEmpty then pure true
        else beforePrecondition.restore; pure false
      catch _ =>
        beforePrecondition.restore
        pure false
  if closedBySimpOnly then return []
  -- Unfold `MethodContract.pre` and split conjunctions so individual conjuncts discharge via
  -- direct lookup, shared `PreconditionMemCtx`, or `simp`, and instantiate ghost inputs. Keep a
  -- partial split only when it resolved ghost metavariables; otherwise restore `permitted`.
  let savedSplit ← saveState
  try
    let subgoals ← withoutRecover <| Tactic.run permitted do
      let splitGoals ← splitAndGoals [← getMainGoal]
      let mut unsolved : List MVarId := []
      for subgoal in splitGoals do
        setGoals [subgoal]
        let savedSub ← saveState
        try
          let curTarget ← instantiateMVars (← subgoal.getType)
          if (curTarget.find? fun e =>
              e.isConstOf ``Prod.fst || e.isConstOf ``Prod.snd).isSome then
            evalTactic (← `(tactic| try dsimp only [Prod.fst, Prod.snd]))
          let curGoal ← getMainGoal
          if ← closeConjunctByHead curGoal then continue
          if ← closeValidCallGoal curGoal ctxRef then continue
          if ← closePreconditionConjunct curGoal ctxRef then continue
          let curTy := (← instantiateMVars (← curGoal.getType)).consumeMData
          let isStaticWorld := curTy.isAppOfArity ``StaticWorldValid 2
          let isCheckedMemEq := match curTy.eq? with
            | some (_, lhs, _) =>
              let l := lhs.consumeMData
              l.isAppOfArity ``CIL.Safety.read 4 ||
              l.isAppOfArity ``CIL.Safety.access 5 ||
              l.isAppOfArity ``CIL.Safety.form 2
            | none => false
          if isStaticWorld then
            evalTactic (← `(tactic| assumption))
          else if hadGhostMVar && isCheckedMemEq then
            if facts.isEmpty then throwError "Checked memory precondition remained open"
            evalTactic (← `(tactic| simp [$[$facts:term],*]))
            unless (← getGoals).isEmpty do throwError "Checked memory precondition remained open"
          else if hadGhostMVar then
            evalTactic (← `(tactic|
              first | assumption | trivial | rfl | simp [$[$facts:term],*]))
            unless (← getGoals).isEmpty do throwError "Conjunct remained open"
          else
            evalTactic (← `(tactic| first | assumption | simp [$[$facts:term],*]))
            unless (← getGoals).isEmpty do throwError "Conjunct remained open"
        catch _ =>
          savedSub.restore
          if !hadGhostMVar then throwError "Conjunct remained open"
          unsolved := unsolved ++ [subgoal]
      setGoals unsolved
    let resolvedGhosts ← match input? with
      | some inp => pure (hadGhostMVar && !(← instantiateMVars inp).hasExprMVar)
      | none => pure false
    if subgoals.isEmpty || resolvedGhosts then
      return subgoals
    savedSplit.restore
    return [permitted]
  catch _ =>
    savedSplit.restore
    return [permitted]

open Lean Elab Tactic Meta in
/-- Apply a matching contract and expose its `CallResult` to the caller continuation. When
    `inSnapshotMode` is `false`, lazily carries non-snapshot facts across empty-footprint calls.
    When `rewritePurePost` is `true`, rewrites `after = before` (and `output = e`) in the goal
    target for pure calls. -/
def cilContractApply (methodFound instructionFound : Term) (facts : Array Term)
    (inSnapshotMode : Bool := false) (rewritePurePost : Bool := true) : TacticM Unit := do
  let lctx ← getLCtx
  let mut candidates : Array Term := #[]
  for f in facts do
    if f.raw.isIdent then
      let nm := f.raw.getId
      if let some decl := lctx.findFromUserName? nm then
        let ty := (← instantiateMVars decl.type).consumeMData
        if !ty.getForallBody.consumeMData.isAppOfArity ``CIL.Safety.MethodContract.Holds 5 then
          continue
      else
        let s := nm.eraseMacroScopes.toString
        if s.startsWith "cilOutput" || s.startsWith "callFormed" || s.startsWith "callBelow" ||
            s.startsWith "callWorld" || s.startsWith "local" || s.startsWith "snapshot" then
          continue
    candidates := candidates.push f
  for name in contractTheorems.getState (← getEnv) do
    candidates := candidates.push (mkIdent name)
  if candidates.isEmpty then
    throwError "No matching method contract"
  -- Resolve the linked callee index only when contract candidates exist; unlinked calls cannot
  -- match any `MethodContract.Holds`, and non-matching callee indices skip `run_call_of_contract`.
  let mut targetCalleeIdx? : Option Nat := none
  let mut isUnlinkedCall := false
  try
    let target ← instantiateMVars (← getMainTarget)
    if let some runApp := headRunTerm? target then
      let pcExpr := runApp.getAppArgs[3]!
      let mProof ← Term.withoutErrToSorry <| Term.elabTerm methodFound none
      let mTy := (← instantiateMVars (← inferType mProof)).consumeMData
      if let some (_, _, rhs) := mTy.eq? then
        if let some #[_, bodyExpr] := argumentsOf? (← whnfR rhs) ``Option.some 2 then
          if let some linkEq ← stepLinkFact? bodyExpr pcExpr facts then
            let lTy := (← instantiateMVars (← inferType linkEq)).consumeMData
            if let some (_, _, lRhs) := lTy.eq? then
              let lRhsW := (← whnfR lRhs).consumeMData
              if lRhsW.isAppOfArity ``Option.none 1 then
                isUnlinkedCall := true
              else if let some #[_, linkVal] := argumentsOf? lRhsW ``Option.some 2 then
                if let some #[cIdx] := argumentsOf? (← whnfR linkVal) ``CIL.Link.direct 1 then
                  targetCalleeIdx? := ← getNatValue? (← whnf cIdx)
  catch _ => pure ()
  if isUnlinkedCall then
    throwError "Call site is not linked to a contract callee"
  if let some wantIdx := targetCalleeIdx? then
    let mut filtered : Array Term := #[]
    for f in candidates do
      let mut keep := true
      if f.raw.isIdent then
        if let some decl := lctx.findFromUserName? f.raw.getId then
          let body := (← instantiateMVars decl.type).consumeMData.getForallBody.consumeMData
          if let some candIdxExpr := argument? body 4 then
            if let some candIdx ← try getNatValue? (← whnf candIdxExpr) catch _ => pure none then
              if candIdx != wantIdx then keep := false
      if keep then filtered := filtered.push f
    candidates := filtered
  for candidate in candidates do
    let fieldwise ← IO.mkRef false
    for retry in [false, true] do
      -- Only a structure that could not be taken whole is tried again, field by field.
      if retry && !(← fieldwise.get) then break
      let saved ← saveState
      try
        let proof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm candidate none
        let proofType ← instantiateMVars (← inferType proof)
        unless proofType.getForallBody.isAppOfArity ``CIL.Safety.MethodContract.Holds 5 do
          throwError "Not a method contract"
        let (parameters, _, type) ← forallMetaTelescope proofType
        let type ← instantiateMVars type
        unless type.isAppOfArity ``CIL.Safety.MethodContract.Holds 5 do
          throwError "Not a method contract"
        if let some wantIdx := targetCalleeIdx? then
          if let some candIdxExpr := argument? type 4 then
            if let some candIdx ← try getNatValue? (← whnf candIdxExpr) catch _ => pure none then
              if candIdx != wantIdx then
                throwError "Callee index mismatch"
        let some inputType := argument? type 0 | throwError "Not a method contract"
        let (structured, thenStructured) ← cilContractInputForms inputType
        fieldwise.set (!retry && thenStructured)
        let input ← if structured || retry then cilContractInput inputType
          else mkFreshExprMVar inputType
        let inputSyntax ← Term.exprToSyntax input
        let proofSyntax ← Term.exprToSyntax (mkAppN proof parameters)
        let siblings := (← getGoals).tail
        let tag ← (← getMainGoal).getTag
        evalTactic (← `(tactic| (
          cil_strict cil_refine_by CIL.Safety.run_call_of_contract $proofSyntax $inputSyntax
            $methodFound $instructionFound
            (by cil_checked_step_normalized [$facts,*]) ?_ ?_ ?_)))
        let encodedGoal :: restGoals ← getGoals
          | throwError "The contract input could not be inferred from the call arguments"
        encodedGoal.withContext do
          if let some (_, lhs, rhs) := (← instantiateMVars (← encodedGoal.getType)).eq? then
            matchContractArgs lhs rhs
        setGoals [encodedGoal]
        evalTactic (← `(tactic| rfl))
        setGoals restGoals
        for parameter in parameters do
          let .mvar binding := parameter
            | throwError "The contract binding is not a metavariable:{indentExpr parameter}"
          unless ← binding.isAssigned do
            let remaining ← Tactic.run binding (evalTactic (← `(tactic|
              first | assumption | cil_lookup [$facts,*])))
            unless remaining.isEmpty do
              throwError "The contract binding could not be established"
        let pending ← getGoals
        unless pending.length == siblings.length + 2 do
          throwError "The contract input could not be inferred from the call arguments"
        let permitted :: continuation :: _ := pending
          | throwError "The contract input could not be inferred from the call arguments"
        permitted.setTag (preconditionTag type)
        continuation.setTag tag
        let remainingPre ← dischargePreconditionGoal permitted (some input) facts
        if (← instantiateMVars input).hasExprMVar then
          throwError "The contract input has fields not determined by the call or precondition"
        setGoals [continuation]
        let (called, output, call) ← continuation.withContext cilCallNames
        evalTactic (← `(tactic| (
          intro $called:ident $output:ident $call:ident
          cil_unfold_contracts
          cil_stack_cleanup)))
        let memSubstituted ←
          if rewritePurePost then rewriteCallPostTarget call.getId else pure false
        withMainContext do
          let postTarget ← instantiateMVars (← getMainTarget)
          if (postTarget.find? fun e =>
              e.isProj || e.isConstOf ``Prod.fst || e.isConstOf ``Prod.snd).isSome then
            evalTactic (← `(tactic| try dsimp only [Prod.fst, Prod.snd]))
        -- In non-snapshot mode, lazily carry `ValidCall`, `WellFormed`, `MemoryBelow`, `form`,
        -- `read`, and `call.post` facts across empty-footprint calls so straight-line walks
        -- without local homes continue stepping past pure helper calls.
        unless inSnapshotMode || memSubstituted do
          carryNonSnapshotCallFacts call.getId
        let remaining ← getGoals
        let preGoals ← if !remainingPre.isEmpty then pure remainingPre
          else if ← permitted.isAssigned then pure [] else pure [permitted]
        setGoals (remaining ++ preGoals ++ siblings)
        return
      catch _ => saved.restore
  throwError "No matching contract with an established precondition"

open Lean Elab Tactic Meta in
/-- Whether any supplied fact in `facts` has a type mentioning `Memory.WellFormed`, so fallback
    stepping supplies `current.WellFormed` only when a conditional lemma can actually consume it. -/
private def factsMentionWellFormed (facts : Array Term) : TacticM Bool := withMainContext do
  let lctx ← getLCtx
  let env ← getEnv
  for fact in facts do
    if fact.raw.isIdent then
      let id := fact.raw.getId
      if let some decl := lctx.findFromUserName? id then
        if ((← instantiateMVars decl.type).find? (·.isConstOf ``Memory.WellFormed)).isSome then
          return true
        continue
      let resolved? ←
        try pure (some (← resolveGlobalConstNoOverload fact.raw))
        catch _ => pure none
      if let some constName := resolved? then
        if let some info := env.find? constName then
          if (info.type.find? (·.isConstOf ``Memory.WellFormed)).isSome then
            return true
          continue
    let saved ← saveState
    let hasWf ← try
        let termExpr ← Term.withoutErrToSorry <| Term.elabTerm fact none
        let termType ← instantiateMVars (← inferType termExpr)
        pure (termType.find? (·.isConstOf ``Memory.WellFormed)).isSome
      catch _ => pure false
      finally saved.restore
    if hasWf then return true
  return false

open Lean Elab Tactic Meta in
/-- Find a `Memory.WellFormed memory` proof term in the local context (directly, or via
    `ValidCall.wellFormed`, `EntryMemory.wellFormed`, or `LoopFrame.wellFormed`) for fallback
    stepping of conditional rewrite lemmas requiring `WellFormed`. -/
private def currentWellFormedTerm? (memory : Expr) : TacticM (Option Term) := withMainContext do
  let lctx ← getLCtx
  let startIdx := match memory.consumeMData with
    | .fvar fid => match lctx.find? fid with
      | some d => if d.isLet then 0 else d.index + 1
      | none => 0
    | _ => 0
  let mut direct? : Option LocalDecl := none
  let mut fallback? : Option (Name × LocalDecl) := none
  for i in [startIdx:lctx.numIndices] do
    let some decl := lctx.decls[i]! | continue
    if decl.isImplementationDetail then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    if dt.isAppOfArity ``Memory.WellFormed 1 then
      if ← exprMemEq dt.appArg! memory then
        direct? := some decl
    else if direct?.isNone && fallback?.isNone then
      if let some #[m, _, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
        if ← exprMemEq m memory then
          fallback? := some (`CIL.Safety.ValidCall.wellFormed, decl)
      else if let some #[_, m] := argumentsOf? dt `CIL.Safety.EntryMemory 2 then
        if ← exprMemEq m memory then
          fallback? := some (`CIL.Safety.EntryMemory.wellFormed, decl)
      else if let some #[_, _, m, _, _, _] := argumentsOf? dt `CIL.Safety.LoopFrame 6 then
        if ← exprMemEq m memory then
          fallback? := some (`CIL.Safety.LoopFrame.wellFormed, decl)
  if let some decl := direct? then
    return some (← Term.exprToSyntax decl.toExpr)
  if let some (lemmaName, decl) := fallback? then
    if (← getEnv).contains lemmaName then
      return some (Syntax.mkApp (mkCIdent lemmaName) #[← Term.exprToSyntax decl.toExpr])
  return none

open Lean Elab Tactic Meta in
/-- Rewrite the active goal with `CallResult.post` output equalities and normalize the resulting
    stack so subsequent instructions (such as `ceq` or `xor` in flag-negating wrappers) match
    concrete step equations directly. Returns `true` when the goal target changed. -/
def rewriteGoalWithPostEqs (postEqs : Array Term) : TacticM Bool := do
  if postEqs.isEmpty then return false
  let beforeTarget ← withMainContext do instantiateMVars (← getMainTarget)
  let saved ← saveState
  try
    Term.withoutErrToSorry <| withoutRecover <|
      evalTactic (← `(tactic| simp only [$[$postEqs:term],*]))
    evalTactic (← `(tactic| cil_stack_cleanup))
    let afterTarget ← withMainContext do instantiateMVars (← getMainTarget)
    if afterTarget != beforeTarget then return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

open Lean Elab Tactic Meta in
/-- After `.ret`, refold `leaveFrame expandedFrame mem` back to `leaveFrame entryFrame mem`
    whenever `expandedFrame` is a literal `Frame.mk` whose `owned` list matches a folded
    `enterFrame ... = .ok (entryFrame, _)` in context (such as a `bind_entry` frame), using
    `leaveFrame_eq_of_owned_eq` so `rw` against `frameLeaveBelow` / `enterFrame` matches
    syntactically without unfolding `leaveFrame`. -/
private def refoldLeaveFrameToEntry : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let leaves := Id.run do
    let mut found : Array Expr := #[]
    let mut visited : Std.HashSet Expr := {}
    let mut stack : Array Expr := #[target]
    while !stack.isEmpty do
      let cur := stack.back!
      stack := stack.pop
      if visited.contains cur then continue
      visited := visited.insert cur
      let curC := cur.consumeMData
      if curC.isAppOfArity ``CIL.Safety.leaveFrame 2 && !curC.hasLooseBVars then
        if curC.getAppArgs[0]!.consumeMData.isAppOfArity ``CIL.Safety.Frame.mk 5 then
          unless found.contains curC do found := found.push curC
      match cur with
      | .app fn arg => stack := stack.push fn |>.push arg
      | .mdata _ b | .proj _ _ b => stack := stack.push b
      | .lam _ t b _ | .forallE _ t b _ => stack := stack.push t |>.push b
      | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
      | _ => pure ()
    return found
  if leaves.isEmpty then return
  let env ← getEnv
  let mut foldedFrames : Array Expr := #[]
  let recordSetup (ty : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    let some (_, lhs, rhs) := ty.consumeMData.eq? | return acc
    unless (argumentsOf? lhs `CIL.Safety.enterFrame 3).isSome do return acc
    let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 | return acc
    let some #[_, _, ef, _] := argumentsOf? (← whnfR pair) ``Prod.mk 4 | return acc
    let efC := ef.consumeMData
    if efC.isAppOf ``CIL.Safety.Frame.mk then return acc
    if acc.contains efC then return acc
    return acc.push efC
  for decl in ← getLCtx do
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    foldedFrames ← recordSetup dt foldedFrames
    if let .const structName _ := dt.getAppFn then
      if structName != ``Eq && structName != ``And then
        for fn in findStructFieldsByEqLhsHead env structName `CIL.Safety.enterFrame do
          try
            let proj ← mkProjection decl.toExpr fn
            foldedFrames ← recordSetup (← instantiateMVars (← inferType proj)) foldedFrames
          catch _ => pure ()
  if foldedFrames.isEmpty then return
  let mut rewrites : Array (Expr × Expr × Expr) := #[]
  for leaveApp in leaves do
    let #[expandedFrame, memExpr] := leaveApp.getAppArgs | continue
    let expandedOwned := expandedFrame.consumeMData.getAppArgs[2]!
    for entryFrame in foldedFrames do
      let entryOwned := mkApp (mkConst ``Frame.owned) entryFrame
      if ← withNewMCtxDepth (isDefEq expandedOwned entryOwned) then
        try
          let eqOwnedTy ← mkEq (mkApp (mkConst ``Frame.owned) expandedFrame) entryOwned
          let sameOwned := mkApp2 (mkConst ``id [Level.zero]) eqOwnedTy (← mkEqRefl expandedOwned)
          let eqLeave ← mkAppOptM ``CIL.Safety.leaveFrame_eq_of_owned_eq
            #[some expandedFrame, some entryFrame, some sameOwned, some memExpr]
          let newLeave := mkApp2 (mkConst ``CIL.Safety.leaveFrame) entryFrame memExpr
          rewrites := rewrites.push (leaveApp, newLeave, eqLeave)
          break
        catch _ => pure ()
  if rewrites.isEmpty then return
  if let some (newTarget, eqProof) ← rewriteLeavesCongrDAG target rewrites then
    replaceMainGoal [← goal.replaceTargetEq newTarget eqProof]

open Lean Elab Tactic Meta in
/-- Whether `facts` supplies a step, model, or write equation that can directly handle `stobj`
    without first synthesizing a checked `write` via `cilPrepareOutputStore`. -/
private def hasDirectStobjFact (facts : Array Term) : TacticM Bool :=
  facts.anyM fun fact => suppliedFactSatisfies fact fun type => do
    let some (_, left, _) := type.getForallBody.consumeMData.eq? | return false
    let leftC := left.consumeMData
    if leftC.isAppOf ``CIL.Safety.write || leftC.isAppOf ``CIL.Safety.storeValue ||
        leftC.isAppOf ``CIL.Safety.modelStep then
      return true
    if let some #[_, op, _, _, _, _, _] := argumentsOf? leftC ``CIL.Safety.step 7 then
      let opC := op.consumeMData
      return opC.isAppOf ``CIL.Instruction.stobj || opC.isFVar || opC.isMVar
    return false

open Lean Elab Tactic Meta in
/-- Take one contract-stepping instruction step using pre-normalized `facts`. When
    `inSnapshotMode` is `true`, leaves post-call fact transport to the snapshot walker. When
    `rewritePurePost` is `false`, keeps pure-call outputs and memories unrewritten in the goal
    target for callers using `with`. -/
def cilContractStepNormalized (facts : Array Term) (inSnapshotMode : Bool := false)
    (rewritePurePost : Bool := true) : TacticM Unit := withMainContext do
    -- The lookups read the supplied facts, so they run on the record of those facts.
    let (methodFound, instructionFound, operation) ← withNormalNodes facts <|
      cilFetchedOp ``CIL.Safety.run_next_exists some 4 facts
    let currentFacts := facts ++ (← cilOutputFacts operation)
    let facts := currentFacts
    withNormalNodes currentFacts do
    if callsCallee operation && !(← unlinkedModelSite operation instructionFound facts) then
      let saved ← saveState
      try cilContractApply methodFound instructionFound facts inSnapshotMode rewritePurePost
      catch _ =>
        saved.restore
        try cilContractChild methodFound instructionFound facts
        catch firstErr =>
          saved.restore
          -- Fallback: derive missing `form memory r = .ok r` for stack reference arguments that
          -- are NOT already supplied in `facts`, so calls failing on ghost preconditions do not
          -- pay a redundant `cilContractApply` retry.
          let mut extraForms : Array Term := #[]
          if let some runApp := headRunTerm? (← instantiateMVars (← getMainTarget)) then
            let stackExpr := runApp.getAppArgs[6]!
            let memory := runApp.getAppArgs[7]!
            let lctx ← getLCtx
            let mut suppliedForms : Array Expr := #[]
            for f in facts do
              let fType? : Option Expr ← do
                if f.raw.isIdent then
                  if let some decl := lctx.findFromUserName? f.raw.getId then
                    pure (some (← instantiateMVars decl.type).consumeMData)
                  else pure none
                else
                  let savedF ← saveState
                  try
                    let fExpr ← Term.withoutErrToSorry <| Term.elabTerm f none
                    let ty := (← instantiateMVars (← inferType fExpr)).consumeMData
                    savedF.restore
                    pure (some ty)
                  catch _ => savedF.restore; pure none
              if let some fType := fType? then
                if let some (_, lhs, rhs) := fType.eq? then
                  if let some #[m, r] := argumentsOf? lhs ``CIL.Safety.form 2 then
                    if (← exprMemEq m memory) && (← whnfR rhs).isAppOfArity ``Except.ok 3 then
                      suppliedForms := suppliedForms.push r
            let stackEntries ← try listEntries stackExpr catch _ => pure #[]
            for (_, val) in stackEntries do
              let valW ← whnf val
              let addrOpt? :=
                (argumentsOf? valW ``Value.reference 1).bind (·[0]?) <|>
                (argumentsOf? valW ``Value.readOnlyReference 1).bind (·[0]?)
              let some addrExpr := addrOpt? | continue
              let some #[refExpr] := argumentsOf? (← whnf addrExpr) ``ManagedReference.address 1
                | continue
              let alreadySupplied ← suppliedForms.anyM fun sr =>
                withNewMCtxDepth (isDefEq sr refExpr)
              if alreadySupplied then continue
              let mut hit? : Option Expr := none
              for d in lctx do
                if d.isImplementationDetail then continue
                let some (_, lhs, rhs) := (← instantiateMVars d.type).consumeMData.eq? | continue
                let some #[m, r] := argumentsOf? lhs ``CIL.Safety.form 2 | continue
                if (← exprMemEq m memory) &&
                    (← withNewMCtxDepth (isDefEq r refExpr)) &&
                    (← whnfR rhs).isAppOfArity ``Except.ok 3 then
                  hit? := some d.toExpr; break
              if hit?.isNone then
                hit? ← deriveFormFromContext memory refExpr
              if let some fp := hit? then
                extraForms := extraForms.push (← Term.exprToSyntax fp)
                suppliedForms := suppliedForms.push refExpr
          if extraForms.isEmpty then throw firstErr
          cilContractApply methodFound instructionFound (facts ++ extraForms)
            inSnapshotMode rewritePurePost
      return
    if operation == ``CIL.Instruction.ret then
      let rec stepRet (retFacts : Array Term) : TacticM Unit := do
        evalTactic (← `(tactic| cil_strict cil_refine_by CIL.Safety.run_return_exists
          $methodFound $instructionFound
          (by cil_checked_step_normalized [$[$retFacts:term],*])
          (by cil_checked_side [$[$retFacts:term],*]) ?_))
        -- What is left at a return is the method's postcondition, of the memory the body left
        -- when the frame owns nothing; refold expanded `Frame.mk` back to a folded `enterFrame`
        -- frame and unfold any exposed `MethodContract.post` projections.
        evalTactic (← `(tactic| cil_frame_exit))
        refoldLeaveFrameToEntry
        evalTactic (← `(tactic| cil_unfold_contracts))
        (← getMainGoal).setTag `postcondition
      let savedRet ← saveState
      try
        stepRet facts
      catch firstErr =>
        savedRet.restore
        -- Retry `ret` with `CallResult.post` output equalities and derivable stack reference
        -- `form` facts when the return value is an abstract call output or formed reference.
        let extraRetFacts ← withMainContext do
          let target ← instantiateMVars (← getMainTarget)
          let some runApp := headRunTerm? target | return #[]
          let args := runApp.getAppArgs
          let stackExpr := args[6]!
          let memory := args[7]!
          let mut extra ← callPostOutputEqs stackExpr
          let stackEntries ← try listEntries stackExpr catch _ => pure #[]
          for (_, val) in stackEntries do
            let valW ← whnf val
            let addrOpt? :=
              (argumentsOf? valW ``Value.reference 1).bind (·[0]?) <|>
              (argumentsOf? valW ``Value.readOnlyReference 1).bind (·[0]?)
            let some addrExpr := addrOpt? | continue
            let some #[refExpr] := argumentsOf? (← whnf addrExpr) ``ManagedReference.address 1
              | continue
            if let some fp ← deriveFormFromContext memory refExpr then
              extra := extra.push (← Term.exprToSyntax fp)
          return extra
        if extraRetFacts.isEmpty then throw firstErr
        stepRet (facts ++ extraRetFacts)
      return
    let advance (facts : Array Term) := do
      evalTactic (← `(tactic| (
        cil_strict cil_refine_by CIL.Safety.run_next_exists (post := _)
          $methodFound $instructionFound
          (by cil_checked_step_normalized [$[$facts:term],*]) ?_
        cil_stack_cleanup)))
    let rec advanceWithPostEqFallback (curFacts : Array Term) : TacticM Unit := do
      let savedAdv ← saveState
      try advance curFacts
      catch err =>
        savedAdv.restore
        let (postEqs, formExtra) ← withMainContext do
          let target ← instantiateMVars (← getMainTarget)
          let some runApp := headRunTerm? target | return (#[], #[])
          let args := runApp.getAppArgs
          let postEqs ← callPostOutputEqs args[6]! (abstractStackOnly := true)
          let mut forms : Array Term := #[]
          -- When `ldarg` pushes a reference argument whose `form` is derivable from context
          -- (such as a local home after an intervening `write`), supply that `form` proof.
          if operation == ``CIL.Instruction.ldarg then
            let memory := args[7]!
            let argEntries ← try listEntries args[4]! catch _ => pure #[]
            for (_, val) in argEntries do
              let valW ← whnf val
              let addrOpt? :=
                (argumentsOf? valW ``Value.reference 1).bind (·[0]?) <|>
                (argumentsOf? valW ``Value.readOnlyReference 1).bind (·[0]?)
              let some addrExpr := addrOpt? | continue
              let some #[refExpr] := argumentsOf? (← whnf addrExpr) ``ManagedReference.address 1
                | continue
              if let some fp ← deriveFormFromContext memory refExpr then
                forms := forms.push (← Term.exprToSyntax fp)
          return (postEqs, forms)
        if !postEqs.isEmpty then
          let savedRw ← saveState
          try
            if ← rewriteGoalWithPostEqs postEqs then
              advance (curFacts ++ formExtra)
              return
          catch _ => pure ()
          savedRw.restore
        let extra := postEqs ++ formExtra
        if extra.isEmpty then throw err
        advance (curFacts ++ extra)
    unless [``CIL.Instruction.stind, ``CIL.Instruction.stobj, ``CIL.Instruction.stfld,
        ``CIL.Instruction.initobj, ``CIL.Instruction.ldflda, ``CIL.Instruction.ldobj,
        ``CIL.Instruction.ldind, ``CIL.Instruction.ldfld,
        ``CIL.Instruction.ldsflda, ``CIL.Instruction.ldarga, ``CIL.Instruction.ldloca,
        ``CIL.Instruction.call].contains operation do
      advanceWithPostEqFallback facts
      return
    let saved ← saveState
    let prepareBeforeAdvance ← do
      if [``CIL.Instruction.ldobj, ``CIL.Instruction.ldind,
          ``CIL.Instruction.ldfld].contains operation then
        pure false
      else if operation == ``CIL.Instruction.stobj && !(← hasDirectStobjFact facts) then
        pure true
      else
        cilOnlyInputFacts operation facts
    if prepareBeforeAdvance then
      try
        let prepared ← cilPrepareOutputStore instructionFound operation facts
        if prepared.size != facts.size then
          advance prepared
          return
      catch _ => saved.restore
    try advance facts
    catch error =>
      saved.restore
      let prepared ← cilPrepareOutputStore instructionFound operation facts
      if prepared.size != facts.size then
        advanceWithPostEqFallback prepared
      else
        let (postEqs, formedExtra) ← withMainContext do
          let target ← instantiateMVars (← getMainTarget)
          let some runApp := headRunTerm? target | return (#[], #[])
          let args := runApp.getAppArgs
          let postEqs ← callPostOutputEqs args[6]! (abstractStackOnly := true)
          let wantWf := operation != ``CIL.Instruction.ldloca &&
            operation != ``CIL.Instruction.ldarga && (← factsMentionWellFormed facts)
          let formedExtra ← if wantWf then
              match ← currentWellFormedTerm? args[7]! with
              | some wf => pure #[wf]
              | none => pure #[]
            else pure #[]
          return (postEqs, formedExtra)
        if !postEqs.isEmpty then
          let savedRw ← saveState
          try
            if ← rewriteGoalWithPostEqs postEqs then
              advance (facts ++ formedExtra)
              return
          catch _ => pure ()
          savedRw.restore
        let extra := postEqs ++ formedExtra
        if extra.isEmpty then throw error
        advance (facts ++ extra)

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_contract_step [$facts:term,*]) => do
    let prepared ← prepareStepFacts facts.getElems
    cilContractStepNormalized prepared
  | `(tactic| cil_contract_step_normalized [$facts:term,*]) =>
    cilContractStepNormalized facts.getElems

/-- Contract stepping executes runtime models in the caller and composes managed calls with
    contracts or child invocations. Unmatched calls and unproved conditions remain goals. -/
syntax "cil_contract_steps" "[" term,* "]" : tactic
/-- As `cil_contract_steps`, naming the first call it composes: its final memory, typed output
    and `CallResult` take the three names given. Fails when it composes no call. -/
syntax "cil_contract_steps" "[" term,* "]" " with " ident ident ident : tactic
/-- As `cil_contract_steps`, but stop silently after at most `count` steps. -/
syntax "cil_contract_steps" num "[" term,* "]" : tactic
/-- Stop once `continuation` closes the goal or a `RunCut` leaves its invariant. -/
syntax "cil_contract_steps" "[" term,* "]" " until " term : tactic

open Lean Elab Tactic Meta in
/-- In each goal, give the earliest `CallResult` hypothesis not among `before`, and the final
    memory and output it states when they are variables, the names `called`, `output` and
    `call`; whether any goal had one. -/
def cilNameCall (before : Array FVarId) (called output call : Name) : TacticM Bool := do
  let mut found := false
  let mut goals := #[]
  for goal in ← getGoals do
    let renamed ← goal.withContext do
      for declaration in ← getLCtx do
        if declaration.isImplementationDetail || isWalkTailAlias declaration ||
            before.contains declaration.fvarId then
          continue
        let stated := (← instantiateMVars declaration.type).consumeMData
        unless stated.isAppOf ``CIL.Safety.CallResult do continue
        let arguments := stated.getAppArgs
        let mut current := goal
        if let some (.fvar final) := arguments[arguments.size - 2]? then
          if !before.contains final then
            current ← current.rename final called
        if let some (.fvar result) := arguments.back? then
          if !before.contains result then
            current ← current.rename result output
        return some (← current.rename declaration.fvarId call)
      return none
    found := found || renamed.isSome
    goals := goals.push (renamed.getD goal)
  setGoals goals.toList
  return found

open Lean Elab Tactic in
/-- Beta-reduces the head of the main goal, as an applied invariant leaves it. -/
elab "cil_head_beta" : tactic => do (← getMainGoal).headBetaType

open Lean Elab Tactic in
/-- Cache a continuation and adapt an existing WP proof once, retaining contextual elaboration.
    A `RunCut` continuation is applied at its program counter and leaves its invariant, through
    `RunCut.wp` on the `WP` goal a walk steps and `RunCut.apply` on an existential one. -/
def cilContractContinuation (continuation : Term) : TacticM (Term × TSyntax `tactic) :=
  withMainContext do
  let saved ← saveState
  try
    let shape := match continuation with
      | `(term| ($inner:term)) => inner.raw
      | _ => continuation.raw
    unless shape.isIdent || shape.isOfKind ``Lean.Parser.Term.app do
      throwError "The continuation requires its reached goal"
    let proof ← Term.withoutErrToSorry <| Term.withSynthesize <|
      Term.elabTerm continuation none
    let proof ← instantiateMVars proof
    if proof.hasMVar then throwError "The continuation requires its reached goal"
    let direct ← Term.exprToSyntax proof
    let type ← Meta.inferType proof
    if (← Meta.whnfUntil type ``RunCut).isSome then
      return (direct, ← `(tactic| (first
        | (refine CIL.Safety.RunCut.wp $direct _ _ ?_; cil_head_beta)
        | (refine CIL.Safety.RunCut.apply $direct _ _ ?_; cil_head_beta))))
    let suffix ← if (← Meta.whnfUntil type ``WP).isSome then
      let adapted ← Term.withoutErrToSorry <| Term.withSynthesize <|
        Term.elabTerm (← `(term| CIL.Safety.WP.adequate.mp $direct)) none
      Term.exprToSyntax adapted
    else pure direct
    pure (direct, ← `(tactic| exact $suffix))
  catch _ =>
    -- Contextual terms still receive each reached goal as their expected type.
    saved.restore
    pure (continuation, ← `(tactic| first
      | exact $continuation | exact CIL.Safety.WP.adequate.mp $continuation
      | (refine CIL.Safety.RunCut.wp $continuation _ _ ?_; cil_head_beta)
      | (refine CIL.Safety.RunCut.apply $continuation _ _ ?_; cil_head_beta)))

open Lean Elab Tactic Meta in
/-- Build an informative error message when `cil_contract_steps ... with` finishes without
    composing a contract call, naming the stopped pc and fetched opcode when available. -/
def cilNoCallDiagnostic : TacticM MessageData := do
  let goals ← getGoals
  let some goal := goals.head?
    | return m!"cil_contract_steps composed no call to name \
        (goal closed without calling a contract)"
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    if let some runApp := target.find? (·.isAppOfArity ``CIL.Safety.run 8) then
      let args := runApp.getAppArgs
      let program := args[0]!
      let methodIdx := args[2]!
      let pcExpr := args[3]!
      let stackExpr := args[6]!
      let memory := args[7]!
      let pcMsg : MessageData := match ← (Meta.evalNat pcExpr).run with
        | some pc => m!"{pc}"
        | none => m!"{pcExpr}"
      let op? : Option Expr ← try
          let lookup ← mkAppM ``GetElem?.getElem? #[program, methodIdx]
          let body? : Option Expr ← match argumentsOf? (← whnf lookup) ``Option.some 2 with
            | some #[_, b] => pure (some b)
            | _ => do
              let mut foundBody : Option Expr := none
              for d in ← getLCtx do
                if d.isImplementationDetail then continue
                if let some (_, l, r) := (← instantiateMVars d.type).consumeMData.eq? then
                  if (← withNewMCtxDepth (isDefEq l lookup)) then
                    if let some #[_, b] := argumentsOf? (← whnfR r) ``Option.some 2 then
                      foundBody := some b; break
              pure foundBody
          let some body := body? | pure none
          let code ← mkAppM ``CIL.Method.code #[body]
          let instr ← mkAppM ``GetElem?.getElem? #[code, pcExpr]
          match argumentsOf? (← whnf instr) ``Option.some 2 with
          | some #[_, op] => pure (some op)
          | _ => do
            let mut foundOp : Option Expr := none
            for d in ← getLCtx do
              if d.isImplementationDetail then continue
              if let some (_, l, r) := (← instantiateMVars d.type).consumeMData.eq? then
                if (← withNewMCtxDepth (isDefEq l instr)) then
                  if let some #[_, op] := argumentsOf? (← whnfR r) ``Option.some 2 then
                    foundOp := some op; break
            pure foundOp
        catch _ => pure none
      let mut hints : Array MessageData := #[]
      if let some op := op? then
        let opName := op.getAppFn.constName?.getD .anonymous
        if callsCallee opName then
          let stackEntries ← try listEntries stackExpr catch _ => pure #[]
          for (_, val) in stackEntries do
            let valW ← whnf val
            let addrOpt? :=
              (argumentsOf? valW ``Value.reference 1).bind (·[0]?) <|>
              (argumentsOf? valW ``Value.readOnlyReference 1).bind (·[0]?)
            let some addrExpr := addrOpt? | continue
            let some #[refExpr] := argumentsOf? (← whnf addrExpr) ``ManagedReference.address 1
              | continue
            let hasForm ← (← getLCtx).anyM fun d => do
              if d.isImplementationDetail then return false
              let some (_, lhs, rhs) := (← instantiateMVars d.type).consumeMData.eq? | return false
              let some #[m, r] := argumentsOf? lhs ``CIL.Safety.form 2 | return false
              return (← exprMemEq m memory) &&
                (← withNewMCtxDepth (isDefEq r refExpr)) &&
                (← whnfR rhs).isAppOfArity ``Except.ok 3
            if !hasForm then
              if (← deriveFormFromContext memory refExpr).isNone then
                hints := hints.push m!"missing `form {memory} {refExpr} = .ok {refExpr}`"
          if hints.isEmpty then
            hints := hints.push
              m!"verify the callee's link, contract, and precondition facts are in scope"
      let opPart := match op? with
        | some op => m!" ({op})"
        | none => m!""
      let hintPart := if hints.isEmpty then m!""
        else m!"; {MessageData.joinSep hints.toList "; "}"
      return m!"cil_contract_steps composed no call to name; \
        stopped at pc {pcMsg}{opPart}{hintPart}"
    let tag ← goal.getTag
    let tagMsg := if tag.isAnonymous then m!"" else m!" ({tag})"
    return m!"cil_contract_steps composed no call to name; stopped at non-run goal{tagMsg}"

open Lean Elab Tactic Meta in
/-- Re-run `prepareStepFacts` after `cil_contract_prepare` only when `cil_contract_prepare`
    introduced a new `WritableHomes` hypothesis (i.e. entered a mixed allocating frame). -/
private def reprepareAfterMixedEntry (initialNumIndices : Nat) (facts prepared : Array Term) :
    TacticM (Array Term) := withMainContext do
  let lctx ← getLCtx
  if lctx.numIndices ≤ initialNumIndices then return prepared
  let mut sawHomes := false
  for decl in lctx do
    if decl.index ≥ initialNumIndices && !decl.isImplementationDetail then
      let type := (← instantiateMVars decl.type).consumeMData
      if type.isAppOfArity ``WritableHomes 4 then
        sawHomes := true
        break
      if type.isAppOfArity ``MemoryBelow 3 then
        let env ← getEnv
        for evidence in lctx do
          let head := evidence.type.consumeMData.getAppFn
          if head.isConstOf `CIL.Safety.ValidCall ||
              (head.isConst && (findStructFieldByHead? env head.constName!
                `CIL.Safety.ValidCall).isSome) then
            sawHomes := true
            break
  if sawHomes then prepareStepFacts facts else return prepared

open Lean Elab Tactic Meta in
/-- Extract the active `run` or `invoke` memory from a goal target, if present. -/
def goalExecMemory? (target : Expr) : Option Expr :=
  if let some runApp := headRunTerm? target then
    runApp.getAppArgs[7]?
  else if let some invApp := target.find? (·.isAppOfArity ``CIL.Safety.invoke 5) then
    invApp.getAppArgs[4]?
  else none

open Lean in
/-- Positive postcondition clauses collected in a single DAG-memoized pass over `target`:
    `leaveFrame` terms, `Confined` obligations, `read` obligations, and `MethodContract.Returns`
    pairs, skipping implication premises, negations, and binder/let types and values. -/
private structure PositivePostClauses where
  leaves : Array Expr := #[]
  confineds : Array (Expr × Expr × Expr) := #[]
  reads : Array (Expr × Expr × Expr × Expr) := #[]
  returns : Array (Expr × Expr) := #[]

open Lean Meta in
/-- Scan `target` once in O(|DAG|) time to collect positive `leaveFrame`, `Confined`, `read`,
    and `MethodContract.Returns` clauses. -/
private partial def collectPositivePostClausesGo :
    List Expr → Std.HashSet Expr → PositivePostClauses → PositivePostClauses
  | [], _, acc => acc
  | next :: rest, seen, acc =>
    let e := next.consumeMData.headBeta
    if seen.contains e then collectPositivePostClausesGo rest seen acc
    else
      let seen := seen.insert e
      if e.isAppOfArity ``Not 1 then collectPositivePostClausesGo rest seen acc
      else if e.isAppOfArity ``CIL.Safety.leaveFrame 2 && !e.hasLooseBVars then
        collectPositivePostClausesGo rest seen { acc with leaves := acc.leaves.push e }
      else
        let acc :=
          if let some #[fp, callerExpr, afterExpr] :=
              argumentsOf? e ``CIL.Safety.Confined 3 then
            if !fp.hasLooseBVars && !callerExpr.hasLooseBVars && !afterExpr.hasLooseBVars then
              { acc with confineds := acc.confineds.push (fp, callerExpr, afterExpr) }
            else acc
          else if let some #[rMem, rRef, rWidth, rAlign] :=
              argumentsOf? e ``CIL.Safety.read 4 then
            if !rMem.hasLooseBVars && !rRef.hasLooseBVars && !rWidth.hasLooseBVars &&
                !rAlign.hasLooseBVars then
              { acc with reads := acc.reads.push (rMem, rRef, rWidth, rAlign) }
            else acc
          else if let some #[_, _, _, _, initMem, finalMem, _] :=
              argumentsOf? e ``CIL.Safety.MethodContract.Returns 7 then
            if !initMem.hasLooseBVars && !finalMem.hasLooseBVars then
              { acc with returns := acc.returns.push (initMem, finalMem) }
            else acc
          else acc
        let nextRest := match e with
          | .app fn arg => fn :: arg :: rest
          | .lam _ _ b _ | .forallE _ _ b _ | .letE _ _ _ b _ | .proj _ _ b => b :: rest
          | _ => rest
        collectPositivePostClausesGo nextRest seen acc

open Lean Meta in
/-- Scan `target` once in O(|DAG|) time to collect positive `leaveFrame`, `Confined`, `read`,
    and `MethodContract.Returns` clauses. -/
private def collectPositivePostClauses (target : Expr) : PositivePostClauses :=
  collectPositivePostClausesGo [target] {} {}

open Lean Meta in
/-- Compare two `Memory` terms (typically `leaveFrame frame mem`) quickly, rejecting distinct
    inner memories before checking frame definitional equality. -/
private def leaveExprMatches (a b : Expr) : MetaM Bool := do
  let aC := a.consumeMData
  let bC := b.consumeMData
  if aC == bC then return true
  if let (some #[f1, m1], some #[f2, m2]) :=
      (argumentsOf? aC ``CIL.Safety.leaveFrame 2,
       argumentsOf? bC ``CIL.Safety.leaveFrame 2) then
    unless ← exprMemEq m1 m2 do return false
    if f1 == f2 then return true
    if ← withReducible (withNewMCtxDepth (isDefEq f1 f2)) then return true
    return ← withNewMCtxDepth (isDefEq f1 f2)
  exprMemEq aC bC

open Lean Meta in
/-- Filter pre-collected positive `Confined` clauses to those matching `postMem`, reducing their
    contract footprints lazily. -/
private def positiveConfinedFor (clauses : PositivePostClauses) (postMem : Expr) :
    MetaM (Array (Expr × Expr × Bool)) := do
  let mut acc : Array (Expr × Expr × Bool) := #[]
  for (fp, callerExpr, afterExpr) in clauses.confineds do
    if ← leaveExprMatches afterExpr postMem then
      let fpR ← reduceContractFootprint fp
      let isNil := fpR.isAppOf ``List.nil
      acc := acc.push (callerExpr, fpR, isNil)
  return acc

open Lean Meta in
/-- Filter pre-collected positive `read` clauses to those matching `postMem`. -/
private def positiveReadsFor (clauses : PositivePostClauses) (postMem : Expr) :
    MetaM (Array (Expr × Expr × Expr)) := do
  let mut acc : Array (Expr × Expr × Expr) := #[]
  for (rMem, rRef, rWidth, rAlign) in clauses.reads do
    if ← leaveExprMatches rMem postMem then
      acc := acc.push (rRef, rWidth, rAlign)
  return acc

open Lean Elab Tactic Meta in
/-- Prove `∃ outer ∈ targetFp, Within (ref, widthExpr) outer` for a concrete closed footprint
    `targetFp` with pre-unpacked `(outerPair, outerRef, outerWidth)` entries, preferring fast
    kernel witnesses (`Within.of_prefix` / `Within.of_offset`) over tactic elaboration. -/
private def proveEntryWithinFootprint (ref widthExpr targetFp : Expr)
    (fpEntries : Array (Expr × Expr × Expr)) : TacticM (Option Expr) := do
  if fpEntries.isEmpty then return none
  let entryTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
    (mkConst ``Reference) (mkConst ``Nat)
  let innerPair ← mkAppM ``Prod.mk #[ref, widthExpr]
  let some lenNat ← getNatValue? (← whnf widthExpr) | return none
  for idx in [:fpEntries.size] do
    let (outerPair, outerRef, outerWidth) := fpEntries[idx]!
    let some (deltaExpr, isExactRef) ← matchViewOffset outerRef ref | continue
    let deltaNat? ← getNatValue? (← whnf deltaExpr)
    let totalNat? ← getNatValue? (← whnf outerWidth)
    if let (some deltaNat, some totalNat) := (deltaNat?, totalNat?) then
      unless deltaNat + lenNat ≤ totalNat do continue
    let withinTy := mkApp2 (mkConst ``CIL.Safety.Within) innerPair outerPair
    let mut withinPrf? : Option Expr := none
    let savedW ← saveState
    if let (some deltaNat, some totalNat) := (deltaNat?, totalNat?) then
      try
        if isExactRef then
          let leTy ← mkAppM ``LE.le #[mkNatLit lenNat, mkNatLit totalNat]
          let lePrf ← mkDecideProof leTy
          let raw ← mkAppOptM ``CIL.Safety.Within.of_prefix
            #[some outerRef, some (mkNatLit lenNat), some (mkNatLit totalNat), some lePrf]
          if ← withNewMCtxDepth (isDefEq (← inferType raw) withinTy) then
            withinPrf? := some (mkApp2 (mkConst ``id [Level.zero]) withinTy raw)
        else
          let offRef := mkApp2 (mkConst ``Reference.mk)
            (mkApp (mkConst ``Reference.allocation) outerRef)
            (← mkAppM ``HAdd.hAdd #[mkApp (mkConst ``Reference.offset) outerRef, mkNatLit deltaNat])
          if ← withReducible (withNewMCtxDepth (isDefEq ref offRef)) then
            let sumExpr ← mkAppM ``HAdd.hAdd #[mkNatLit deltaNat, mkNatLit lenNat]
            let leTy ← mkAppM ``LE.le #[sumExpr, mkNatLit totalNat]
            let lePrf ← mkDecideProof leTy
            let raw ← mkAppOptM ``CIL.Safety.Within.of_offset
              #[some outerRef, some (mkNatLit deltaNat), some (mkNatLit lenNat),
                some (mkNatLit totalNat), some lePrf]
            if ← withNewMCtxDepth (isDefEq (← inferType raw) withinTy) then
              withinPrf? := some (mkApp2 (mkConst ``id [Level.zero]) withinTy raw)
      catch _ => pure ()
    if withinPrf?.isNone then
      savedW.restore
      let savedO ← saveState
      try
        let prf ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
          (← `(by unfold CIL.Safety.Within; dsimp only; exact ⟨rfl, by omega, by omega⟩))
          (some withinTy)
        let prf ← instantiateMVars prf
        unless prf.hasMVar do withinPrf? := some prf
      catch _ => pure ()
      if withinPrf?.isNone then savedO.restore
    let some withinPrf := withinPrf? | continue
    let some memPrf ← mkListMemProof entryTy targetFp idx | continue
    let memProp ← mkAppM ``Membership.mem #[targetFp, outerPair]
    let pred := Expr.lam `outer entryTy
      (mkApp2 (mkConst ``And)
        (mkApp5 (mkConst ``Membership.mem [Level.zero, Level.zero])
          entryTy (mkApp (mkConst ``List [Level.zero]) entryTy)
          (mkApp (mkConst ``List.instMembership [Level.zero]) entryTy) targetFp (mkBVar 0))
        (mkApp2 (mkConst ``CIL.Safety.Within) innerPair (mkBVar 0))) .default
    let body := mkApp4 (mkConst ``And.intro) memProp withinTy memPrf withinPrf
    let exIntro := mkConst ``Exists.intro [Level.succ Level.zero]
    return some (mkApp4 exIntro entryTy pred outerPair body)
  return none

open Lean Elab Tactic Meta in
/-- Derive a direct, transported, or interval-tiled `read leaveFinalMem outRef outWidth outAlign`
    proof from `ctx` without unfolding `numberBytes` payloads. -/
private partial def proveReadAtFinal (ctx : PreconditionMemCtx)
    (leaveFinalMem outRef outWidth outAlign : Expr) (fuel : Nat) : TacticM (Option Expr) := do
  let alignNat? ← getNatValue? (← whnf outAlign)
  let widthNat? ← getNatValue? (← whnf outWidth)
  let refMatches (a b : Expr) : MetaM Bool := do
    if a == b then return true
    if ← withReducible (withNewMCtxDepth (isDefEq a b)) then return true
    withNewMCtxDepth (isDefEq a b)
  let natMatches (a b : Expr) : MetaM Bool := do
    if a == b then return true
    if ← withReducible (withNewMCtxDepth (isDefEq a b)) then return true
    match ← getNatValue? (← whnf a), ← getNatValue? (← whnf b) with
    | some x, some y => return x == y
    | _, _ => withNewMCtxDepth (isDefEq a b)
  let normalizeReadHead (prf : Expr) : MetaM Expr := do
    let ty := (← instantiateMVars (← inferType prf)).consumeMData
    if let some (_, _, rhs) := ty.eq? then
      let cleanLhs := mkApp4 (mkConst ``CIL.Safety.read) leaveFinalMem outRef outWidth outAlign
      let cleanTy ← mkEq cleanLhs rhs
      return mkApp2 (mkConst ``id [Level.zero]) cleanTy prf
    return prf
  -- R1. Direct `read leaveFinalMem outRef outWidth outAlign = .ok _` in `ctx.hyps`.
  for (proof, dt) in ctx.hyps do
    if let some (_, lhs, rhs) := dt.eq? then
      if let some #[rMem, rRef, rWidth, rAlign] := argumentsOf? lhs ``CIL.Safety.read 4 then
        if (← exprMemEq rMem leaveFinalMem) && (← refMatches rRef outRef) &&
            (← natMatches rWidth outWidth) && (← natMatches rAlign outAlign) &&
            (← whnfR rhs).isAppOfArity ``Except.ok 3 then
          return some (← normalizeReadHead proof)
  -- R2. Direct `write_readback_of_len` on a write producing `leaveFinalMem`.
  for (_, dstMem, wRef, wBytes, wProof) in ctx.writeEdges do
    if (← exprMemEq dstMem leaveFinalMem) && (← refMatches wRef outRef) then
      if let some (_, wLhs, _) :=
          (← instantiateMVars (← inferType wProof)).consumeMData.eq? then
        if let some #[_, _, _, wAlign] := argumentsOf? wLhs ``CIL.Safety.write 4 then
          if ← natMatches wAlign outAlign then
            if let some lenPrf ← proveBytesLengthEq wBytes outWidth then
              try
                let rb ← mkAppM ``CIL.Safety.write_readback_of_len #[wProof, lenPrf]
                return some (← normalizeReadHead rb)
              catch _ => pure ()
  -- R3. Earlier `read` or `write_readback_of_len` transported to `leaveFinalMem`.
  if alignNat? == some 1 then
    for (proof, dt) in ctx.hyps do
      if let some (_, lhs, rhs) := dt.eq? then
        if let some #[rMem, rRef, rWidth, rAlign] := argumentsOf? lhs ``CIL.Safety.read 4 then
          if !(← exprMemEq rMem leaveFinalMem) && (← refMatches rRef outRef) &&
              (← natMatches rWidth outWidth) && (← natMatches rAlign outAlign) &&
              (← whnfR rhs).isAppOfArity ``Except.ok 3 then
            if let some carried ← transportRead ctx proof rMem rRef rWidth leaveFinalMem then
              return some (← normalizeReadHead carried)
    for (_, dstMem, wRef, wBytes, wProof) in ctx.writeEdges do
      if !(← exprMemEq dstMem leaveFinalMem) && (← refMatches wRef outRef) then
        if let some lenPrf ← proveBytesLengthEq wBytes outWidth then
          try
            let rb ← mkAppM ``CIL.Safety.write_readback_of_len #[wProof, lenPrf]
            if let some carried ← transportRead ctx rb dstMem wRef outWidth leaveFinalMem then
              return some (← normalizeReadHead carried)
          catch _ => pure ()
  -- R4. Interval tiling (`read_append_of_wellFormed` + optional `read_slice_bytes_zero`).
  if fuel > 0 && alignNat? == some 1 then
    if let (some totalW, some formedFinal) := (widthNat?, ← ctx.findFormed? leaveFinalMem) then
      let mut splitCands : Array (Nat × Nat) := #[]
      let recordSplit (rRef rWidth : Expr) (arr : Array (Nat × Nat)) :
          MetaM (Array (Nat × Nat)) := do
        let some (deltaE, isExact) ← matchViewOffset outRef rRef | return arr
        if isExact then return arr
        let some deltaN ← getNatValue? (← whnf deltaE) | return arr
        let some wN ← getNatValue? (← whnf rWidth) | return arr
        if 0 < deltaN && 0 < wN && deltaN + wN == totalW && !arr.contains (deltaN, wN) then
          return arr.push (deltaN, wN)
        return arr
      for (_, _, wRef, wBytes, _) in ctx.writeEdges do
        if let some (wLenE, _) ← proveBytesLength wBytes then
          splitCands ← recordSplit wRef wLenE splitCands
      for (_, dt) in ctx.hyps do
        if let some (_, lhs, rhs) := dt.eq? then
          if let some #[_, rRef, rWidth, _] := argumentsOf? lhs ``CIL.Safety.read 4 then
            if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
              splitCands ← recordSplit rRef rWidth splitCands
      for (leftW, rightW) in splitCands do
        let highRef := mkApp2 (mkConst ``Reference.mk)
          (mkApp (mkConst ``Reference.allocation) outRef)
          (← mkAppM ``HAdd.hAdd #[mkApp (mkConst ``Reference.offset) outRef, mkNatLit leftW])
        let some highRead ←
            proveReadAtFinal ctx leaveFinalMem highRef (mkNatLit rightW) outAlign (fuel - 1)
          | continue
        let mut lowRead? ←
          proveReadAtFinal ctx leaveFinalMem outRef (mkNatLit leftW) outAlign (fuel - 1)
        -- Fallback for upper-half repair after an earlier wider write/call: slice the earlier
        -- prefix via `read_slice_bytes_zero` and transport it to `leaveFinalMem`.
        if lowRead?.isNone then
          for (proof, dt) in ctx.hyps do
            if let some (_, lhs, rhs) := dt.eq? then
              if let some #[rMem, rRef, rWidth, _] := argumentsOf? lhs ``CIL.Safety.read 4 then
                if (← refMatches rRef outRef) && (← whnfR rhs).isAppOfArity ``Except.ok 3 then
                  if let some rwN ← getNatValue? (← whnf rWidth) then
                    if leftW < rwN then
                      if let some fMem ← ctx.findFormed? rMem then
                        try
                          let posP ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit leftW])
                          let leP ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit leftW, mkNatLit rwN])
                          let sliced ← mkAppM ``CIL.Safety.read_slice_bytes_zero
                            #[fMem, proof, mkNatLit leftW, posP, leP]
                          if let some carried ← transportRead ctx sliced rMem outRef
                              (mkNatLit leftW) leaveFinalMem then
                            lowRead? := some carried
                            break
                        catch _ => pure ()
        if let some lowRead := lowRead? then
          try
            let combined ← mkAppM ``CIL.Safety.read_append_of_wellFormed
              #[formedFinal, lowRead, highRead]
            let combTy := (← instantiateMVars (← inferType combined)).consumeMData
            if let some (_, _, cRhs) := combTy.eq? then
              let cleanLhs := mkApp4 (mkConst ``CIL.Safety.read)
                leaveFinalMem outRef outWidth outAlign
              let cleanTy ← mkEq cleanLhs cRhs
              return some (mkApp2 (mkConst ``id [Level.zero]) cleanTy combined)
            return some combined
          catch _ => pure ()
  return none

open Lean Elab Tactic Meta in
/-- Expose stable, accessible aliases on each remaining goal after a walk: `lastCall`,
    `walkBelow`, `lastCallBelow`, `walkHomes`, `lastCallHomes`, `lastCallGrown`, `lastCallPost`,
    `lastLocalMemory`, `lastLocalWrite`, and (on postcondition goals with `leaveFrame`)
    `frameLeaveBelow`, `frameReadback`, and `frameConfined`. `Prop` aliases are introduced as
    tagged `have` hypotheses so `generalize ... at *` never reverts proof terms, while
    `lastLocalMemory` stays a `let` alias. Also transports registered `@[cil_input_below]` terms
    in the goal target back to caller memory, and closes a postcondition goal directly when it
    equals the derived `frameConfined` proposition. Never shadows user bindings. -/
def exposeWalkTailNames (initialNumIndices : Nat) (initialMem? endMem? : Option Expr) :
    TacticM Unit := do
  let env ← getEnv
  let mut updatedGoals : Array MVarId := #[]
  for goal in ← getGoals do
    if ← goal.isAssigned then continue
    let nextGoal? ← goal.withContext do
      let lctx ← getLCtx
      -- Filter cross-goal memory expressions so an open precondition or sibling branch never
      -- queries an out-of-scope free variable from another goal's local context.
      let inGoalCtx (e : Expr) : Bool := (collectFVars {} e).fvarIds.all lctx.contains
      let initialMem? := initialMem?.filter inGoalCtx
      let endMem? := endMem?.filter inGoalCtx
      let mut curGoal := goal
      let mut target ← instantiateMVars (← curGoal.getType)
      -- Transport registered `@[cil_input_below]` subterms in the remaining goal target back to
      -- caller memory (O(|DAG|) no-op when none reference a post-entry transition target).
      if let some (newTarget, eqProof) ← transportAllInputsExpr target then
        curGoal ← curGoal.replaceTargetEq newTarget eqProof
        target := newTarget
      let prevAliasedCallIdx? : Option Nat :=
        match lctx.findFromUserName? `lastCall with
        | some d => if isWalkTailAlias d then walkTailCallIdx? d else none
        | none => none
      let isPostTarget := (headRunTerm? target).isNone && !activeInvokeGoal target
      let rec hasAbstractPred : Nat → Expr → Bool
        | 0, _ => false
        | fuel + 1, e =>
          let c := e.consumeMData
          if let some #[l, r] := argumentsOf? c ``And 2 then
            hasAbstractPred fuel l || hasAbstractPred fuel r
          else c.getAppFn.isFVar
      let postHasAbstract := isPostTarget && hasAbstractPred 16 target
      let postClauses : PositivePostClauses :=
        if isPostTarget then collectPositivePostClauses target else {}
      let positiveLeaves := postClauses.leaves
      let hasPostClauses := !positiveLeaves.isEmpty || !postClauses.confineds.isEmpty ||
        !postClauses.reads.isEmpty || !postClauses.returns.isEmpty
      let hasNewerCall := lctx.any fun d =>
        !d.isImplementationDetail && !isWalkTailAlias d &&
          d.type.consumeMData.isAppOf ``CIL.Safety.CallResult &&
          match prevAliasedCallIdx? with
          | some prevIdx => d.index > prevIdx
          | none => true
      if lctx.numIndices ≤ initialNumIndices && !hasNewerCall &&
          !hasPostClauses && !postHasAbstract then
        return some curGoal
      -- Single pass over `lctx` collecting `CallResult`, `MemoryBelow`, `EntryMemory`/
      -- `enterFrame` edges, `CompleteWritableHomes`, `ConstructStorage`, and `localWrite`.
      let mut newestWalkCall? : Option (LocalDecl × Expr) := none
      let mut newestAnyCall? : Option (LocalDecl × Expr) := none
      let mut newestLocalWrite? : Option (LocalDecl × Expr) := none
      let mut walkHadBelow := false
      let mut newestBelowInfo? : Option (Nat × Expr) := none
      let mut memBelows : Array (LocalDecl × Expr × Expr × Expr) := #[]
      let mut callerMems : Array Expr := #[]
      let mut entryKepts : Array (Expr × Expr × Expr × Expr) := #[]
      let mut completeHomes : Array (Expr × Expr × Expr) := #[]
      let recordEntryBelow (src dst kept : Expr)
          (keptArr : Array (Expr × Expr × Expr × Expr)) :
          Array (Expr × Expr × Expr × Expr) :=
        let keptTy := mkApp3 (mkConst ``MemoryBelow)
          (mkApp (mkConst ``Memory.nextIdentity) src) src dst
        keptArr.push (src, dst, keptTy, kept)
      for decl in lctx do
        if decl.isImplementationDetail || isWalkTailAlias decl then continue
        let dt := (← instantiateMVars decl.type).consumeMData
        if dt.isAppOf ``CIL.Safety.CallResult then
          newestAnyCall? := some (decl, dt)
          if decl.index ≥ initialNumIndices then
            newestWalkCall? := some (decl, dt)
        if let some #[w, src, dst] := argumentsOf? dt ``MemoryBelow 3 then
          memBelows := memBelows.push (decl, w, src, dst)
          if decl.index ≥ initialNumIndices then
            walkHadBelow := true
            newestBelowInfo? := some (decl.index, dst)
        else if let some #[src, dst] := argumentsOf? dt `CIL.Safety.EntryMemory 2 then
          callerMems := callerMems.push src
          if env.contains `CIL.Safety.EntryMemory.kept then
            let kept := mkApp3 (mkConst `CIL.Safety.EntryMemory.kept) src dst decl.toExpr
            entryKepts := recordEntryBelow src dst kept entryKepts
        else if let some #[hMem, _, _, _] :=
            argumentsOf? dt `CIL.Safety.CompleteWritableHomes 4 then
          completeHomes := completeHomes.push (hMem, dt, decl.toExpr)
        else if let some (_, lhs, rhs) := dt.eq? then
          if let some #[body, args, src] := argumentsOf? lhs `CIL.Safety.enterFrame 3 then
            callerMems := callerMems.push src
            if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
              if let some #[_, _, frame, dst] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
                if env.contains `CIL.Safety.enterFrame_preserves_caller_memory then
                  let kept := mkApp6 (mkConst `CIL.Safety.enterFrame_preserves_caller_memory)
                    body args src dst frame decl.toExpr
                  entryKepts := recordEntryBelow src dst kept entryKepts
          else if decl.index ≥ initialNumIndices &&
              (decl.userName == `localWrite ||
               decl.userName.toString.startsWith "localWrite_") then
            if let some #[_, _, _, _] := argumentsOf? lhs ``CIL.Safety.write 4 then
              let okArgs? ← match argumentsOf? rhs.consumeMData ``Except.ok 3 with
                | some a => pure (some a)
                | none => pure (argumentsOf? (← whnfR rhs) ``Except.ok 3)
              if let some #[_, _, wDst] := okArgs? then
                newestLocalWrite? := some (decl, wDst)
        else if let .const structName levels := dt.getAppFn then
          if structName.getRoot != `CIL && structName != ``Eq && structName != ``And then
            if let some fn := findStructFieldByHead? env structName `CIL.Safety.EntryMemory then
              try
                let proj ← mkProjection decl.toExpr fn
                let pt := (← instantiateMVars (← inferType proj)).consumeMData
                if let some #[src, dst] := argumentsOf? pt `CIL.Safety.EntryMemory 2 then
                  callerMems := callerMems.push src
                  if env.contains `CIL.Safety.EntryMemory.kept then
                    let kept := mkApp3 (mkConst `CIL.Safety.EntryMemory.kept) src dst proj
                    entryKepts := recordEntryBelow src dst kept entryKepts
              catch _ => pure ()
            else
              for fn in findStructFieldsByEqLhsHead env structName `CIL.Safety.enterFrame do
                try
                  let proj ← mkProjection decl.toExpr fn
                  let pt := (← instantiateMVars (← inferType proj)).consumeMData
                  if let some (_, lhs, rhs) := pt.eq? then
                    if let some #[body, args, src] := argumentsOf? lhs `CIL.Safety.enterFrame 3 then
                      callerMems := callerMems.push src
                      if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                        if let some #[_, _, frame, dst] :=
                            argumentsOf? (← whnfR pair) ``Prod.mk 4 then
                          if env.contains `CIL.Safety.enterFrame_preserves_caller_memory then
                            let kept := mkApp6
                              (mkConst `CIL.Safety.enterFrame_preserves_caller_memory)
                              body args src dst frame proj
                            entryKepts := recordEntryBelow src dst kept entryKepts
                catch _ => pure ()
            let chName := structName ++ `completeHomes
            if env.contains chName then
              try
                let ch := mkAppN (mkConst chName levels) (dt.getAppArgs.push decl.toExpr)
                let chTy := (← instantiateMVars (← inferType ch)).consumeMData
                if let some #[hMem, _, _, _] :=
                    argumentsOf? chTy `CIL.Safety.CompleteWritableHomes 4 then
                  completeHomes := completeHomes.push (hMem, chTy, ch)
              catch _ => pure ()
            else if let some hf :=
                findStructFieldByHead? env structName `CIL.Safety.CompleteWritableHomes then
              try
                let hp ← mkProjection decl.toExpr hf
                let ht := (← instantiateMVars (← inferType hp)).consumeMData
                if let some #[hMem, _, _, _] :=
                    argumentsOf? ht `CIL.Safety.CompleteWritableHomes 4 then
                  completeHomes := completeHomes.push (hMem, ht, hp)
              catch _ => pure ()
      -- Pick newest walk call; otherwise refresh if a manual `cil_contract_call`/`construct`
      -- introduced a `CallResult` newer than the previous `lastCall` alias (or starting this walk).
      let newestCall? : Option (LocalDecl × Expr) ← match newestWalkCall? with
        | some hit => pure (some hit)
        | none =>
          match newestAnyCall? with
          | none => pure none
          | some (anyDecl, anyTy) =>
            match prevAliasedCallIdx? with
            | some prevIdx =>
              if anyDecl.index > prevIdx then pure (some (anyDecl, anyTy)) else pure none
            | none =>
              match initialMem?, argumentsOf? anyTy ``CIL.Safety.CallResult 9 with
              | some initMem, some #[_, _, _, _, _, _, _, cAfter, _] =>
                if ← exprMemEq cAfter initMem then pure (some (anyDecl, anyTy)) else pure none
              | _, _ => pure none
      let lastCallEntryMem? : Option Expr := match newestCall? with
        | some (_, cTy) =>
          match argumentsOf? cTy ``CIL.Safety.CallResult 9 with
          | some #[_, _, _, _, _, _, cBefore, _, _] => some cBefore
          | _ => none
        | none => none
      let finalMem? : Option Expr ←
        match endMem? <|> goalExecMemory? target with
        | some mem => pure (some mem)
        | none =>
          match newestBelowInfo? with
          | some (belowIdx, dst) =>
            match newestCall? with
            | some (callDecl, cTy) =>
              if callDecl.index ≤ belowIdx then pure (some dst)
              else
                match argumentsOf? cTy ``CIL.Safety.CallResult 9 with
                | some #[_, _, _, _, _, _, cBefore, cAfter, _] =>
                  if ← exprMemEq cAfter dst then pure (some dst)
                  else if (← exprMemEq cBefore dst) &&
                      !(match cAfter.consumeMData with
                        | .fvar fid => target.containsFVar fid
                        | _ => false) then
                    pure (some dst)
                  else pure none
                | _ => pure none
            | none => pure (some dst)
          | none => pure none
      let rec bestBelowFor (targetMem : Expr) (allowEntrySynthesis : Bool) :
          MetaM (Option (Expr × Expr)) := do
        let mut best? : Option (Expr × Expr) := none
        let mut bestScore : Nat × Nat := (0, 0)
        for (decl, w, src, dst) in memBelows do
          unless ← exprMemEq dst targetMem do continue
          if ← exprMemEq src dst then continue
          let isCaller ← callerMems.anyM (fun m => exprMemEq src m)
          let isInit ← match initialMem? with
            | some initMem => exprMemEq src initMem
            | none => pure false
          let wmIsSrcNext ← withNewMCtxDepth
            (isDefEq w (mkApp (mkConst ``Memory.nextIdentity) src))
          let tier : Nat :=
            if isCaller && wmIsSrcNext then 4
            else if isCaller then 3
            else if isInit then 2
            else if decl.index ≥ initialNumIndices then 1
            else 0
          if tier == 0 then continue
          let originRank : Nat := match src.consumeMData with
            | .fvar fid =>
              match lctx.find? fid with
              | some srcDecl => lctx.numIndices - srcDecl.index
              | none => 0
            | _ => 0
          let score := (tier, originRank)
          if best?.isNone || score.1 > bestScore.1 ||
              (score.1 == bestScore.1 && score.2 ≥ bestScore.2) then
            best? := some (decl.type, decl.toExpr)
            bestScore := score
        if allowEntrySynthesis then
          for (src, dst, keptTy, kept) in entryKepts do
            unless ← exprMemEq dst targetMem do continue
            if ← exprMemEq src dst then continue
            let originRank : Nat := match src.consumeMData with
              | .fvar fid =>
                match lctx.find? fid with
                | some srcDecl => lctx.numIndices - srcDecl.index
                | none => 0
              | _ => 0
            -- Synthesized entry proofs always carry the caller's full watermark (`tier = 4`),
            -- so they beat weaker local facts while deferring to an existing full proof from the
            -- same or earlier origin.
            let score := (4, originRank)
            if best?.isNone || score.1 > bestScore.1 ||
                (score.1 == bestScore.1 && score.2 > bestScore.2) then
              best? := some (keptTy, kept)
              bestScore := score
        return best?
      let bestBelow? : Option (Expr × Expr) ← match finalMem? with
        | some finalMem =>
          let movedMemory ← match initialMem? with
            | some initMem => pure !(← exprMemEq initMem finalMem)
            | none => pure true
          if walkHadBelow || movedMemory then bestBelowFor finalMem false else pure none
        | none => pure none
      let lastCallBelow? : Option (Expr × Expr) ← match lastCallEntryMem? with
        | some entryMem => bestBelowFor entryMem true
        | none => pure none
      let findCompleteHomesAt (targetMem : Expr) : MetaM (Option (Expr × Expr)) := do
        for step in [:completeHomes.size] do
          let (hMem, hTy, hVal) := completeHomes[completeHomes.size - 1 - step]!
          if ← exprMemEq hMem targetMem then
            return some (hTy, hVal)
        return none
      let lastCallHomes? : Option (Expr × Expr) ← match lastCallEntryMem? with
        | some entryMem => findCompleteHomesAt entryMem
        | none => pure none
      -- Lazy `Memory.nextIdentity` growth BFS built at most once when needed for `lastCallGrown`
      -- or postcondition `leaveFrame` retirement.
      let rawLeEdgesRef ← IO.mkRef
        (none : Option (Array (Expr × Expr × MetaM (Option Expr))))
      let rec getRawLeEdges : MetaM (Array (Expr × Expr × MetaM (Option Expr))) := do
        if let some cached ← rawLeEdgesRef.get then return cached
        let enterFrameGrown? (setupExpr : Expr) : MetaM (Option Expr) := do
          unless env.contains ``CIL.Safety.enterFrame_fresh do return none
          try
            let fresh ← mkAppOptM ``CIL.Safety.enterFrame_fresh
              #[none, none, none, none, none, some setupExpr]
            let ext ← mkAppM ``And.left #[fresh]
            return some (← mkAppM ``CIL.Safety.AllocationExtension.next #[ext])
          catch _ => return none
        let mut rawEdges : Array (Expr × Expr × MetaM (Option Expr)) := #[]
        for decl in lctx do
          if decl.isImplementationDetail || isWalkTailAlias decl then continue
          let dt := (← instantiateMVars decl.type).consumeMData
          if let some #[_, _, _, _, _, _, cSrc, cDst, _] :=
              argumentsOf? dt ``CIL.Safety.CallResult 9 then
            let dExpr := decl.toExpr
            rawEdges := rawEdges.push (cSrc, cDst, try
                let framed ← mkAppM ``CIL.Safety.CallResult.framed #[dExpr]
                return some (← mkAppM ``CIL.Safety.Confined.grows #[framed])
              catch _ => return none)
          else if let some #[src, dst] := argumentsOf? dt `CIL.Safety.EntryMemory 2 then
            if env.contains `CIL.Safety.EntryMemory.grown then
              let dExpr := decl.toExpr
              rawEdges := rawEdges.push (src, dst,
                pure (some (mkApp3 (mkConst `CIL.Safety.EntryMemory.grown) src dst dExpr)))
          else if let some #[_, cSrc, cDst] := argumentsOf? dt ``CIL.Safety.Confined 3 then
            let dExpr := decl.toExpr
            rawEdges := rawEdges.push (cSrc, cDst, try
                return some (← mkAppM ``CIL.Safety.Confined.grows #[dExpr])
              catch _ => return none)
          else if let some #[cBefore, cUpd, _, _] :=
              argumentsOf? dt `CIL.Safety.ConstructStorage 4 then
            if env.contains `CIL.Safety.ConstructStorage.grown then
              let dExpr := decl.toExpr
              rawEdges := rawEdges.push (cBefore, cUpd, try
                  return some (← mkAppM `CIL.Safety.ConstructStorage.grown #[dExpr])
                catch _ => return none)
          else if let some #[_, _, leLhs, leRhs] := argumentsOf? dt ``LE.le 4 then
            if let (some #[aMem], some #[bMem]) :=
                (argumentsOf? leLhs.consumeMData ``Memory.nextIdentity 1,
                 argumentsOf? leRhs.consumeMData ``Memory.nextIdentity 1) then
              rawEdges := rawEdges.push (aMem, bMem, pure (some decl.toExpr))
          else if let some (_, lhs, rhs) := dt.eq? then
            if let some #[_, _, src] := argumentsOf? lhs `CIL.Safety.enterFrame 3 then
              let okArgs? ← match argumentsOf? rhs.consumeMData ``Except.ok 3 with
                | some a => pure (some a)
                | none => pure (argumentsOf? (← whnfR rhs) ``Except.ok 3)
              if let some #[_, _, pair] := okArgs? then
                let pairArgs? ← match argumentsOf? pair.consumeMData ``Prod.mk 4 with
                  | some a => pure (some a)
                  | none => pure (argumentsOf? (← whnfR pair) ``Prod.mk 4)
                if let some #[_, _, _, dst] := pairArgs? then
                  let dExpr := decl.toExpr
                  rawEdges := rawEdges.push (src, dst, enterFrameGrown? dExpr)
            else if let some #[wSrc, _, _, _] := argumentsOf? lhs ``CIL.Safety.write 4 then
              let okArgs? ← match argumentsOf? rhs.consumeMData ``Except.ok 3 with
                | some a => pure (some a)
                | none => pure (argumentsOf? (← whnfR rhs) ``Except.ok 3)
              if let some #[_, _, wDst] := okArgs? then
                let dExpr := decl.toExpr
                rawEdges := rawEdges.push (wSrc, wDst, try
                    let eqNext ← mkAppM ``write_nextIdentity #[dExpr]
                    return some (← mkAppM ``Nat.le_of_eq #[← mkEqSymm eqNext])
                  catch _ => return none)
          else if let .const structName _ := dt.getAppFn then
            if structName.getRoot != `CIL && structName != ``Eq && structName != ``And then
              if let some fn := findStructFieldByHead? env structName `CIL.Safety.EntryMemory then
                try
                  let proj ← mkProjection decl.toExpr fn
                  let pt := (← instantiateMVars (← inferType proj)).consumeMData
                  if let some #[src, dst] := argumentsOf? pt `CIL.Safety.EntryMemory 2 then
                    if env.contains `CIL.Safety.EntryMemory.grown then
                      rawEdges := rawEdges.push (src, dst,
                        pure (some (mkApp3 (mkConst `CIL.Safety.EntryMemory.grown) src dst proj)))
                catch _ => pure ()
              else
                for fn in findStructFieldsByEqLhsHead env structName `CIL.Safety.enterFrame do
                  try
                    let proj ← mkProjection decl.toExpr fn
                    let pt := (← instantiateMVars (← inferType proj)).consumeMData
                    if let some (_, lhs, rhs) := pt.eq? then
                      if let some #[_, _, src] := argumentsOf? lhs `CIL.Safety.enterFrame 3 then
                        let okArgs? ← match argumentsOf? rhs.consumeMData ``Except.ok 3 with
                          | some a => pure (some a)
                          | none => pure (argumentsOf? (← whnfR rhs) ``Except.ok 3)
                        if let some #[_, _, pair] := okArgs? then
                          let pairArgs? ← match argumentsOf? pair.consumeMData ``Prod.mk 4 with
                            | some a => pure (some a)
                            | none => pure (argumentsOf? (← whnfR pair) ``Prod.mk 4)
                          if let some #[_, _, _, dst] := pairArgs? then
                            rawEdges := rawEdges.push (src, dst, enterFrameGrown? proj)
                  catch _ => pure ()
        rawLeEdgesRef.set (some rawEdges)
        return rawEdges
      let rec findNextIdentityLe (srcMem dstMem : Expr) : MetaM (Option Expr) := do
        if ← exprMemEq srcMem dstMem then
          return some (← mkAppM ``Nat.le_refl #[mkApp (mkConst ``Memory.nextIdentity) srcMem])
        let rawEdges ← getRawLeEdges
        let mut frontier : Array (Expr × Array (MetaM (Option Expr))) := #[(srcMem, #[])]
        let mut visited : Array Expr := #[srcMem]
        let mut head := 0
        while head < frontier.size do
          let (cur, curPath) := frontier[head]!
          head := head + 1
          for (a, b, mkEdge) in rawEdges do
            unless ← exprMemEq a cur do continue
            let nextPath := curPath.push mkEdge
            if ← exprMemEq b dstMem then
              let mut acc? : Option Expr := none
              let mut ok := true
              for stepFn in nextPath do
                let some ep ← stepFn | ok := false; break
                acc? ← match acc? with
                  | none => pure (some ep)
                  | some prev => pure (some (← mkAppM ``Nat.le_trans #[prev, ep]))
              if ok then
                if let some proof := acc? then
                  return some proof
            if !(← visited.anyM fun v => exprMemEq v b) then
              visited := visited.push b
              frontier := frontier.push (b, nextPath)
        return none
      let findLastCallGrown : MetaM (Option (Expr × Expr)) := do
        let some (cbTy, _) := lastCallBelow? | return none
        let some #[_, srcMem, dstMem] := argumentsOf? cbTy.consumeMData ``MemoryBelow 3
          | return none
        let some proof ← findNextIdentityLe srcMem dstMem | return none
        return some (← inferType proof, proof)
      let lastCallGrown? ← findLastCallGrown
      let rec findLastCallPost : MetaM (Option (Expr × Expr)) := do
        let some (callDecl, cTy) := newestCall? | return none
        let some #[inTy, outTy, contract, progExpr, mIdxExpr, inExpr, beforeMem, afterMem,
            outExpr] := argumentsOf? cTy ``CIL.Safety.CallResult 9 | return none
        let .fvar beforeFid := beforeMem.consumeMData | return none
        let lemmaMap := effectiveInputBelowMap env
        if !contractPostMayMentionInputBelow env lemmaMap contract
            beforeFid inExpr afterMem outExpr then
          return none
        let rawPost := mkAppN (mkConst ``CIL.Safety.CallResult.post)
          #[inTy, outTy, contract, progExpr, mIdxExpr, inExpr, beforeMem, afterMem, outExpr,
            callDecl.toExpr]
        let postTy := mkAppN (mkConst ``CIL.Safety.MethodContract.post)
          #[inTy, outTy, contract, inExpr, beforeMem, afterMem, outExpr]
        let postW ← reduceContractPostType postTy
        let typedPost := mkApp2 (mkConst ``id [Level.zero]) postW rawPost
        transportAllInputsFact typedPost postW
      let lastCallPost? ← findLastCallPost
      let walkHomes? : Option (Expr × Expr) ← do
        let mut hit : Option (Expr × Expr) := none
        if let some finalMem := finalMem? then
          hit ← findCompleteHomesAt finalMem
        if hit.isNone then
          hit := lastCallHomes?
        pure hit
      -- When the walk finishes at a non-`run`/non-`invoke` postcondition (with or without
      -- `leaveFrame`), unify `frameLeaveBelow`, `frameConfined`, and multi-output
      -- `frameReadback`/`frameReadback_k` derivation across single writes, multi-writes,
      -- half-stores, trailing local stores, `CallResult` outputs, `ConstructStorage` temporaries,
      -- and both snapshot and plain walks.
      let rec findPostFacts :
          TacticM (Option (Expr × Expr) × Array (Expr × Expr) × Option (Expr × Expr)) := do
        unless isPostTarget && (hasPostClauses || postHasAbstract) do return (none, #[], none)
        let ctx ← collectMemoryContext
        -- Unpack `enterFrame` (with `entryFrame`), deduplicated `WritableHomes`, and `LE.le`
        -- from `ctx.hyps`.
        let mut enterFrames : Array (Expr × Expr × Expr) := #[]
        let mut writableHomeDecls : Array (Expr × Expr × Expr) := #[]
        let mut leFacts : Array (Expr × Expr × Expr) := #[]
        let pushUniqueHome (arr : Array (Expr × Expr × Expr)) (lower slots whProof : Expr) :
            Array (Expr × Expr × Expr) :=
          if arr.any fun (l, s, _) => l == lower && s == slots then arr
          else arr.push (lower, slots, whProof)
        for (proof, dt) in ctx.hyps do
          if let some (whProof, _, lower, slots) ← writableHomesFromPair? proof dt none then
            writableHomeDecls := pushUniqueHome writableHomeDecls lower slots whProof
          else if let some #[_, _, leLhs, leRhs] := argumentsOf? dt ``LE.le 4 then
            leFacts := leFacts.push (leLhs.consumeMData, leRhs.consumeMData, proof)
          else if let some (_, lhs, rhs) := dt.eq? then
            if let some #[_, _, src] := argumentsOf? lhs `CIL.Safety.enterFrame 3 then
              if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                if let some #[_, _, ef, _] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
                  enterFrames := enterFrames.push (src, ef, proof)
        for (_, hTy, hVal) in completeHomes do
          if let some (whProof, _, lower, slots) ← writableHomesFromPair? hVal hTy none then
            writableHomeDecls := pushUniqueHome writableHomeDecls lower slots whProof
        let rec proveIdFresh (callerMem callerNext idExpr : Expr) : MetaM (Option Expr) := do
          let idN ← normalizeAlloc idExpr
          for (leL, leR, p) in leFacts do
            let sameL ← do
              if leL == callerNext then pure true
              else if let some #[m] := argumentsOf? leL ``Memory.nextIdentity 1 then
                exprMemEq m callerMem
              else withNewMCtxDepth (isDefEq leL callerNext)
            if sameL && (← withNewMCtxDepth (isDefEq (← normalizeAlloc leR) idN)) then
              return some p
          if env.contains `CIL.Safety.ConstructStorage.fresh_le then
            for (cBefore, _, cTemp, _, sExpr) in ctx.constructEdges do
              let tempAlloc := mkApp (mkConst ``Reference.allocation) cTemp
              if ← withNewMCtxDepth (isDefEq tempAlloc idN) then
                if let some grown ← chainNextIdentityLe ctx.nextLeEdges callerMem cBefore then
                  try
                    let freshLe ← mkAppM `CIL.Safety.ConstructStorage.fresh_le #[sExpr]
                    return some (← mkAppM ``Nat.le_trans #[grown, freshLe])
                  catch _ => pure ()
          if env.contains `CIL.Safety.WritableHomes.home_bound then
            for (lower, slots, wExpr) in writableHomeDecls do
              let grown? : Option Expr ← do
                if lower == callerNext then pure (some (← mkAppM ``Nat.le_refl #[callerNext]))
                else if let some #[lMem] :=
                    argumentsOf? lower.consumeMData ``Memory.nextIdentity 1 then
                  chainNextIdentityLe ctx.nextLeEdges callerMem lMem
                else if ← withNewMCtxDepth (isDefEq lower callerNext) then
                  pure (some (← mkAppM ``Nat.le_refl #[callerNext]))
                else pure none
              let some grown := grown? | continue
              for (idx, kindExpr, homeRef, slotEq) in ← homeSlotWitnesses ctx slots do
                let homeAlloc := mkApp (mkConst ``Reference.allocation) homeRef
                if ← withNewMCtxDepth (isDefEq homeAlloc idN) then
                  try
                    let bound ← mkAppM `CIL.Safety.WritableHomes.home_bound
                      #[wExpr, mkNatLit idx, kindExpr, homeRef, slotEq]
                    if lower == callerNext then return some bound
                    return some (← mkAppM ``Nat.le_trans #[grown, bound])
                  catch _ => pure ()
          if env.contains `CIL.Safety.EntryHome.fresh ||
              env.contains `CIL.Safety.NumericEntryHome.fresh then
            for (proof, dt) in ctx.hyps do
              let pair? : Option (Expr × Expr × Name) :=
                if let some #[srcM, _, _, hRef] := argumentsOf? dt `CIL.Safety.EntryHome 4 then
                  some (srcM, hRef, `CIL.Safety.EntryHome.fresh)
                else if let some #[srcM, _, _, _, hRef] :=
                    argumentsOf? dt `CIL.Safety.NumericEntryHome 5 then
                  some (srcM, hRef, `CIL.Safety.NumericEntryHome.fresh)
                else none
              if let some (srcM, hRef, lemNm) := pair? then
                if env.contains lemNm then
                  let homeAlloc := mkApp (mkConst ``Reference.allocation) hRef
                  if ← withNewMCtxDepth (isDefEq homeAlloc idN) then
                    if let some grown ← chainNextIdentityLe ctx.nextLeEdges callerMem srcM then
                      try
                        let fresh ← mkAppM lemNm #[proof]
                        return some (← mkAppM ``Nat.le_trans #[grown, fresh])
                      catch _ => pure ()
          return none
        let rec enterOwnedFresh? (callerMem targetOwned : Expr) : MetaM (Option Expr) := do
          unless env.contains ``CIL.Safety.enterFrame_fresh do return none
          for (src, ef, setupExpr) in enterFrames do
            let grown? ← if ← exprMemEq src callerMem then pure (some none)
              else (← chainNextIdentityLe ctx.nextLeEdges callerMem src).map (some ·) |> pure
            let some grownOpt := grown? | continue
            let efOwned := mkApp (mkConst ``Frame.owned) ef
            if efOwned == targetOwned || (← withNewMCtxDepth (isDefEq efOwned targetOwned)) then
              try
                let fresh ← mkAppOptM ``CIL.Safety.enterFrame_fresh
                  #[none, none, none, none, none, some setupExpr]
                let ownedBounds ← mkAppM ``And.right #[fresh]
                let proof ← withLocalDeclD `id (mkConst ``Nat) fun idVar => do
                  let memTy ← mkAppM ``Membership.mem #[efOwned, idVar]
                  withLocalDeclD `hMem memTy fun hMemVar => do
                    let bound ← mkAppM ``And.left #[mkApp2 ownedBounds idVar hMemVar]
                    let fullBound ← match grownOpt with
                      | none => pure bound
                      | some g => mkAppM ``Nat.le_trans #[g, bound]
                    mkLambdaFVars #[idVar, hMemVar] fullBound
                return some proof
              catch _ => pure ()
          return none
        let rec proveOwnedListFresh (callerMem callerNext ownedList : Expr) :
            MetaM (Option Expr) := do
          let mut cur := ownedList.consumeMData
          let mut headProofs : Array (Expr × Expr) := #[]
          let mut tailProof? : Option Expr := none
          for _ in [:128] do
            if let some p ← enterOwnedFresh? callerMem cur then
              tailProof? := some p
              break
            let curW := (← whnfR cur).consumeMData
            if curW.isAppOfArity ``List.nil 1 then
              tailProof? := some (mkApp (mkConst ``CIL.Safety.owned_fresh_nil) callerNext)
              break
            if let some #[_, hd, tl] := argumentsOf? curW ``List.cons 3 then
              let some hp ← proveIdFresh callerMem callerNext hd | return none
              headProofs := headProofs.push (hd, hp)
              cur := tl.consumeMData
            else
              return none
          let some tailP := tailProof? | return none
          let mut acc := tailP
          for step in [:headProofs.size] do
            let (_, hp) := headProofs[headProofs.size - 1 - step]!
            acc ← mkAppM ``CIL.Safety.owned_fresh_list_cons #[hp, acc]
          return some acc
        -- Build `Confined targetFp callerMem leaveFinalMem` via BFS across `MemoryBelow`, fresh
        -- writes (`Confined.trans_write_fresh`), in-footprint writes
        -- (`Confined.trans_write_within`), and confined/call steps (`Confined.trans_covered`),
        -- assembling proofs only along the winning path.
        let rec proveConfinedToFinal (callerMem callerNext targetFp leaveFinalMem : Expr) :
            TacticM (Option Expr) := do
          let entryTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
            (mkConst ``Reference) (mkConst ``Nat)
          let (fpItems, fpTail?) ← peelListPrefix targetFp
          if fpTail?.isSome then return none
          let mut fpEntries : Array (Expr × Expr × Expr) := #[]
          for item in fpItems do
            let some #[_, _, r, w] := argumentsOf? (← whnf item) ``Prod.mk 4 | return none
            fpEntries := fpEntries.push (item, r, w)
          let startConf := mkApp2 (mkConst ``CIL.Safety.Confined.refl) targetFp callerMem
          if ← exprMemEq callerMem leaveFinalMem then
            return some startConf
          -- Each path step transforms `Confined targetFp callerMem cur` to `dst`.
          let mut frontier : Array (Expr × Array (Expr → TacticM (Option Expr))) :=
            #[(callerMem, #[])]
          let mut visited : Array Expr := #[callerMem]
          let mut head := 0
          let runPath (steps : Array (Expr → TacticM (Option Expr))) : TacticM (Option Expr) := do
            let mut acc := startConf
            for stepFn in steps do
              let some next ← stepFn acc | return none
              acc := next
            return some acc
          while head < frontier.size do
            let (cur, curPath) := frontier[head]!
            head := head + 1
            -- 1. `MemoryBelow` edges (weakened when their watermark is a later `nextIdentity`).
            for (w, src, dst, bProof) in ctx.belowEdges do
              unless ← exprMemEq src cur do continue
              if ← exprMemEq src dst then continue
              let wCompat? : Option (Option Expr) ← do
                if w == callerNext then pure (some none)
                else if let some #[wM] := argumentsOf? w.consumeMData ``Memory.nextIdentity 1 then
                  if ← exprMemEq wM callerMem then pure (some none)
                  else match ← chainNextIdentityLe ctx.nextLeEdges callerMem wM with
                    | some leP => pure (some (some leP))
                    | none => pure none
                else if ← withNewMCtxDepth (isDefEq w callerNext) then pure (some none)
                else pure none
              let some weakenOpt := wCompat? | continue
              let some growsP ← chainNextIdentityLe ctx.nextLeEdges src dst | continue
              let stepFn : Expr → TacticM (Option Expr) := fun prev => try
                  let bEff ← match weakenOpt with
                    | none => pure bProof
                    | some leP => mkAppM ``CIL.Safety.MemoryBelow.weaken #[bProof, leP]
                  return some (← mkAppM ``CIL.Safety.Confined.then_below #[prev, bEff, growsP])
                catch _ => return none
              let nextPath := curPath.push stepFn
              if ← exprMemEq dst leaveFinalMem then
                if let some prf ← runPath nextPath then return some prf
              if !(← visited.anyM fun v => exprMemEq v dst) then
                visited := visited.push dst
                frontier := frontier.push (dst, nextPath)
            -- 2. `Confined` edges (including `CallResult.framed` and
            -- `ConstructStorage.confined_nil`).
            for (src, dst, stepFp, cProof) in ctx.confinedEdges do
              unless ← exprMemEq src cur do continue
              if ← exprMemEq src dst then continue
              let (sItems, sTail?) ← peelListPrefix stepFp
              if sTail?.isSome then continue
              let mut elemWitnesses : Array Expr := #[]
              let mut allCovered := true
              for sItem in sItems do
                let some #[_, _, sr, sw] := argumentsOf? (← whnf sItem) ``Prod.mk 4
                  | allCovered := false; break
                let srAlloc := mkApp (mkConst ``Reference.allocation) sr
                let leftProp ← mkAppM ``LE.le #[callerNext, srAlloc]
                let rightProp := mkApp2 (mkConst ``Exists [Level.succ Level.zero]) entryTy
                  (Expr.lam `outer entryTy
                    (mkApp2 (mkConst ``And)
                      (mkApp5 (mkConst ``Membership.mem [Level.zero, Level.zero])
                        entryTy (mkApp (mkConst ``List [Level.zero]) entryTy)
                        (mkApp (mkConst ``List.instMembership [Level.zero]) entryTy)
                        targetFp (mkBVar 0))
                      (mkApp2 (mkConst ``CIL.Safety.Within) sItem (mkBVar 0))) .default)
                if let some freshP ← proveIdFresh callerMem callerNext srAlloc then
                  elemWitnesses := elemWitnesses.push
                    (mkApp3 (mkConst ``Or.inl) leftProp rightProp freshP)
                else if let some withinEx ← proveEntryWithinFootprint sr sw targetFp fpEntries then
                  elemWitnesses := elemWitnesses.push
                    (mkApp3 (mkConst ``Or.inr) leftProp rightProp withinEx)
                else
                  allCovered := false; break
              unless allCovered do continue
              let stepFn : Expr → TacticM (Option Expr) := fun prev => try
                  let pred := Expr.lam `entry entryTy
                    (mkApp2 (mkConst ``Or)
                      (mkApp4 (mkConst ``LE.le [Level.zero]) (mkConst ``Nat)
                        (mkConst ``instLENat) callerNext
                        (mkApp (mkConst ``Reference.allocation)
                          (mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero])
                            (mkConst ``Reference) (mkConst ``Nat) (mkBVar 0))))
                      (mkApp2 (mkConst ``Exists [Level.succ Level.zero]) entryTy
                        (Expr.lam `outer entryTy
                          (mkApp2 (mkConst ``And)
                            (mkApp5 (mkConst ``Membership.mem [Level.zero, Level.zero])
                              entryTy (mkApp (mkConst ``List [Level.zero]) entryTy)
                              (mkApp (mkConst ``List.instMembership [Level.zero]) entryTy)
                              targetFp (mkBVar 0))
                            (mkApp2 (mkConst ``CIL.Safety.Within) (mkBVar 1) (mkBVar 0)))
                          .default))) .default
                  let covered ← mkForallListMem entryTy pred sItems elemWitnesses
                  let litStepFp := mkListExpr entryTy sItems none
                  let confinedTy := mkApp3 (mkConst ``CIL.Safety.Confined) litStepFp src dst
                  let typedC := mkApp2 (mkConst ``id [Level.zero]) confinedTy cProof
                  return some (← mkAppM ``CIL.Safety.Confined.trans_covered
                    #[prev, typedC, covered])
                catch _ => return none
              let nextPath := curPath.push stepFn
              if ← exprMemEq dst leaveFinalMem then
                if let some prf ← runPath nextPath then return some prf
              if !(← visited.anyM fun v => exprMemEq v dst) then
                visited := visited.push dst
                frontier := frontier.push (dst, nextPath)
            -- 3. `write` edges (fresh local write, write inside `targetFp`, or symbolic element
            -- write via `Confined.write_element`).
            for (src, dst, wRef, wBytes, wProof) in ctx.writeEdges do
              unless ← exprMemEq src cur do continue
              if ← exprMemEq src dst then continue
              let wRefClean := cleanArgumentViewRef wRef
              let wAlloc := mkApp (mkConst ``Reference.allocation) wRefClean
              let stepFn? : Option (Expr → TacticM (Option Expr)) ← do
                if let some freshP ← proveIdFresh callerMem callerNext wAlloc then
                  pure (some fun prev => try
                      return some (← mkAppM ``CIL.Safety.Confined.trans_write_fresh
                        #[prev, freshP, wProof])
                    catch _ => return none)
                else if !fpEntries.isEmpty then
                  let withinCand? : Option (Expr × Expr × Expr) ← do
                    if let some (lenExpr, lenPrf) ← proveBytesLength wBytes then
                      if let some withinEx ←
                          proveEntryWithinFootprint wRefClean lenExpr targetFp fpEntries then
                        pure (some (lenExpr, lenPrf, withinEx))
                      else pure none
                    else
                      let mut matched : Option (Expr × Expr × Expr) := none
                      for (_, outerRef, outerWidth) in fpEntries do
                        if (← matchViewOffset outerRef wRefClean).isSome then
                          if let some lenPrf ← proveBytesLengthEq wBytes outerWidth then
                            if let some withinEx ←
                                proveEntryWithinFootprint wRefClean outerWidth targetFp fpEntries
                                then
                              matched := some (outerWidth, lenPrf, withinEx)
                              break
                      pure matched
                  if let some (lenExpr, lenPrf, withinEx) := withinCand? then
                    pure (some fun prev => try
                        let byteTy := mkApp (mkConst ``BitVec) (mkNatLit 8)
                        let wLenExpr := mkApp2 (mkConst ``List.length [Level.zero]) byteTy wBytes
                        let pairBytes ← mkAppM ``Prod.mk #[wRef, wLenExpr]
                        let exPred := Expr.lam `outer entryTy
                          (mkApp2 (mkConst ``And)
                            (mkApp5 (mkConst ``Membership.mem [Level.zero, Level.zero])
                              entryTy (mkApp (mkConst ``List [Level.zero]) entryTy)
                              (mkApp (mkConst ``List.instMembership [Level.zero]) entryTy)
                              targetFp (mkBVar 0))
                            (mkApp2 (mkConst ``CIL.Safety.Within) pairBytes (mkBVar 0))) .default
                        let exTy := mkApp2 (mkConst ``Exists [Level.succ Level.zero])
                          entryTy exPred
                        let liftedEx ← withLocalDeclD `outer entryTy fun outerVar => do
                          let memTy ← mkAppM ``Membership.mem #[targetFp, outerVar]
                          let wTy := mkApp2 (mkConst ``CIL.Safety.Within)
                            (← mkAppM ``Prod.mk #[wRefClean, lenExpr]) outerVar
                          withLocalDeclD `h (mkApp2 (mkConst ``And) memTy wTy) fun hVar => do
                            let hMem := mkApp3 (mkConst ``And.left) memTy wTy hVar
                            let hW := mkApp3 (mkConst ``And.right) memTy wTy hVar
                            let hWBytes ← mkAppM ``CIL.Safety.Within.of_len_eq #[lenPrf, hW]
                            let body := mkApp4 (mkConst ``And.intro) memTy
                              (mkApp2 (mkConst ``CIL.Safety.Within) pairBytes outerVar)
                              hMem hWBytes
                            let exBody := mkApp4 (mkConst ``Exists.intro [Level.succ Level.zero])
                              entryTy exPred outerVar body
                            mkLambdaFVars #[outerVar, hVar] exBody
                        let exProof ← mkAppM ``Exists.elim #[withinEx, liftedEx]
                        let typedEx := mkApp2 (mkConst ``id [Level.zero]) exTy exProof
                        return some (← mkAppM ``CIL.Safety.Confined.trans_write_within
                          #[prev, wProof, typedEx])
                      catch _ => return none)
                  else if env.contains `CIL.Safety.Confined.write_element then
                    let wRefW := (← withReducible (whnf wRefClean)).consumeMData
                    if let some #[eBase, eWidth, eIdx] :=
                        argumentsOf? wRefW `CIL.Safety.Reference.element 3 then
                      let mut elemStep? : Option (Expr → TacticM (Option Expr)) := none
                      for fpIdx in [:fpEntries.size] do
                        let (_, outerRef, outerWidth) := fpEntries[fpIdx]!
                        unless outerRef == eBase ||
                            (← withNewMCtxDepth (isDefEq outerRef eBase)) do continue
                        let countExpr? : Option Expr ←
                          if let some #[_, _, _, _, l, r] :=
                              argumentsOf? outerWidth.consumeMData ``HMul.hMul 6 then
                            if l == eWidth || (← withNewMCtxDepth (isDefEq l eWidth)) then
                              pure (some r)
                            else pure none
                          else if let some #[l, r] :=
                              argumentsOf? outerWidth.consumeMData ``Nat.mul 2 then
                            if l == eWidth || (← withNewMCtxDepth (isDefEq l eWidth)) then
                              pure (some r)
                            else pure none
                          else pure none
                        let some countExpr := countExpr? | continue
                        let some memPrf ← mkListMemProof entryTy targetFp fpIdx | continue
                        let some lenPrf ← proveBytesLengthEq wBytes eWidth | continue
                        let mut lowerPrf? : Option Expr := none
                        for (hProof, hDt) in ctx.hyps do
                          if let some #[_, _, ltL, ltR] := argumentsOf? hDt ``LT.lt 4 then
                            if (ltL == eIdx || (← withNewMCtxDepth (isDefEq ltL eIdx))) &&
                                (ltR == countExpr ||
                                  (← withNewMCtxDepth (isDefEq ltR countExpr))) then
                              lowerPrf? := some hProof
                              break
                        let some lowerPrf := lowerPrf? | continue
                        elemStep? := some fun prev => try
                            let stepC ← mkAppM `CIL.Safety.Confined.write_element
                              #[wProof, memPrf, lowerPrf, lenPrf]
                            return some (← mkAppM ``CIL.Safety.Confined.trans #[prev, stepC])
                          catch _ => return none
                        break
                      pure elemStep?
                    else pure none
                  else pure none
                else pure none
              let some stepFn := stepFn? | continue
              let nextPath := curPath.push stepFn
              if ← exprMemEq dst leaveFinalMem then
                if let some prf ← runPath nextPath then return some prf
              if !(← visited.anyM fun v => exprMemEq v dst) then
                visited := visited.push dst
                frontier := frontier.push (dst, nextPath)
          return none
        -- Build candidate caller list (valid callers from `lctx` + `ctx.hyps`, earliest-first).
        let mut baseCallers : Array Expr := callerMems
        for (_, dt) in ctx.hyps do
          if let some #[vMem, _, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
            if !(← baseCallers.anyM fun m => exprMemEq m vMem) then
              baseCallers := baseCallers.push vMem
        for (src, _, _) in ctx.enterSetups do
          if !(← baseCallers.anyM fun m => exprMemEq m src) then
            baseCallers := baseCallers.push src
        if let some initMem := initialMem? then
          if !(← baseCallers.anyM fun m => exprMemEq m initMem) then
            baseCallers := baseCallers.push initMem
        let rankMem (m : Expr) : Nat := match m.consumeMData with
          | .fvar fid => match lctx.find? fid with
            | some d => d.index
            | none => lctx.numIndices
          | _ => lctx.numIndices
        let sortedBaseCallers := baseCallers.qsort fun a b => rankMem a < rankMem b
        let nilFp := mkApp (mkConst ``List.nil [Level.zero])
          (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Reference) (mkConst ``Nat))
        let entryTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
          (mkConst ``Reference) (mkConst ``Nat)
        -- Derive all distinct readbacks for `primaryTargets` (positive reads and footprint
        -- entries) followed by any uncovered `fallbackTargets`, cleaning `Prod` and
        -- `ArgumentView` projections and transporting `@[cil_input_below]` subterms.
        let rec deriveReadbacks (postMem : Expr) (leaveBelow? : Option (Expr × Expr))
            (primaryTargets fallbackTargets : Array (Expr × Expr × Expr)) :
            TacticM (Array (Expr × Expr)) := do
          let refMatches (a b : Expr) : MetaM Bool := do
            if a == b then return true
            if ← withReducible (withNewMCtxDepth (isDefEq a b)) then return true
            withNewMCtxDepth (isDefEq a b)
          let natMatches (a b : Expr) : MetaM Bool := do
            if a == b then return true
            if ← withReducible (withNewMCtxDepth (isDefEq a b)) then return true
            match ← getNatValue? (← whnf a), ← getNatValue? (← whnf b) with
            | some x, some y => return x == y
            | _, _ => withNewMCtxDepth (isDefEq a b)
          let mut derived : Array (Expr × Expr) := #[]
          let mut derivedKeys : Array (Expr × Expr × Expr) := #[]
          let mut primaryRanges : Array (Expr × Nat) := #[]
          let alreadyDerived (keys : Array (Expr × Expr × Expr)) (r w a : Expr) : MetaM Bool := do
            for (kr, kw, ka) in keys do
              if (← refMatches kr r) && (← natMatches kw w) && (← natMatches ka a) then
                return true
            return false
          let coveredByPrimary (ranges : Array (Expr × Nat)) (r w : Expr) : MetaM Bool := do
            let some wN ← getNatValue? (← whnf w) | return false
            for (pr, pw) in ranges do
              if let some (deltaE, _) ← matchViewOffset pr r then
                if let some dN ← getNatValue? (← whnf deltaE) then
                  if dN + wN ≤ pw then return true
            return false
          let fuel := ctx.hyps.size + ctx.writeEdges.size
          let rec tryOne (outRefRaw outWidth outAlign : Expr) :
              TacticM (Option (Expr × Expr)) := do
            let outRef := cleanArgumentViewRef outRefRaw
            let rawRb? : Option Expr ← match leaveBelow? with
              | some (leaveBelow, callerNext) =>
                let outAlloc := mkApp (mkConst ``Reference.allocation) outRef
                let some outOld ← proveAllocBoundLt ctx outAlloc callerNext | return none
                let some readFinal ← proveReadAtFinal ctx postMem outRef outWidth outAlign fuel
                  | return none
                try
                  let shifted ← mkAppM ``MemoryBelow.read
                    #[leaveBelow, outRef, outOld, outWidth, outAlign]
                  pure (some (← mkEqTrans shifted readFinal))
                catch _ => pure none
              | none =>
                proveReadAtFinal ctx postMem outRef outWidth outAlign fuel
            let some rb := rawRb? | return none
            let rbTy ← instantiateMVars (← inferType rb)
            let cleanRbTy := cleanArgumentViewRef (cleanProdProjs rbTy)
            let (rb, rbTy) := if cleanRbTy != rbTy then
                (mkApp2 (mkConst ``id [Level.zero]) cleanRbTy rb, cleanRbTy)
              else (rb, rbTy)
            match ← transportAllInputsFact rb rbTy with
            | some (tTy, tPrf) => return some (tTy, tPrf)
            | none => return some (rbTy, rb)
          for (outRefRaw, outWidth, outAlign) in primaryTargets do
            let outRef := cleanArgumentViewRef outRefRaw
            if ← alreadyDerived derivedKeys outRef outWidth outAlign then continue
            if let some hit ← tryOne outRef outWidth outAlign then
              derived := derived.push hit
              derivedKeys := derivedKeys.push (outRef, outWidth, outAlign)
              if let some wN ← getNatValue? (← whnf outWidth) then
                primaryRanges := primaryRanges.push (outRef, wN)
          for (outRefRaw, outWidth, outAlign) in fallbackTargets do
            let outRef := cleanArgumentViewRef outRefRaw
            if ← alreadyDerived derivedKeys outRef outWidth outAlign then continue
            if !derived.isEmpty && (← coveredByPrimary primaryRanges outRef outWidth) then continue
            if let some hit ← tryOne outRef outWidth outAlign then
              derived := derived.push hit
              derivedKeys := derivedKeys.push (outRef, outWidth, outAlign)
          return derived
        let rec collectFallbackTargets (postMem : Expr) :
            TacticM (Array (Expr × Expr × Expr)) := do
          let mut fallbacks : Array (Expr × Expr × Expr) := #[]
          for (_, wDst, wRef, wBytes, _) in ctx.writeEdges do
            if ← exprMemEq wDst postMem then
              if let some (lenE, _) ← proveBytesLength wBytes then
                fallbacks := fallbacks.push (cleanArgumentViewRef wRef, lenE, mkNatLit 1)
          for (_, dt) in ctx.hyps do
            if let some (_, lhs, rhs) := dt.eq? then
              if let some #[rMem, rRef, rWidth, rAlign] := argumentsOf? lhs ``CIL.Safety.read 4 then
                if (← exprMemEq rMem postMem) && (← whnfR rhs).isAppOfArity ``Except.ok 3 then
                  fallbacks := fallbacks.push (cleanArgumentViewRef rRef, rWidth, rAlign)
          return fallbacks
        -- 1. Framed postconditions containing positive `leaveFrame` terms.
        let mut fallbackLeave? : Option (Expr × Expr × Expr × Expr × Expr × Expr) := none
        for leaveApp in positiveLeaves do
          let #[leaveFrameExpr, leaveFinalMem] := leaveApp.getAppArgs | continue
          let posConfined ← positiveConfinedFor postClauses leaveApp
          let mut ordered : Array (Expr × Option Expr) := #[]
          let rec pushCand (arr : Array (Expr × Option Expr)) (c : Expr) (fp? : Option Expr) :
              MetaM (Array (Expr × Option Expr)) := do
            for (prevC, prevFp?) in arr do
              if ← exprMemEq prevC c then
                match prevFp?, fp? with
                | none, none => return arr
                | some a, some b => if a == b then return arr
                | _, _ => pure ()
            return arr.push (c, fp?)
          for (c, fp, isNil) in posConfined do
            if isNil then ordered ← pushCand ordered c (some fp)
          for (c, fp, isNil) in posConfined do
            if !isNil then ordered ← pushCand ordered c (some fp)
          for c in sortedBaseCallers do
            ordered ← pushCand ordered c none
          let frameOwned := mkApp (mkConst ``Frame.owned) leaveFrameExpr
          for (callerMem, desiredFp?) in ordered do
            let callerNext := mkApp (mkConst ``Memory.nextIdentity) callerMem
            let some rawOwned ← proveOwnedListFresh callerMem callerNext frameOwned | continue
            let expectedTy ← withLocalDeclD `id (mkConst ``Nat) fun idVar => do
              let memTy ← mkAppM ``Membership.mem #[frameOwned, idVar]
              let leTy ← mkAppM ``LE.le #[callerNext, idVar]
              mkForallFVars #[idVar] (← mkArrow memTy leTy)
            unless ← withNewMCtxDepth (isDefEq (← inferType rawOwned) expectedTy) do continue
            let ownedFresh := mkApp2 (mkConst ``id [Level.zero]) expectedTy rawOwned
            let leaveBelow := mkApp4 (mkConst ``CIL.Safety.leaveFrame_preserves_memory_below)
              leaveFrameExpr leaveFinalMem callerNext ownedFresh
            let leaveBelowTy ← instantiateMVars (← inferType leaveBelow)
            if fallbackLeave?.isNone then
              fallbackLeave? := some
                (leaveApp, leaveFinalMem, callerMem, callerNext, leaveBelowTy, leaveBelow)
            -- Determine candidate footprints to try for `frameConfined`.
            let mut fpCandidates : Array Expr := #[]
            match desiredFp? with
            | some fp => fpCandidates := fpCandidates.push fp
            | none =>
              fpCandidates := fpCandidates.push nilFp
              -- Direct write to an old reference producing `leaveFinalMem`.
              for (_, wDst, wRef, wBytes, _) in ctx.writeEdges do
                if ← exprMemEq wDst leaveFinalMem then
                  let wRefC := cleanArgumentViewRef wRef
                  let wAlloc := mkApp (mkConst ``Reference.allocation) wRefC
                  if (← proveAllocBoundLt ctx wAlloc callerNext).isSome then
                    if let some (lenE, _) ← proveBytesLength wBytes then
                      let pair ← mkAppM ``Prod.mk #[wRefC, lenE]
                      fpCandidates := fpCandidates.push (mkListExpr entryTy #[pair] none)
                      break
              -- `CallResult` producing `leaveFinalMem`: keep old footprint entries.
              for (_, cDst, cFp, _) in ctx.confinedEdges do
                if ← exprMemEq cDst leaveFinalMem then
                  let (cItems, cTail?) ← peelListPrefix cFp
                  if cTail?.isNone && !cItems.isEmpty then
                    let mut oldItems : Array Expr := #[]
                    for item in cItems do
                      if let some #[_, _, r, _] := argumentsOf? (← whnf item) ``Prod.mk 4 then
                        if (← proveAllocBoundLt ctx
                            (mkApp (mkConst ``Reference.allocation) r) callerNext).isSome then
                          oldItems := oldItems.push item
                    if !oldItems.isEmpty then
                      fpCandidates := fpCandidates.push (mkListExpr entryTy oldItems none)
                      break
              -- Positive reads in `target` on `leaveApp` as a fallback footprint.
              let posReads ← positiveReadsFor postClauses leaveApp
              if !posReads.isEmpty then
                let mut readItems : Array Expr := #[]
                for (rRef, rWidth, _) in posReads do
                  if (← proveAllocBoundLt ctx
                      (mkApp (mkConst ``Reference.allocation) rRef) callerNext).isSome then
                    readItems := readItems.push (← mkAppM ``Prod.mk #[rRef, rWidth])
                if !readItems.isEmpty then
                  fpCandidates := fpCandidates.push (mkListExpr entryTy readItems none)
            let mut confinedHit? : Option (Expr × Expr × Expr) := none
            for candFp in fpCandidates do
              if let some confBeforeLeave ←
                  proveConfinedToFinal callerMem callerNext candFp leaveFinalMem then
                try
                  let confined ← mkAppM ``CIL.Safety.Confined.after_leaveFrame
                    #[confBeforeLeave, ownedFresh]
                  let confinedTy ← instantiateMVars (← inferType confined)
                  confinedHit? := some (candFp, confinedTy, confined)
                  break
                catch _ => pure ()
            let some (chosenFp, fcTy, fcVal) := confinedHit? | continue
            let mut primaryTargets : Array (Expr × Expr × Expr) := #[]
            let (chosenItems, _) ← peelListPrefix chosenFp
            for item in chosenItems do
              if let some #[_, _, r, w] := argumentsOf? (← whnf item) ``Prod.mk 4 then
                primaryTargets := primaryTargets.push (r, w, mkNatLit 1)
            for target in ← positiveReadsFor postClauses leaveApp do
              primaryTargets := primaryTargets.push target
            let fallbackTargets ← collectFallbackTargets leaveFinalMem
            let frameReadbacks ← deriveReadbacks leaveFinalMem (some (leaveBelow, callerNext))
              primaryTargets fallbackTargets
            return (some (leaveBelowTy, leaveBelow), frameReadbacks, some (fcTy, fcVal))
        -- Fallback for framed goals where no `frameConfined` path was found.
        if let some (leaveApp, leaveFinalMem, _, callerNext, leaveBelowTy, leaveBelow) :=
            fallbackLeave? then
          let primaryTargets ← positiveReadsFor postClauses leaveApp
          let fallbackTargets ← collectFallbackTargets leaveFinalMem
          let frameReadbacks ← deriveReadbacks leaveFinalMem (some (leaveBelow, callerNext))
            primaryTargets fallbackTargets
          return (some (leaveBelowTy, leaveBelow), frameReadbacks, none)
        -- 2. Frameless postconditions (no `leaveFrame` in `target`, e.g. `SetLimbs`,
        --    `bitwise_vector_leaf`, `sub_borrow`, or frameless forwarding variants).
        if positiveLeaves.isEmpty then
          let mut framelessCands : Array (Expr × Expr × Option Expr) := #[]
          let rec pushFrameless (arr : Array (Expr × Expr × Option Expr))
              (postM callerM : Expr) (fp? : Option Expr) :
              MetaM (Array (Expr × Expr × Option Expr)) := do
            for (pm, cm, pfp?) in arr do
              if (← exprMemEq pm postM) && (← exprMemEq cm callerM) then
                match pfp?, fp? with
                | none, none => return arr
                | some a, some b => if a == b then return arr
                | _, _ => pure ()
            return arr.push (postM, callerM, fp?)
          -- Prioritize explicit positive `Confined` obligations (empty footprints first).
          let mut reducedConfineds : Array (Expr × Expr × Expr × Bool) := #[]
          for (fp, callerExpr, afterExpr) in postClauses.confineds do
            let fpR ← reduceContractFootprint fp
            reducedConfineds := reducedConfineds.push
              (afterExpr, callerExpr, fpR, fpR.isAppOf ``List.nil)
          for (afterExpr, callerExpr, fpR, isNil) in reducedConfineds do
            if isNil then
              framelessCands ← pushFrameless framelessCands afterExpr callerExpr (some fpR)
          for (afterExpr, callerExpr, fpR, isNil) in reducedConfineds do
            if !isNil then
              framelessCands ← pushFrameless framelessCands afterExpr callerExpr (some fpR)
          for (initMem, finalMem) in postClauses.returns do
            framelessCands ← pushFrameless framelessCands finalMem initMem none
          -- Only derive readback-only frameless facts when a positive `read` in `target` is not
          -- already directly satisfied in context; skip `proveConfinedToFinal` unless `target`
          -- asks for `Confined` or `MethodContract.Returns`.
          let mut needsReadOnlyPostMem? : Option Expr := none
          if framelessCands.isEmpty && !postClauses.reads.isEmpty then
            for (rMem, rRef, rWidth, rAlign) in postClauses.reads do
              let alreadyPresent ← ctx.hyps.anyM fun (_, dt) => do
                if let some (_, lhs, rhs) := dt.eq? then
                  if let some #[hMem, hRef, hW, hA] := argumentsOf? lhs ``CIL.Safety.read 4 then
                    if (← exprMemEq hMem rMem) && (hRef == rRef) && (hW == rWidth) &&
                        (hA == rAlign) && (← whnfR rhs).isAppOfArity ``Except.ok 3 then
                      return true
                return false
              unless alreadyPresent do
                needsReadOnlyPostMem? := some rMem
                break
          -- Abstract postcondition fallback (`P stored_3` / `P called_1`) only when `target`
          -- contains an abstract predicate variable.
          if framelessCands.isEmpty && needsReadOnlyPostMem?.isNone && postHasAbstract then
            let mut abstractPostMems : Array Expr := #[]
            if let some em := endMem? then
              if match em.consumeMData with
                  | .fvar fid => target.containsFVar fid
                  | _ => false then
                abstractPostMems := abstractPostMems.push em
            if let some (_, cTy) := newestCall? then
              if let some #[_, _, _, _, _, _, _, cAfter, _] :=
                  argumentsOf? cTy ``CIL.Safety.CallResult 9 then
                if match cAfter.consumeMData with
                    | .fvar fid => target.containsFVar fid
                    | _ => false then
                  abstractPostMems := abstractPostMems.push cAfter
            for (_, wDst, _, _, _) in ctx.writeEdges.reverse do
              if match wDst.consumeMData with
                  | .fvar fid => target.containsFVar fid
                  | _ => false then
                abstractPostMems := abstractPostMems.push wDst
                break
            for pm in abstractPostMems do
              for c in sortedBaseCallers do
                unless ← exprMemEq pm c do
                  framelessCands ← pushFrameless framelessCands pm c none
          let mut firstPostMem? : Option Expr := needsReadOnlyPostMem?
          for (postMem, callerMem, desiredFp?) in framelessCands do
            if firstPostMem?.isNone then firstPostMem? := some postMem
            let callerNext := mkApp (mkConst ``Memory.nextIdentity) callerMem
            let mut fpCandidates : Array Expr := #[]
            match desiredFp? with
            | some fp => fpCandidates := fpCandidates.push fp
            | none =>
              fpCandidates := fpCandidates.push nilFp
              -- `ValidCall` outputs at `callerMem` (covers multi-limb frameless constructors).
              for (_, dt) in ctx.hyps do
                if let some #[vMem, _, vOut] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
                  if ← exprMemEq vMem callerMem then
                    let (outItems, outTail?) ← peelListPrefix vOut
                    if outTail?.isNone && !outItems.isEmpty then
                      let mut outPairs : Array Expr := #[]
                      for item in outItems do
                        if let some (_, viewed, vw) ← normalizeArgumentView? item then
                          outPairs := outPairs.push (← mkAppM ``Prod.mk #[viewed, vw])
                      if !outPairs.isEmpty then
                        fpCandidates := fpCandidates.push (mkListExpr entryTy outPairs none)
              for (_, wDst, wRef, wBytes, _) in ctx.writeEdges do
                if ← exprMemEq wDst postMem then
                  let wRefC := cleanArgumentViewRef wRef
                  if let some (lenE, _) ← proveBytesLength wBytes then
                    let pair ← mkAppM ``Prod.mk #[wRefC, lenE]
                    fpCandidates := fpCandidates.push (mkListExpr entryTy #[pair] none)
                    break
              for (_, cDst, cFp, _) in ctx.confinedEdges do
                if ← exprMemEq cDst postMem then
                  let (cItems, cTail?) ← peelListPrefix cFp
                  if cTail?.isNone && !cItems.isEmpty then
                    fpCandidates := fpCandidates.push (mkListExpr entryTy cItems none)
                    break
              let posReads ← positiveReadsFor postClauses postMem
              if !posReads.isEmpty then
                let mut readItems : Array Expr := #[]
                for (rRef, rWidth, _) in posReads do
                  readItems := readItems.push (← mkAppM ``Prod.mk #[rRef, rWidth])
                fpCandidates := fpCandidates.push (mkListExpr entryTy readItems none)
            let mut confinedHit? : Option (Expr × Expr × Expr) := none
            for candFp in fpCandidates do
              if let some confPrf ← proveConfinedToFinal callerMem callerNext candFp postMem then
                let confTy ← instantiateMVars (← inferType confPrf)
                confinedHit? := some (candFp, confTy, confPrf)
                break
            let some (chosenFp, fcTy, fcVal) := confinedHit? | continue
            let mut primaryTargets : Array (Expr × Expr × Expr) := #[]
            let (chosenItems, _) ← peelListPrefix chosenFp
            for item in chosenItems do
              if let some #[_, _, r, w] := argumentsOf? (← whnf item) ``Prod.mk 4 then
                primaryTargets := primaryTargets.push (r, w, mkNatLit 1)
            for target in ← positiveReadsFor postClauses postMem do
              primaryTargets := primaryTargets.push target
            let fallbackTargets ← collectFallbackTargets postMem
            let frameReadbacks ← deriveReadbacks postMem none primaryTargets fallbackTargets
            return (none, frameReadbacks, some (fcTy, fcVal))
          if let some postMem := firstPostMem? then
            let primaryTargets ← positiveReadsFor postClauses postMem
            let fallbackTargets ← collectFallbackTargets postMem
            let frameReadbacks ← deriveReadbacks postMem none primaryTargets fallbackTargets
            if !frameReadbacks.isEmpty then
              return (none, frameReadbacks, none)
        return (none, #[], none)
      let (frameLeaveBelow?, frameReadbacks, frameConfined?) ← findPostFacts
      if let some (fcTy, fcVal) := frameConfined? then
        if fcTy == target || (← withReducible (withNewMCtxDepth (isDefEq target fcTy))) ||
            (← withNewMCtxDepth (isDefEq target fcTy)) then
          curGoal.assign fcVal
          return none
      let tagAliasType (valType : Expr) (extraTags : Array (Name × DataValue) := #[]) : Expr :=
        let kv := extraTags.foldl (fun m (k, v) => m.insert k v)
          (KVMap.empty.insert walkTailAliasTag (.ofBool true))
        .mdata kv valType
      let assertAlias (g : MVarId) (aliasName : Name) (valType valExpr : Expr)
          (extraTags : Array (Name × DataValue) := #[]) : MetaM MVarId := g.withContext do
        let curLctx ← getLCtx
        let existing? := curLctx.findFromUserName? aliasName
        let canExpose := match existing? with
          | none => true
          | some d => isWalkTailAlias d
        unless canExpose do return g
        let g ← match existing? with
          | some d => g.tryClear d.fvarId
          | none => pure g
        let g ← g.assert aliasName (tagAliasType valType extraTags) valExpr
        let (_, g) ← g.intro1P
        return g
      let defineAlias (g : MVarId) (aliasName : Name) (valType valExpr : Expr) :
          MetaM MVarId := g.withContext do
        let curLctx ← getLCtx
        let existing? := curLctx.findFromUserName? aliasName
        let canExpose := match existing? with
          | none => true
          | some d => isWalkTailAlias d
        unless canExpose do return g
        let g ← match existing? with
          | some d => g.tryClear d.fvarId
          | none => pure g
        let g ← g.define aliasName (tagAliasType valType) valExpr
        let (_, g) ← g.intro1P
        return g
      if let some (callDecl, _) := newestCall? then
        curGoal ← assertAlias curGoal `lastCall callDecl.type callDecl.toExpr
          #[(walkTailCallIdxTag, .ofNat callDecl.index)]
      if let some (bTy, bVal) := bestBelow? then
        curGoal ← assertAlias curGoal `walkBelow bTy bVal
      if let some (cbTy, cbVal) := lastCallBelow? then
        curGoal ← assertAlias curGoal `lastCallBelow cbTy cbVal
      if let some (whTy, whVal) := walkHomes? then
        curGoal ← assertAlias curGoal `walkHomes whTy whVal
      if let some (lhTy, lhVal) := lastCallHomes? then
        curGoal ← assertAlias curGoal `lastCallHomes lhTy lhVal
      if let some (lgTy, lgVal) := lastCallGrown? then
        curGoal ← assertAlias curGoal `lastCallGrown lgTy lgVal
      if let some (lpTy, lpVal) := lastCallPost? then
        curGoal ← assertAlias curGoal `lastCallPost lpTy lpVal
      if let some (lwDecl, lwDst) := newestLocalWrite? then
        curGoal ← defineAlias curGoal `lastLocalMemory (mkConst ``Memory) lwDst
        curGoal ← assertAlias curGoal `lastLocalWrite lwDecl.type lwDecl.toExpr
      if let some (flbTy, flbVal) := frameLeaveBelow? then
        curGoal ← assertAlias curGoal `frameLeaveBelow flbTy flbVal
      if !frameReadbacks.isEmpty then
        -- Clear stale multi-output `frameReadback_*` aliases from earlier walks before asserting.
        let staleRbFVars ← curGoal.withContext do
          let mut ids : Array FVarId := #[]
          for d in ← getLCtx do
            if isWalkTailAlias d && d.userName.toString.startsWith "frameReadback_" then
              ids := ids.push d.fvarId
          pure ids
        for fid in staleRbFVars.reverse do
          curGoal ← curGoal.tryClear fid
        for idx in [:frameReadbacks.size] do
          let (frbTy, frbVal) := frameReadbacks[idx]!
          let aliasName :=
            if idx == 0 then `frameReadback else Name.mkSimple s!"frameReadback_{idx}"
          curGoal ← assertAlias curGoal aliasName frbTy frbVal
      if let some (fcTy, fcVal) := frameConfined? then
        curGoal ← assertAlias curGoal `frameConfined fcTy fcVal
      return some curGoal
    if let some nextGoal := nextGoal? then
      updatedGoals := updatedGoals.push nextGoal
  setGoals updatedGoals.toList

open Lean Elab Tactic in
/-- Prove caller confinement from the stores, writes and calls of a contract walk. -/
elab "cil_confined" : tactic => focus do
  let saved ← saveState
  exposeWalkTailNames 0 none none
  unless (← getGoals).isEmpty do
    saved.restore
    throwError "cil_confined: the context does not confine the changes to the footprint"

open Lean Elab Tactic Meta in
private def unfoldInvokeContractsIfNeeded : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if activeInvokeGoal target then
    evalTactic (← `(tactic| cil_unfold_contracts))

open Lean Elab Tactic Meta in
/-- Derive lightweight argument `form` facts for an `invoke` goal's `checkedValue` side condition
    without running full `prepareStepFacts` before frame entry. -/
def prepareEntryCheckedFacts (facts : Array Term) : TacticM (Array Term) := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some invApp := target.find? (·.isAppOfArity ``CIL.Safety.invoke 5) | return facts
  let argsList := invApp.getArg! 3
  let memory := invApp.getArg! 4
  let (argItems, _) ← peelListPrefix argsList
  let mut out := facts
  let mut seenRefs : Array Expr := #[]
  for arg in argItems do
    let a := (← whnfR arg).consumeMData
    let ref? : Option Expr ← do
      if let some #[mr] := argumentsOf? a ``Value.reference 1 then
        match argumentsOf? (← whnfR mr).consumeMData ``ManagedReference.address 1 with
        | some #[r] => pure (some r)
        | _ => pure none
      else if let some #[mr] := argumentsOf? a ``Value.readOnlyReference 1 then
        match argumentsOf? (← whnfR mr).consumeMData ``ManagedReference.address 1 with
        | some #[r] => pure (some r)
        | _ => pure none
      else pure none
    if let some r := ref? then
      if !(seenRefs.any (· == r)) then
        seenRefs := seenRefs.push r
        if let some formPrf ← deriveFormFromContext memory r then
          let nm ← mkFreshUserName `entryArgForm
          let (_, g) ← (← (← getMainGoal).assert nm (← inferType formPrf) formPrf).intro1P
          replaceMainGoal [g]
          out := out.push (mkIdent nm)
  return out

open Lean Elab Tactic Meta in
/-- Enter an `invoke` goal before running `prepareStepFacts` once at the post-entry memory,
    falling back to pre-entry `prepareStepFacts` only when entry itself needs richer evidence. -/
private def prepareContractWalk (facts : Array Term) : TacticM (Array Term) := do
  let isInvoke ← withMainContext do
    return activeInvokeGoal (← instantiateMVars (← getMainTarget))
  if !isInvoke then
    let prepared ← prepareStepFacts facts
    withMainContext <| evalTactic (← `(tactic| cil_contract_prepare [$[$prepared:term],*]))
    return prepared
  let saved ← saveState
  let entryFacts ← prepareEntryCheckedFacts facts
  withMainContext <| evalTactic (← `(tactic| cil_contract_prepare [$[$entryFacts:term],*]))
  let stillInvoke ← withMainContext do
    return activeInvokeGoal (← instantiateMVars (← getMainTarget))
  if stillInvoke then
    saved.restore
    let initialNumIndices ← withMainContext do return (← getLCtx).numIndices
    let prepared ← prepareStepFacts facts
    withMainContext <| evalTactic (← `(tactic| cil_contract_prepare [$[$prepared:term],*]))
    return ← reprepareAfterMixedEntry initialNumIndices facts prepared
  prepareStepFacts facts

open Lean Elab Tactic Meta in
/-- Execute `cil_contract_steps` on the focused goal: prepare facts, take at least one step,
    then repeat depth-first across resulting subgoals, exposing `lastCall` and `walkBelow` on
    remaining goals. -/
private def runContractSteps (facts : Array Term) (rewritePurePost : Bool := true) :
    TacticM Unit := do
  unfoldInvokeContractsIfNeeded
  let (initialNumIndices, initialMem?) ← withMainContext do
    return ((← getLCtx).numIndices, goalExecMemory? (← instantiateMVars (← getMainTarget)))
  let prepared ← prepareContractWalk facts
  let stepOnce : TacticM Unit :=
    cilContractStepNormalized prepared (rewritePurePost := rewritePurePost)
  try
    withNormalRun do
      let savedFirst ← saveState
      try
        stepOnce
      catch _ =>
        savedFirst.restore
        throwError "cil_contract_steps took no step: the method or instruction lookup, or \
          the first step, did not close; pass the lookup hypothesis, feature facts or step facts"
      let mut work ← getGoals
      let mut done : Array MVarId := #[]
      while !work.isEmpty do
        let goal :: rest := work | break
        let saved ← saveState
        try
          setGoals [goal]
          stepOnce
          work := (← getGoals) ++ rest
        catch _ =>
          saved.restore
          done := done.push goal
          work := rest
      setGoals done.toList
  catch err =>
    let diag ← cilNoCallDiagnostic
    let diagStr ← diag.toString
    if (diagStr.splitOn "missing `form").length > 1 then
      throwError diag
    throw err
  exposeWalkTailNames initialNumIndices initialMem? none

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cil_contract_steps [$facts:term,*] with $called:ident $output:ident $call:ident) =>
    focus do
      let before := (← withMainContext getLCtx).getFVarIds
      runContractSteps facts.getElems (rewritePurePost := false)
      unless ← cilNameCall before called.getId output.getId call.getId do
        throwError (← cilNoCallDiagnostic)
  | `(tactic| cil_contract_steps [$facts:term,*]) =>
    focus <| runContractSteps facts.getElems (rewritePurePost := true)
  | `(tactic| cil_contract_steps $count:num [$facts:term,*]) => do
    unfoldInvokeContractsIfNeeded
    let (initialNumIndices, initialMem?) ← withMainContext do
      return ((← getLCtx).numIndices, goalExecMemory? (← instantiateMVars (← getMainTarget)))
    let prepared ← prepareContractWalk facts.getElems
    let next ← `(tactic| cil_contract_step_normalized [$[$prepared:term],*])
    withNormalRun do
      for _ in [:count.getNat] do
        let saved ← saveState
        try
          evalTactic next
        catch _ =>
          saved.restore
          break
    exposeWalkTailNames initialNumIndices initialMem? none
  | `(tactic| cil_contract_steps [$facts:term,*] until $continuation) => do
    unfoldInvokeContractsIfNeeded
    let (initialNumIndices, initialMem?) ← withMainContext do
      return ((← getLCtx).numIndices, goalExecMemory? (← instantiateMVars (← getMainTarget)))
    let (direct, finish) ← cilContractContinuation continuation
    let closedDirect ← withMainContext do
      let saved ← saveState
      try
        evalTactic (← `(tactic| cil_strict exact $direct))
        return true
      catch _ =>
        saved.restore
        return false
    unless closedDirect do
      let prepared ← prepareContractWalk facts.getElems
      let finish ← `(tactic| cil_strict $finish)
      withMainContext <| withNormalRun do
        repeat
          if (← getGoals).isEmpty then break
          let saved ← saveState
          try
            evalTactic finish
            -- The cut invariant belongs to the caller, even when it is itself a run.
            break
          catch _ => saved.restore
          try cilContractStepNormalized prepared
          catch _ =>
            saved.restore
            break
    exposeWalkTailNames initialNumIndices initialMem? none

open Lean Elab Tactic Meta in
/-- Run `cil_contract_call` with automatic precondition discharge (leaving the precondition goal
    untouched if any conjunct remains open), fallback derivation of missing `Memory.WellFormed`
    and stack reference `form` facts (including from `LoopFrame`), and a clear diagnostic on
    failure. -/
private def cilContractCallElab (holds input : Term) (site? : Option Ident)
    (facts : Array Term) : TacticM Unit := do
  evalTactic (← `(tactic| try apply CIL.Safety.WP.adequate.mpr))
  foldActiveRunPc
  let rec tryCall (stepFacts : Array Term) : TacticM Unit := do
    match site? with
    | none =>
      evalTactic (← `(tactic| (
        cil_strict refine CIL.Safety.run_call_of_contract $holds $input
          (by cil_lookup [$[$stepFacts:term],*])
          (by cil_lookup [$[$stepFacts:term],*])
          (by cil_checked_step [$[$stepFacts:term],*]) (by rfl) ?precondition ?_
        cil_name_obligations $holds)))
    | some site =>
      evalTactic (← `(tactic| (
        cil_strict refine CIL.Safety.run_call_of_contract $holds $input
          (by cil_lookup [$[$stepFacts:term],*]) $(Lean.mkIdent (site.getId ++ `call))
          (by cil_checked_step [$[$stepFacts:term],*]) (by rfl) ?precondition ?_
        cil_name_obligations $holds)))
  let rec clearStaleCallAliases (g : MVarId) : MetaM MVarId := do
    let mut cur := g
    for aliasName in #[`lastCallPost, `lastCallGrown, `lastCallHomes,
        `lastCallBelow, `lastCall] do
      cur ← cur.withContext do
        match (← getLCtx).findFromUserName? aliasName with
        | some d => if isWalkTailAlias d then cur.tryClear d.fvarId else pure cur
        | none => pure cur
    return cur
  let rec dischargeAfterCall (stepFacts : Array Term) : TacticM Unit := do
    let permitted :: rest ← getGoals | return
    let remainingPre ← dischargePreconditionGoal permitted none stepFacts
    let rest' ← match rest with
      | cont :: tail => pure ((← clearStaleCallAliases cont) :: tail)
      | [] => pure []
    if remainingPre.isEmpty then
      setGoals rest'
    else
      setGoals (permitted :: rest')
  let saved ← saveState
  try
    tryCall facts
    dischargeAfterCall facts
    return
  catch firstErr =>
    saved.restore
    -- Retry with any `Memory.WellFormed` and stack reference `form` facts derivable from context
    -- (such as `LoopFrame.wellFormed`, `ValidCall`, `WritableHomes`, or `read`/`access`).
    let retryResult ← withMainContext do
      let target ← instantiateMVars (← getMainTarget)
      let some runApp := target.find? (·.isAppOfArity ``CIL.Safety.run 8) | return false
      let args := runApp.getAppArgs
      let stackExpr := args[6]!
      let memory := args[7]!
      let mut extraFacts : Array Term := #[]
      let ctx ← collectMemoryContext
      let hasDirectFormed ← (← getLCtx).anyM fun d => do
        if d.isImplementationDetail then return false
        let dt := (← instantiateMVars d.type).consumeMData
        if dt.isAppOfArity ``Memory.WellFormed 1 then
          exprMemEq dt.appArg! memory
        else return false
      if !hasDirectFormed then
        if let some fProof ← ctx.findFormed? memory then
          extraFacts := extraFacts.push (← Term.exprToSyntax fProof)
      let stackEntries ← try listEntries stackExpr catch _ => pure #[]
      for (_, val) in stackEntries do
        let valW ← whnf val
        let addrOpt? :=
          (argumentsOf? valW ``Value.reference 1).bind (·[0]?) <|>
          (argumentsOf? valW ``Value.readOnlyReference 1).bind (·[0]?)
        let some addrExpr := addrOpt? | continue
        let some #[refExpr] := argumentsOf? (← whnf addrExpr) ``ManagedReference.address 1
          | continue
        if let some formProof ← deriveFormFromContext memory refExpr then
          extraFacts := extraFacts.push (← Term.exprToSyntax formProof)
      if extraFacts.isEmpty then return false
      let savedRetry ← saveState
      try
        tryCall (facts ++ extraFacts)
        dischargeAfterCall (facts ++ extraFacts)
        return true
      catch _ =>
        savedRetry.restore
        return false
    if retryResult then return
    -- Diagnose why the call did not compose instead of leaking raw `` `simp` made no progress ``.
    withMainContext do
      let target ← instantiateMVars (← getMainTarget)
      let some runApp := target.find? (·.isAppOfArity ``CIL.Safety.run 8)
        | throwError "cil_contract_call: expected a `run` goal{← obligationNote}"
      let args := runApp.getAppArgs
      let program := args[0]!
      let methodIdx := args[2]!
      let pcExpr := args[3]!
      let stackExpr := args[6]!
      let memory := args[7]!
      let pcMsg : MessageData := match ← (Meta.evalNat pcExpr).run with
        | some pc => m!"{pc}"
        | none => m!"{pcExpr}"
      let op? : Option Expr ← try
          let lookup ← mkAppM ``GetElem?.getElem? #[program, methodIdx]
          let body? : Option Expr ← match argumentsOf? (← whnf lookup) ``Option.some 2 with
            | some #[_, b] => pure (some b)
            | _ => do
              let mut foundBody : Option Expr := none
              for d in ← getLCtx do
                if d.isImplementationDetail then continue
                if let some (_, l, r) := (← instantiateMVars d.type).consumeMData.eq? then
                  if ← withNewMCtxDepth (isDefEq l lookup) then
                    if let some #[_, b] := argumentsOf? (← whnfR r) ``Option.some 2 then
                      foundBody := some b; break
              pure foundBody
          let some body := body? | pure none
          let code ← mkAppM ``CIL.Method.code #[body]
          let instr ← mkAppM ``GetElem?.getElem? #[code, pcExpr]
          match argumentsOf? (← whnf instr) ``Option.some 2 with
          | some #[_, op] => pure (some op)
          | _ => do
            let mut foundOp : Option Expr := none
            for d in ← getLCtx do
              if d.isImplementationDetail then continue
              if let some (_, l, r) := (← instantiateMVars d.type).consumeMData.eq? then
                if ← withNewMCtxDepth (isDefEq l instr) then
                  if let some #[_, op] := argumentsOf? (← whnfR r) ``Option.some 2 then
                    foundOp := some op; break
            pure foundOp
        catch _ => pure none
      let mut hints : Array MessageData := #[]
      if let some op := op? then
        let opName := op.getAppFn.constName?.getD .anonymous
        unless callsCallee opName do
          throwError "cil_contract_call: pc {pcMsg} is `{op}`, not a call instruction"
      let ctx ← collectMemoryContext
      let hasFormed := (← ctx.findFormed? memory).isSome
      if !hasFormed then
        hints := hints.push m!"no `{memory}.WellFormed` hypothesis (or `LoopFrame`/`ValidCall`) \
          is in scope"
      let stackEntries ← try listEntries stackExpr catch _ => pure #[]
      for (_, val) in stackEntries do
        let valW ← whnf val
        let addrOpt? :=
          (argumentsOf? valW ``Value.reference 1).bind (·[0]?) <|>
          (argumentsOf? valW ``Value.readOnlyReference 1).bind (·[0]?)
        let some addrExpr := addrOpt? | continue
        let some #[refExpr] := argumentsOf? (← whnf addrExpr) ``ManagedReference.address 1
          | continue
        let hasForm ← (← getLCtx).anyM fun d => do
          if d.isImplementationDetail then return false
          let some (_, lhs, rhs) := (← instantiateMVars d.type).consumeMData.eq? | return false
          let some #[m, r] := argumentsOf? lhs ``CIL.Safety.form 2 | return false
          return (← exprMemEq m memory) &&
            (← withNewMCtxDepth (isDefEq r refExpr)) &&
            (← whnfR rhs).isAppOfArity ``Except.ok 3
        if !hasForm && (← deriveFormFromContext memory refExpr).isNone then
          hints := hints.push m!"missing `form {memory} {refExpr} = .ok {refExpr}`"
      let opPart := match op? with
        | some op => m!" ({op})"
        | none => m!""
      let hintPart := if hints.isEmpty then
          m!"; check the callee link at pc {pcMsg}, contract input encoding, and supplied facts \
            ({firstErr.toMessageData})"
        else
          m!"; {MessageData.joinSep hints.toList "; "} ({firstErr.toMessageData})"
      throwError "cil_contract_call: failed at pc {pcMsg}{opPart}{hintPart}"

/-- Apply a proved contract at the fetched call, optionally checked against a `bind_call`
    site: automatically discharges `precondition` when derivable from the context and supplied
    facts, leaving any unproved `precondition` before the continuation over the callee's final
    memory, typed output and `CallResult`. With `with called output call`, also introduces the
    continuation and refreshes `lastCall*` walk-tail aliases immediately. -/
syntax "cil_contract_call" term:max term:max (" at " ident)? "[" term,* "]"
  (" with " ident ident ident)? : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_contract_call $holds $input $[at $site:ident]? [$facts:term,*]
        $[with $called:ident $output:ident $call:ident]?) => do
    let (initIdx, initMem?) ← withMainContext do
      return ((← getLCtx).numIndices, goalExecMemory? (← instantiateMVars (← getMainTarget)))
    cilContractCallElab holds input site facts.getElems
    if let (some called, some output, some call) := (called, output, call) then
      let goals ← getGoals
      let mut out : List MVarId := []
      let mut introduced := false
      for g in goals do
        let tag ← g.getTag
        if !introduced && tag != `precondition && tag.getRoot != `precondition then
          introduced := true
          let rem ← Tactic.run g do
            evalTactic (← `(tactic| intro $called:ident $output:ident $call:ident))
            exposeWalkTailNames initIdx initMem? none
          out := out ++ rem
        else
          out := out ++ [g]
      setGoals out

/-- `cil_contract_call` through `run_call_of_contract_formed`: leaves the `precondition`,
    the caller memory's `wellFormed`, then the continuation, which also takes the call's
    `FrameInvariants`. -/
syntax "cil_formed_call" term:max term:max (" at " ident)? "[" term,* "]" : tactic

macro_rules
  | `(tactic| cil_formed_call $holds $input [$facts:term,*]) =>
  `(tactic| (
    try apply CIL.Safety.WP.adequate.mpr
    refine CIL.Safety.run_call_of_contract_formed $holds $input
      (by cil_lookup [$[$facts:term],*])
      (by cil_lookup [$[$facts:term],*])
      (by cil_checked_step [$[$facts:term],*]) (by rfl) ?precondition ?wellFormed ?_
    cil_name_obligations $holds))
  | `(tactic| cil_formed_call $holds $input at $site:ident [$facts:term,*]) =>
  `(tactic| (
    try apply CIL.Safety.WP.adequate.mpr
    refine CIL.Safety.run_call_of_contract_formed $holds $input
      (by cil_lookup [$[$facts:term],*]) $(Lean.mkIdent (site.getId ++ `call))
      (by cil_checked_step [$[$facts:term],*]) (by rfl) ?precondition ?wellFormed ?_
    cil_name_obligations $holds))

/-- Encoding zero yields one zero byte per position. -/
theorem numberBytes_zero_eq_replicate (width : Nat) :
    numberBytes 0 width = List.replicate width 0 := by
  simp [numberBytes, List.map_const']

#print axioms numberBytes_zero_eq_replicate

/-- A packed vector stores its low lane first, in the same order as four scalar writes. -/
theorem numberBytes_pack256 (low second third high : CIL.W64) :
    numberBytes (CIL.Vector.pack256 low second third high).toNat 32 =
      numberBytes (high ++ third ++ second ++ low).toNat 32 := by
  rw [CIL.Vector.pack256_eq_append]
#print axioms numberBytes_pack256

/-- Concatenating two bitvectors shifts the high word left by the low word's bit width. -/
theorem toNat_append_mul {m n : Nat} (high : BitVec m) (low : BitVec n) :
    (high ++ low).toNat = high.toNat * 2 ^ n + low.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]

#print axioms toNat_append_mul

/-- Close a contract return goal with `frameConfined` (or an explicit confinement proof), unfold
    contract and consumer `Prop` postcondition definitions, and close the postcondition when
    `frameReadback` / `frameReadback_*` (including tiled `numberBytes` readbacks via
    `numberBytes_bitvec_append`), `True`, or a bounded `rfl` closes it. A bounded `simp only`
    on payloads also handles packed vectors and closed conditionals. With explicit hints,
    `using [h1, h2, ...]` tries them first and leaves any unproved conjuncts as goals. -/
syntax "cil_contract_returns" (ppSpace colGt term:max)?
  (ppSpace "using" ppSpace "[" term,* "]")? : tactic

open Lean Meta in
/-- Unfold up to `fuel` layers of non-CIL consumer `Prop` definitions on a postcondition target,
    stopping at connectives, equalities, and framework predicates. -/
private partial def unfoldConsumerPostDefs (target : Expr) (fuel : Nat := 4) : MetaM Expr := do
  let cur := (← instantiateMVars target).consumeMData
  if fuel == 0 then return cur
  if cur.isConstOf ``True || cur.isConstOf ``False || cur.isAppOf ``And || cur.isAppOf ``Eq ||
      cur.isAppOf ``Exists || cur.isAppOf ``Or || cur.isAppOf ``Not || cur.isAppOf ``Iff ||
      cur.isAppOf ``ite || cur.isAppOf ``dite || cur.isForall then
    return cur
  let some head := cur.getAppFn.constName? | return cur
  let root := head.getRoot
  if root == `CIL || root == `Init || root == `Std || root == `Lean ||
      head == ``LE.le || head == ``LT.lt || head == ``GE.ge || head == ``GT.gt ||
      head == ``Ne || head == ``Decidable.decide then
    return cur
  let env ← getEnv
  let some (.defnInfo _) := env.find? head | return cur
  let some unfolded ← unfoldDefinition? cur | return cur
  let unfolded := unfolded.headBeta.consumeMData
  if unfolded == cur then return cur
  unfoldConsumerPostDefs unfolded (fuel - 1)

open Lean Meta in
/-- Fold a nested `++` chain of `numberBytes x.toNat w` (with `x : BitVec (8 * w)`) into a single
    `numberBytes folded.toNat totalW` via `List.append_assoc` and
    `CIL.Safety.numberBytes_bitvec_append`. By default (`rightToLeft := true`) folds right-to-left
    to produce left-associated `((x_k ++ x_{k-1}) ++ ...) ++ x_0` matching Lean's `infixl` `++`;
    with `rightToLeft := false` produces right-associated `x_k ++ (x_{k-1} ++ ... ++ x_0)`. -/
private partial def foldTiledNumberBytes? (bytesExpr : Expr) (rightToLeft : Bool := true) :
    MetaM (Option (Expr × Expr)) := do
  let byteTy := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let listByteTy := mkApp (mkConst ``List [Level.zero]) byteTy
  let appendExpr (a b : Expr) : MetaM Expr := mkAppM ``HAppend.hAppend #[a, b]
  let appendLeftFn (a : Expr) : MetaM Expr :=
    withLocalDeclD `y listByteTy fun y => do mkLambdaFVars #[y] (← appendExpr a y)
  let appendRightFn (b : Expr) : MetaM Expr :=
    withLocalDeclD `x listByteTy fun x => do mkLambdaFVars #[x] (← appendExpr x b)
  let splitAppend? (e : Expr) : Option (Expr × Expr) :=
    let c := e.consumeMData
    if let some #[_, _, _, _, l, r] := argumentsOf? c ``HAppend.hAppend 6 then some (l, r)
    else if let some #[_, l, r] := argumentsOf? c ``List.append 3 then some (l, r)
    else none
  let c0 := bytesExpr.consumeMData
  if (splitAppend? c0).isNone then return none
  -- Check leaves before building proofs so non-tiled `++` expressions exit in O(1).
  let rec collectLeaves (e : Expr) (acc : Array Expr) : Array Expr :=
    match splitAppend? e with
    | some (l, r) => collectLeaves r (collectLeaves l acc)
    | none => acc.push e.consumeMData
  let rawLeaves := collectLeaves c0 #[]
  if rawLeaves.size < 2 then return none
  let mut parsed : Array (Expr × Nat) := #[]
  for leaf in rawLeaves do
    let some #[numExpr, wExpr] := argumentsOf? leaf ``CIL.Safety.numberBytes 2 | return none
    let some wNat ← getNatValue? (← whnf wExpr) | return none
    if wNat == 0 then return none
    let some #[bvWidthExpr, bvExpr] := argumentsOf? numExpr.consumeMData ``BitVec.toNat 2
      | return none
    let some bvWidth ← getNatValue? (← whnf bvWidthExpr) | return none
    if bvWidth != 8 * wNat then return none
    parsed := parsed.push (bvExpr, wNat)
  let saved ← saveState
  try
    if !rightToLeft then
      -- Flatten to left-associated `(((b0 ++ b1) ++ b2) ++ ... ++ bk)`.
      let rec appendLeftAssoc (lExpr ys : Expr) : MetaM (Expr × Expr) := do
        match splitAppend? ys with
        | some (a, bs) =>
          let step0 ← mkEqSymm (← mkAppM ``List.append_assoc #[lExpr, a, bs])
          let la ← appendExpr lExpr a
          let (res, step1) ← appendLeftAssoc la bs
          return (res, ← mkEqTrans step0 step1)
        | none =>
          let rhs ← appendExpr lExpr ys
          return (rhs, ← mkEqRefl rhs)
      let rec buildLeftFlat (e : Expr) : MetaM (Expr × Expr) := do
        match splitAppend? e with
        | some (l, r) =>
          let (lL, lEq) ← buildLeftFlat l
          let (rL, rEq) ← buildLeftFlat r
          let step1 ← mkCongrArg (← appendLeftFn l) rEq
          let step0 ← mkCongrArg (← appendRightFn rL) lEq
          let lrEq ← mkEqTrans step1 step0
          let (comb, assocEq) ← appendLeftAssoc lL rL
          return (comb, ← mkEqTrans lrEq assocEq)
        | none =>
          let c := e.consumeMData
          return (c, ← mkEqRefl c)
      let (_, flatEq) ← buildLeftFlat c0
      let mut curBv := parsed[0]!.1
      let mut curW := parsed[0]!.2
      let mut curExpr := rawLeaves[0]!
      let mut curEq ← mkEqRefl curExpr
      for i in [1:parsed.size] do
        let (highBv, highW) := parsed[i]!
        let highLeaf := rawLeaves[i]!
        let congrStep ← mkCongrArg (← appendRightFn highLeaf) curEq
        let combineStep := mkApp4 (mkConst ``CIL.Safety.numberBytes_bitvec_append)
          (mkNatLit curW) (mkNatLit highW) curBv highBv
        let nextBv ← mkAppM ``HAppend.hAppend #[highBv, curBv]
        let nextW := curW + highW
        let nextExpr := mkApp2 (mkConst ``CIL.Safety.numberBytes)
          (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit (8 * nextW)) nextBv) (mkNatLit nextW)
        let combineTyped := mkApp2 (mkConst ``id [Level.zero])
          (← mkEq (← appendExpr curExpr highLeaf) nextExpr) combineStep
        curEq ← mkEqTrans congrStep combineTyped
        curBv := nextBv
        curW := nextW
        curExpr := nextExpr
      let totalEq ← mkEqTrans flatEq curEq
      return some (curExpr, totalEq)
    else
      -- Flatten to right-associated `(b0 ++ (b1 ++ ... ++ bk))`.
      let rec appendRightAssoc (xs rExpr : Expr) : MetaM (Expr × Expr) := do
        match splitAppend? xs with
        | some (a, bs) =>
          let (inner, innerEq) ← appendRightAssoc bs rExpr
          let assocEq ← mkAppM ``List.append_assoc #[a, bs, rExpr]
          let stepEq ← mkCongrArg (← appendLeftFn a) innerEq
          let rhs ← appendExpr a inner
          return (rhs, ← mkEqTrans assocEq stepEq)
        | none =>
          let rhs ← appendExpr xs rExpr
          return (rhs, ← mkEqRefl rhs)
      let rec buildRightFlat (e : Expr) : MetaM (Expr × Expr) := do
        match splitAppend? e with
        | some (l, r) =>
          let (lR, lEq) ← buildRightFlat l
          let (rR, rEq) ← buildRightFlat r
          let step1 ← mkCongrArg (← appendLeftFn l) rEq
          let step0 ← mkCongrArg (← appendRightFn rR) lEq
          let lrEq ← mkEqTrans step1 step0
          let (comb, assocEq) ← appendRightAssoc lR rR
          return (comb, ← mkEqTrans lrEq assocEq)
        | none =>
          let c := e.consumeMData
          return (c, ← mkEqRefl c)
      let (_, flatEq) ← buildRightFlat c0
      let lastIdx := parsed.size - 1
      let mut curBv := parsed[lastIdx]!.1
      let mut curW := parsed[lastIdx]!.2
      let mut curExpr := rawLeaves[lastIdx]!
      let mut curEq ← mkEqRefl curExpr
      for rev in [:lastIdx] do
        let i := lastIdx - 1 - rev
        let (lowBv, lowW) := parsed[i]!
        let lowLeaf := rawLeaves[i]!
        let congrStep ← mkCongrArg (← appendLeftFn lowLeaf) curEq
        let combineStep := mkApp4 (mkConst ``CIL.Safety.numberBytes_bitvec_append)
          (mkNatLit lowW) (mkNatLit curW) lowBv curBv
        let nextBv ← mkAppM ``HAppend.hAppend #[curBv, lowBv]
        let nextW := lowW + curW
        let nextExpr := mkApp2 (mkConst ``CIL.Safety.numberBytes)
          (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit (8 * nextW)) nextBv) (mkNatLit nextW)
        let combineTyped := mkApp2 (mkConst ``id [Level.zero])
          (← mkEq (← appendExpr lowLeaf curExpr) nextExpr) combineStep
        curEq ← mkEqTrans congrStep combineTyped
        curBv := nextBv
        curW := nextW
        curExpr := nextExpr
      let totalEq ← mkEqTrans flatEq curEq
      return some (curExpr, totalEq)
  catch _ =>
    saved.restore
    return none

open Lean Elab Tactic Meta in
/-- Match a tiled `actualBytes` expression against `expectedBytes`, returning a proof of
    `actualBytes = expectedBytes` when right-to-left folding (`((x_k ++ x_{k-1}) ++ ...)`),
    left-to-right folding (`x_k ++ (x_{k-1} ++ ...)`), or arithmetic `toNat_append_mul` + `omega`
    (for non-`HAppend` consumer `numberBytes` wrappers) closes the equality. -/
private def tryMatchTiledNumberBytes? (actualBytes expectedBytes : Expr) :
    TacticM (Option Expr) := do
  let rec boundedDefEqPost (l r : Expr) : MetaM Bool := do
    let savedDef ← saveState
    tryCatchRuntimeEx
      (withTheReader Core.Context
        (fun ctx => { ctx with
          maxHeartbeats := if ctx.maxHeartbeats == 0 then 5000000
            else min ctx.maxHeartbeats 5000000 }) do
        Core.withCurrHeartbeats do
          withNewMCtxDepth (isDefEq l r))
      (fun _ => do
        savedDef.restore
        pure false)
  let eqGoal ← mkEq actualBytes expectedBytes
  let some (foldedR, foldEqR) ← foldTiledNumberBytes? actualBytes true | return none
  if (← checkEqBounded foldedR expectedBytes).isNone then
    if ← boundedDefEqPost foldedR expectedBytes then
      return some (mkApp2 (mkConst ``id [Level.zero]) eqGoal foldEqR)
  if let some (foldedL, foldEqL) ← foldTiledNumberBytes? actualBytes false then
    if (← checkEqBounded foldedL expectedBytes).isNone then
      if ← boundedDefEqPost foldedL expectedBytes then
        return some (mkApp2 (mkConst ``id [Level.zero]) eqGoal foldEqL)
  -- Fallback for consumer `words` defined arithmetically (`u0.toNat + u1.toNat * 2^64 + ...`):
  -- unfold up to 4 non-CIL wrapper layers on `expectedBytes` to reach `numberBytes expNum expW`.
  let rec unfoldToNumberBytes : Expr → Nat → MetaM Expr
    | e, 0 => return e.consumeMData
    | e, fuel + 1 => do
      let c := e.consumeMData
      if c.isAppOfArity ``CIL.Safety.numberBytes 2 then return c
      let some nm := c.getAppFn.constName? | return c
      if nm.getRoot == `CIL || nm.getRoot == `BitVec || nm.getRoot == `List then return c
      let some (.defnInfo info) := (← getEnv).find? nm | return c
      if info.value.getUsedConstants.contains nm then return c
      let some u ← unfoldDefinition? c | return c
      unfoldToNumberBytes u.headBeta fuel
  let expUnfolded ← unfoldToNumberBytes expectedBytes 4
  if let (some #[fNum, fW], some #[eNumRaw, eW]) :=
      (argumentsOf? foldedR.consumeMData ``CIL.Safety.numberBytes 2,
       argumentsOf? expUnfolded ``CIL.Safety.numberBytes 2) then
    let rec unfoldConsumerNum : Expr → Nat → MetaM Expr
      | e, 0 => return e.consumeMData
      | e, fuel + 1 => do
        let c := e.consumeMData
        let some nm := c.getAppFn.constName? | return c
        if [`CIL, `BitVec, `Nat, `Int, `HAdd, `HSub, `HMul, `HDiv, `HMod, `HPow,
            `HShiftLeft, `HShiftRight, `HAnd, `HOr, `HXor, `OfNat].contains nm.getRoot then
          return c
        let some (.defnInfo info) := (← getEnv).find? nm | return c
        if info.value.getUsedConstants.contains nm then return c
        let some u ← unfoldDefinition? c | return c
        unfoldConsumerNum u.headBeta fuel
    let eNum ← unfoldConsumerNum eNumRaw 4
    -- Skip arithmetic fallback when `eNum` is already `BitVec.toNat (HAppend.hAppend ...)`:
    -- if both associativities above failed, it is a genuine limb mismatch.
    let isAppendBv := match argumentsOf? eNum ``BitVec.toNat 2 with
      | some #[_, bv] => bv.consumeMData.isAppOf ``HAppend.hAppend
      | _ => false
    if !isAppendBv && (fW == eW || (← withReducible (withNewMCtxDepth (isDefEq fW eW)))) then
      let savedArith ← saveState
      let numEqTy ← mkEq fNum eNum
      let numMVar ← mkFreshExprMVar (some numEqTy)
      let ok ← tryCatchRuntimeEx
        (withTheReader Core.Context
          (fun ctx => { ctx with
            maxHeartbeats := if ctx.maxHeartbeats == 0 then 2000000
              else min ctx.maxHeartbeats 2000000 }) do
          Core.withCurrHeartbeats do
            let rem ← Tactic.run numMVar.mvarId! do
              evalTactic (← `(tactic| (
                simp only [CIL.Safety.toNat_append_mul, BitVec.toNat_ofNat]
                omega)))
            return rem.isEmpty)
        (fun _ => pure false)
      if ok then
        try
          let numPrf ← instantiateMVars numMVar
          let nbFn ← withLocalDeclD `n (mkConst ``Nat) fun nVar =>
            mkLambdaFVars #[nVar] (mkApp2 (mkConst ``CIL.Safety.numberBytes) nVar fW)
          let nbEq ← mkCongrArg nbFn numPrf
          let totalEq ← mkEqTrans foldEqR nbEq
          return some (mkApp2 (mkConst ``id [Level.zero]) eqGoal totalEq)
        catch _ => savedArith.restore
      else
        savedArith.restore
  return none

open Lean Meta in
/-- Build a proof of `actual = expected` when both are zero-buffer encodings (`numberBytes 0 w`
    and `List.replicate w 0`), without spending the definitional-equality budget. -/
private def tryZeroBufferEq? (actual expected : Expr) : MetaM (Option Expr) := do
  let a := actual.consumeMData
  let b := expected.consumeMData
  let goalTy ← mkEq a b
  if a.isAppOfArity ``CIL.Safety.numberBytes 2 && b.isAppOf ``List.replicate then
    let proof := mkApp (mkConst ``CIL.Safety.numberBytes_zero_eq_replicate) a.appArg!
    if (← inferType proof) == goalTy then return some proof
  if a.isAppOf ``List.replicate && b.isAppOfArity ``CIL.Safety.numberBytes 2 then
    let proof ← mkEqSymm (mkApp (mkConst ``CIL.Safety.numberBytes_zero_eq_replicate) b.appArg!)
    if (← inferType proof) == goalTy then return some proof
  return none

open Lean Elab Tactic Meta in
/-- Try to build a proof of `target` from `readbacks`, `True.intro`, bounded `rfl`, tiled
    `numberBytes` folding, or an all-or-nothing conjunction of those; returns `none` without
    mutating state on failure. -/
private partial def tryCloseReturnPostTerm (readbacks : Array (Expr × Expr)) (target : Expr)
    (unfoldFuel : Nat := 4) : TacticM (Option Expr) := do
  let t := (← instantiateMVars target).consumeMData
  if t.isConstOf ``True then
    return some (mkConst ``True.intro)
  let rec boundedDefEqPost (l r : Expr) : MetaM Bool := do
    let savedDef ← saveState
    tryCatchRuntimeEx
      (withTheReader Core.Context
        (fun ctx => { ctx with
          maxHeartbeats := if ctx.maxHeartbeats == 0 then 5000000
            else min ctx.maxHeartbeats 5000000 }) do
        Core.withCurrHeartbeats do
          withNewMCtxDepth (isDefEq l r))
      (fun _ => do
        savedDef.restore
        pure false)
  for (dExpr, dTy) in readbacks do
    if dTy == t || (← withReducible (withNewMCtxDepth (isDefEq dTy t))) then
      return some dExpr
    if let (some (_, dLhs, dRhs), some (_, tLhs, tRhs)) := (dTy.eq?, t.eq?) then
      if ← withReducible (withNewMCtxDepth (isDefEq dLhs tLhs)) then
        if (← checkEqBounded dRhs tRhs).isNone then
          if ← boundedDefEqPost dRhs tRhs then
            return some (mkApp2 (mkConst ``id [Level.zero]) t dExpr)
        if let (some #[_, _, actualBytes], some #[_, _, expectedBytes]) :=
            (argumentsOf? dRhs.consumeMData ``Except.ok 3,
             argumentsOf? tRhs.consumeMData ``Except.ok 3) then
          if let some zEq ← tryZeroBufferEq? actualBytes expectedBytes then
            try
              let okFn := mkApp2 (mkConst ``Except.ok [Level.zero, Level.zero])
                (mkConst ``CIL.Safety.Fault) (← inferType actualBytes)
              let okEq ← mkCongrArg okFn zEq
              let trans ← mkEqTrans dExpr okEq
              return some (mkApp2 (mkConst ``id [Level.zero]) t trans)
            catch _ => pure ()
          if let some tiledEq ← tryMatchTiledNumberBytes? actualBytes expectedBytes then
            try
              let okFn := mkApp2 (mkConst ``Except.ok [Level.zero, Level.zero])
                (mkConst ``CIL.Safety.Fault) (← inferType actualBytes)
              let okEq ← mkCongrArg okFn tiledEq
              let trans ← mkEqTrans dExpr okEq
              return some (mkApp2 (mkConst ``id [Level.zero]) t trans)
            catch _ => pure ()
  if let some (_, lhs, rhs) := t.eq? then
    let lhsC := lhs.consumeMData
    let rhsC := rhs.consumeMData
    if let some zEq ← tryZeroBufferEq? lhsC rhsC then
      return some zEq
    let isNonReflRead :=
      (lhsC.isAppOf ``CIL.Safety.read && rhsC.isAppOf ``Except.ok) ||
      (rhsC.isAppOf ``CIL.Safety.read && lhsC.isAppOf ``Except.ok)
    if lhsC == rhsC then
      return some (← mkEqRefl lhsC)
    if !isNonReflRead then
      let savedEq ← saveState
      if lhsC.isMVar || rhsC.isMVar then
        if ← isDefEq lhsC rhsC then
          return some (← mkEqRefl (← instantiateMVars lhsC))
        savedEq.restore
      else if ← withReducible (withNewMCtxDepth (isDefEq lhsC rhsC)) then
        return some (← mkEqRefl lhsC)
      else
        savedEq.restore
        -- Guard `.default` `rfl` with `checkEqBounded` and a tight heartbeat cap so large
        -- mismatched arithmetic terms never stall.
        if (← checkEqBounded lhsC rhsC).isNone then
          if ← boundedDefEqPost lhsC rhsC then
            return some (← mkEqRefl lhsC)
        if let some tiledEq ← tryMatchTiledNumberBytes? lhsC rhsC then
          return some (mkApp2 (mkConst ``id [Level.zero]) t tiledEq)
  if let some #[l, r] := argumentsOf? t ``And 2 then
    let savedAnd ← saveState
    if let some lPrf ← tryCloseReturnPostTerm readbacks l unfoldFuel then
      if let some rPrf ← tryCloseReturnPostTerm readbacks r unfoldFuel then
        return some (mkApp4 (mkConst ``And.intro) l r lPrf rPrf)
    savedAnd.restore
    return none
  if unfoldFuel > 0 then
    let unfolded ← unfoldConsumerPostDefs t 1
    if unfolded != t then
      if let some prf ← tryCloseReturnPostTerm readbacks unfolded (unfoldFuel - 1) then
        return some (mkApp2 (mkConst ``id [Level.zero]) t prf)
  return none

open Lean Elab Tactic Meta in
/-- The same rewrites apply to every output of a return. Splitting a conjunction introduces
    no new hypotheses, so local hints keep their meaning in every child. -/
private def returnRewrites (hints : Array Term) : TacticM (Simp.Context × Simp.SimprocsArray) := do
  let mut rules : Array Term := hints ++ #[
    mkCIdent ``CIL.Safety.numberBytes_pack256,
    mkCIdent ``CIL.Safety.numberBytes_bitvec_append,
    mkCIdent ``CIL.Safety.numberBytes_zero_eq_replicate,
    mkCIdent ``List.append_assoc]
  if (← getEnv).contains `CIL.Safety.ArgumentView.ofNat_byteNumber_eq_word then
    rules := rules.push (mkCIdent `CIL.Safety.ArgumentView.ofNat_byteNumber_eq_word)
  let { ctx, simprocs, .. } ← mkSimpContext (← `(tactic| simp only [$[$rules:term],*]))
    (eraseLocal := false)
  return (ctx, simprocs)

open Lean Elab Tactic Meta in
/-- Split a postcondition and simplify each payload with the supplied rewrites. A conjunct
    outside the simplifier's reach can still close by direct readback or arithmetic folding. -/
private partial def closeReturnPostWithHints (readbacks : Array (Expr × Expr))
    (rules : Simp.Context × Simp.SimprocsArray) (goal : MVarId) : TacticM (List MVarId) := do
  let (goal, target) ← goal.withContext do
    let raw ← instantiateMVars (← goal.getType)
    let body ← unfoldConsumerPostDefs raw
    let unfolded := if body == raw then raw else cleanProdProjs body
    if unfolded != raw then
      let g' ← goal.replaceTargetDefEq unfolded
      pure (g', unfolded)
    else
      pure (goal, raw)
  let t := target.consumeMData
  if let some #[left, right] := argumentsOf? t ``And 2 then
    let (first, rest) ← goal.withContext do
      let first ← mkFreshExprSyntheticOpaqueMVar left (← goal.getTag)
      let rest ← mkFreshExprSyntheticOpaqueMVar right (← goal.getTag)
      goal.assign (mkApp4 (mkConst ``And.intro) left right first rest)
      return (first.mvarId!, rest.mvarId!)
    let remaining ← closeReturnPostWithHints readbacks rules first
    return remaining ++ (← closeReturnPostWithHints readbacks rules rest)
  -- Reduce a `read ... = .ok expected` conjunct with a matching `frameReadback*` to a pure
  -- payload equality so `simp only` never traverses `read`, `Memory`, or `leaveFrame`.
  let payload? ← goal.withContext do
    if let some (_, tLhs, tRhs) := t.eq? then
      if let some #[_, _, expectedBytes] := argumentsOf? tRhs.consumeMData ``Except.ok 3 then
        for (dExpr, dTy) in readbacks do
          let some (_, dLhs, dRhs) := dTy.eq? | continue
          unless ← withReducible (withNewMCtxDepth (isDefEq dLhs tLhs)) do continue
          let some #[_, _, actualBytes] := argumentsOf? dRhs.consumeMData ``Except.ok 3 | continue
          let saved ← saveState
          try
            let (baseActual, baseEq) ← match ← foldTiledNumberBytes? actualBytes with
              | some (folded, foldEq) =>
                let okFn := mkApp2 (mkConst ``Except.ok [Level.zero, Level.zero])
                  (mkConst ``CIL.Safety.Fault) (← inferType actualBytes)
                let okEq ← mkCongrArg okFn foldEq
                pure (folded, ← mkEqTrans dExpr okEq)
              | none => pure (actualBytes, dExpr)
            let eqTy ← mkEq baseActual expectedBytes
            let subMVar ← mkFreshExprMVar (some eqTy)
            let okFn := mkApp2 (mkConst ``Except.ok [Level.zero, Level.zero])
              (mkConst ``CIL.Safety.Fault) (← inferType baseActual)
            let okSub ← mkCongrArg okFn subMVar
            let fullPrf ← mkEqTrans baseEq okSub
            return some (subMVar.mvarId!, mkApp2 (mkConst ``id [Level.zero]) t fullPrf)
          catch _ => saved.restore
    return none
  let workGoal := (payload?.map Prod.fst).getD goal
  let savedSimp ← saveState
  let closed ← tryCatchRuntimeEx
    (withTheReader Core.Context
      (fun ctx => { ctx with
        maxHeartbeats := if ctx.maxHeartbeats == 0 then 2000000
          else min ctx.maxHeartbeats 2000000 }) do
      Core.withCurrHeartbeats do
        let (some next, _) ← simpTarget workGoal rules.1 rules.2 | return true
        let rem ← Tactic.run next do
          evalTactic (← `(tactic| try first | rfl | exact True.intro | assumption))
        return rem.isEmpty)
    (fun _ => pure false)
  if !closed then
    savedSimp.restore
    if let some prf ← goal.withContext (tryCloseReturnPostTerm readbacks t) then
      goal.assign prf
      return []
  if let some (_, proof) := payload? then goal.assign proof
  return if closed then [] else [workGoal]

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_contract_returns $[$framed?:term]? $[using [$hints?:term,*]]?) => focus do
    let framedTerm ← match framed? with
      | some t => pure t
      | none => pure (mkIdent `frameConfined)
    -- Empty results do not determine the output. Inferring it can unfold the entire frame.
    let unitOutput ← withMainContext do
      let target ← instantiateMVars (← getMainTarget)
      let some #[_, ret] := argumentsOf? target.consumeMData ``And 2 | return false
      let some #[_, output, _, _, _, _, _] :=
        argumentsOf? ret.consumeMData ``CIL.Safety.MethodContract.Returns 7 | return false
      return output.consumeMData.isConstOf ``Unit
    let inferred ← `(tactic| refine CIL.Safety.MethodContract.Holds.returns $framedTerm ?_)
    let explicit ← `(tactic|
      refine CIL.Safety.MethodContract.Holds.returns (output := ()) $framedTerm ?_)
    let (preferred, fallback) := if unitOutput then (explicit, inferred) else (inferred, explicit)
    evalTactic (← `(tactic| first
      | $preferred:tactic
      | $fallback:tactic
      | refine ⟨$framedTerm, ?_⟩))
    let mut postGoals : List MVarId := []
    for g in ← getGoals do
      if ← g.isAssigned then continue
      let isUnit ← g.withContext do
        let ty ← instantiateMVars (← g.getType)
        pure (ty.consumeMData.isConstOf ``Unit || ty.consumeMData.isConstOf ``PUnit)
      if isUnit then
        g.assign (mkConst ``Unit.unit)
      else
        postGoals := postGoals ++ [g]
    let mut remaining : List MVarId := []
    for g in postGoals do
      if ← g.isAssigned then continue
      let rem ← Tactic.run g do
        evalTactic (← `(tactic| cil_unfold_contracts))
        withMainContext do
          let mut curG ← getMainGoal
          let rawT ← instantiateMVars (← curG.getType)
          let unfoldedT := cleanProdProjs (← unfoldConsumerPostDefs rawT)
          if unfoldedT != rawT then
            curG ← curG.replaceTargetDefEq unfoldedT
            replaceMainGoal [curG]
          let mut readbacks : Array (Expr × Expr) := #[]
          for d in ← getLCtx do
            if d.isImplementationDetail then continue
            let nm := d.userName
            if nm == `frameReadback ||
                (isWalkTailAlias d && nm.toString.startsWith "frameReadback_") then
              readbacks := readbacks.push (d.toExpr, (← instantiateMVars d.type).consumeMData)
          let hints : Array Term := match hints? with
            | some terms => terms.getElems
            | none => #[]
          if !hints.isEmpty then
            replaceMainGoal (← closeReturnPostWithHints readbacks (← returnRewrites hints) curG)
          else if let some prf ← tryCloseReturnPostTerm readbacks (← curG.getType) then
            curG.assign prf
            replaceMainGoal []
          else
            -- A manual continuation may still need the original read for `rw [frameReadback]`.
            let saved ← saveState
            if (← closeReturnPostWithHints readbacks (← returnRewrites #[]) curG).isEmpty then
              replaceMainGoal []
            else
              saved.restore
      remaining := remaining ++ rem
    let stillOpen ← remaining.filterM fun g => return !(← g.isAssigned)
    setGoals stillOpen

/-- Close a contract postcondition equality (either `lhs = rhs` directly or `read m r w a = .ok rhs`
    backed by `frameReadback` / `frameReadback_*`) using structural comparison with reducible
    unfolding and ground evaluation. On a mismatch, fails immediately with the first differing
    `actual` vs `expected` subterm instead of unfolding `BitVec.append` or `numberBytes`. -/
syntax "cil_contract_rfl" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_contract_rfl) => withMainContext do
    let goal ← getMainGoal
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    let some (_, lhs, rhs) := target.eq?
      | throwError "cil_contract_rfl: expected an equality goal, got{indentExpr target}"
    let lhsC := lhs.consumeMData
    let rhsC := rhs.consumeMData
    if let some zEq ← tryZeroBufferEq? lhsC rhsC then
      goal.assign zEq
      replaceMainGoal []
      return
    -- When the goal is a `read ... = .ok expected` obligation and a matching `frameReadback*` is
    -- in scope, compare the derived actual payload against `expected` directly.
    if let some #[tMem, tRef, tWidth, tAlign] := argumentsOf? lhsC ``CIL.Safety.read 4 then
      if rhsC.isAppOf ``Except.ok then
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let nm := d.userName
          unless nm == `frameReadback ||
              (isWalkTailAlias d && nm.toString.startsWith "frameReadback_") do continue
          let dTy := (← instantiateMVars d.type).consumeMData
          let some (_, dLhs, dRhs) := dTy.eq? | continue
          let some #[dMem, dRef, dWidth, dAlign] :=
              argumentsOf? dLhs.consumeMData ``CIL.Safety.read 4 | continue
          if (← exprMemEq dMem tMem) &&
              (dRef == tRef || (← withReducible (withNewMCtxDepth (isDefEq dRef tRef)))) &&
              (dWidth == tWidth || (← withReducible (withNewMCtxDepth (isDefEq dWidth tWidth)))) &&
              (dAlign == tAlign ||
                (← withReducible (withNewMCtxDepth (isDefEq dAlign tAlign)))) then
            if let (some #[_, _, actualBytes], some #[_, _, expectedBytes]) :=
                (argumentsOf? dRhs.consumeMData ``Except.ok 3,
                 argumentsOf? rhsC ``Except.ok 3) then
              if let some zEq ← tryZeroBufferEq? actualBytes expectedBytes then
                let okFn := mkApp2 (mkConst ``Except.ok [Level.zero, Level.zero])
                  (mkConst ``CIL.Safety.Fault) (← inferType actualBytes)
                let okEq ← mkCongrArg okFn zEq
                goal.assign (mkApp2 (mkConst ``id [Level.zero]) target (← mkEqTrans d.toExpr okEq))
                replaceMainGoal []
                return
              if let some tiledEq ← tryMatchTiledNumberBytes? actualBytes expectedBytes then
                let okFn := mkApp2 (mkConst ``Except.ok [Level.zero, Level.zero])
                  (mkConst ``CIL.Safety.Fault) (← inferType actualBytes)
                let okEq ← mkCongrArg okFn tiledEq
                goal.assign (mkApp2 (mkConst ``id [Level.zero]) target (← mkEqTrans d.toExpr okEq))
                replaceMainGoal []
                return
              if let some (foldedBytes, _) ← foldTiledNumberBytes? actualBytes true then
                if let some (actDiff, expDiff) ← checkEqBounded foldedBytes expectedBytes then
                  if (← isType actDiff) then
                    if let some (foldedAlt, _) ← foldTiledNumberBytes? actualBytes false then
                      if let some (a2, e2) ← checkEqBounded foldedAlt expectedBytes then
                        throwError "cil_contract_rfl: contract postcondition mismatch\n  actual:   \
                          {a2}\n  expected: {e2}"
                  throwError "cil_contract_rfl: contract postcondition mismatch\n  actual:   \
                    {actDiff}\n  expected: {expDiff}"
            if let some (actDiff, expDiff) ← checkEqBounded dRhs.consumeMData rhsC then
              throwError "cil_contract_rfl: contract postcondition mismatch\n  actual:   \
                {actDiff}\n  expected: {expDiff}"
            if ← isDefEq dTy target then
              goal.assign d.toExpr
              replaceMainGoal []
              return
            throwError "cil_contract_rfl: contract postcondition mismatch\n  actual:   \
              {dRhs}\n  expected: {rhsC}"
    if let some tiledEq ← tryMatchTiledNumberBytes? lhsC rhsC then
      goal.assign (mkApp2 (mkConst ``id [Level.zero]) target tiledEq)
      replaceMainGoal []
      return
    if let some (foldedLhs, _) ← foldTiledNumberBytes? lhsC true then
      if let some (actDiff, expDiff) ← checkEqBounded foldedLhs rhsC then
        if (← isType actDiff) then
          if let some (foldedAlt, _) ← foldTiledNumberBytes? lhsC false then
            if let some (a2, e2) ← checkEqBounded foldedAlt rhsC then
              throwError "cil_contract_rfl: contract postcondition mismatch\n  actual:   \
                {a2}\n  expected: {e2}"
        throwError "cil_contract_rfl: contract postcondition mismatch\n  actual:   \
          {actDiff}\n  expected: {expDiff}"
    if let some (actDiff, expDiff) ← checkEqBounded lhsC rhsC then
      throwError "cil_contract_rfl: contract postcondition mismatch\n  actual:   \
        {actDiff}\n  expected: {expDiff}"
    if ← isDefEq lhsC rhsC then
      goal.assign (← mkEqRefl lhsC)
      replaceMainGoal []
      return
    throwError "cil_contract_rfl: contract postcondition mismatch\n  actual:   \
      {lhsC}\n  expected: {rhsC}"

end CIL.Safety
