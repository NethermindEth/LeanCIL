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

/-- What a call may change in memory that existed before it: bytes, field references and read
    authority inside `footprint`. Allocations and write authority are kept everywhere. -/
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

theorem Confined.refl (footprint : List (Reference × Nat)) (m : Memory) :
    Confined footprint m m :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩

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
      (left.slots id bound offset outside)⟩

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
    fun id bound offset outside => framed.slots id bound offset (narrow outside)⟩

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
    fun id bound offset _ => preserved.slots id (old bound) offset⟩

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
    fun id bound offset => framed.slots id bound offset (fun _ member => nomatch member)⟩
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
    fun id bound offset _ => kept.slots id bound offset⟩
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
    fun id bound offset outside => framed.slots id bound offset (narrow outside)⟩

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
    fun id bound offset o => framed.slots id bound offset (outside bound o)⟩

/-- A step that keeps all memory older than `first`, such as frame entry or teardown,
    keeps `Confined`. -/
theorem Confined.then_below {footprint : List (Reference × Nat)} {first middle last : Memory}
    (framed : Confined footprint first middle)
    (preserved : MemoryBelow first.nextIdentity middle last)
    (grows : middle.nextIdentity ≤ last.nextIdentity) : Confined footprint first last :=
  ⟨Nat.le_trans framed.grows grows,
    fun id bound => (preserved.allocations id bound).trans (framed.allocations id bound),
    fun id bound offset outside =>
      (preserved.cells id bound offset).trans (framed.cells id bound offset outside),
    fun id bound offset =>
      (preserved.permissions id bound offset true).trans (framed.writable id bound offset),
    fun id bound offset outside => (preserved.permissions id bound offset false).trans
      (framed.readable id bound offset outside),
    fun id bound offset outside =>
      (preserved.slots id bound offset).trans (framed.slots id bound offset outside)⟩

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
    fun _ _ _ _ => rfl, ?_⟩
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
    ?_, ?_, ?_, fun id _ offset _ => by rw [write_slots h]⟩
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
    programStep_preserves_wellFormed _ _ _ _ _ _ _ _ formed called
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
        (entryBelow.slots id bound offset))⟩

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
      (by simp [cil_code, CIL.Method.localKinds, CIL.Method.locals, CIL.Safety.InitializerFits,
        $[$facts:term],*]; try decide)
      (by simp [cil_code, CIL.Method.parameterHomes, $[$facts:term],*])
      (by simp [cil_code, CIL.Method.opaqueVectorLocals, $[$facts:term],*])
      (fun $frameId $enteredId $setupId $homesId $belowId $formedId => ?_)))
  -- Carry `StaticWorldValid` hypotheses (including fields of consumer `Prop` structures such as
  -- `CallingConditions`) across the newly entered frame. `ValidCall` facts are carried via
  -- `entryBelow` + `entryFormed` (and on demand via `ValidCall.after_enterFrame`).
  withMainContext do
    let some setupDecl := (← getLCtx).findFromUserName? setupId.getId | return
    let setupType := (← instantiateMVars setupDecl.type).consumeMData
    let some (_, lhs, _) := setupType.eq? | return
    let some #[_, _, callerMem] := argumentsOf? lhs ``CIL.Safety.enterFrame 3 | return
    let env ← getEnv
    let callerWorldsRef ← IO.mkRef (#[] : Array (Name × Expr × Expr))
    let callerFormedSourceRef ← IO.mkRef (none : Option (Name × Expr))
    let recordCallerFact (name : Name) (proof dt : Expr) : MetaM Unit := do
      if let some #[descriptors, m] := argumentsOf? dt ``StaticWorldValid 2 then
        if ← withNewMCtxDepth (isDefEq m callerMem) then
          callerWorldsRef.modify (·.push (name, descriptors, proof))
      if (← callerFormedSourceRef.get).isNone then
        if let some #[m] := argumentsOf? dt ``Memory.WellFormed 1 then
          if ← withNewMCtxDepth (isDefEq m callerMem) then
            callerFormedSourceRef.set (some (.anonymous, proof))
        else if let some #[m, _, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
          if ← withNewMCtxDepth (isDefEq m callerMem) then
            callerFormedSourceRef.set (some (`CIL.Safety.ValidCall.wellFormed, proof))
        else if let some #[_, m] := argumentsOf? dt `CIL.Safety.EntryMemory 2 then
          if ← withNewMCtxDepth (isDefEq m callerMem) then
            callerFormedSourceRef.set (some (`CIL.Safety.EntryMemory.wellFormed, proof))
    let decls := (← getLCtx).decls.toArray
    for decl? in decls do
      let some decl := decl? | continue
      if decl.isImplementationDetail then continue
      let dt := (← instantiateMVars decl.type).consumeMData
      recordCallerFact decl.userName decl.toExpr dt
      if let .const structName _ := dt.getAppFn then
        for fieldName in findStructFieldsByHeads env structName #[
            ``StaticWorldValid, ``Memory.WellFormed, `CIL.Safety.ValidCall,
            `CIL.Safety.EntryMemory] do
          try
            let proj ← mkProjection decl.toExpr fieldName
            let pTy := (← instantiateMVars (← inferType proj)).consumeMData
            unless pTy.isForall do
              recordCallerFact (← mkFreshUserName `entryWorld) proj pTy
          catch _ => pure ()
    let callerWorlds ← callerWorldsRef.get
    if callerWorlds.isEmpty then return
    let some (fnName, formedSrc) ← callerFormedSourceRef.get | return
    let callerFormed ← if fnName.isAnonymous then pure formedSrc
      else mkAppM fnName #[formedSrc]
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
/-- Enters a method invocation frame when the goal is not already a `run` goal, trying
    non-allocating entry first and falling back to mixed allocating entry. -/
elab "cil_contract_prepare_entry" "[" facts:term,* "]" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if (target.find? (·.isConstOf ``CIL.Safety.run)).isSome &&
      (target.find? (·.isConstOf ``CIL.Safety.invoke)).isNone then
    return
  evalTactic (← `(tactic|
    try (first
      | (cil_strict refine CIL.Safety.invoke_exists_of_run
           (by cil_lookup [$[$facts:term],*])
           (by cil_checked_side [$[$facts:term],*])
           (by cil_checked_side [$[$facts:term],*]) ?_
         try cil_normalize_frame)
      | cil_contract_prepare_allocating [$[$facts:term],*])))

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
    A call passes on the memory it steps from or a term built from it, never another variable. -/
def cilStartsAt (current start : Expr) : MetaM Bool := do
  let (.fvar current, .fvar start) := (current.consumeMData, start.consumeMData) | return true
  if current == start then return true
  return (← current.isLetVar) || (← start.isLetVar)

open Lean Elab Tactic Meta in
/-- Use supplied or local successful invocation evidence at the fetched call. A local fact that
    starts from another memory variable than the call is not tried, so the results of earlier
    calls in scope cost no step each. -/
def cilContractChild (methodFound instructionFound : Term) (facts : Array Term) : TacticM Unit := do
  let mut candidates := facts
  let current := ((← getMainTarget).find? (·.isAppOfArity ``CIL.Safety.run 8)).bind
    (·.getAppArgs[7]?)
  for declaration in ← getLCtx do
    unless declaration.isImplementationDetail do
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

/-- Universal quantification over an empty list holds vacuously. -/
theorem forall_mem_nil {α : Type _} {p : α → Prop} : ∀ x ∈ ([] : List α), p x :=
  fun _ h => nomatch h

/-- Universal quantification over a cons list splits into head and tail obligations. -/
theorem forall_mem_cons {α : Type _} {p : α → Prop} {a : α} {l : List α}
    (head : p a) (tail : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x := by
  intro x member
  rcases List.mem_cons.mp member with rfl | rest
  · exact head
  · exact tail x rest

#print axioms forall_mem_nil
#print axioms forall_mem_cons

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
/-- Peel explicit cons cells from a list expression, unfolding consumer list `def`s, `++`, and
    `List.map` up to a small depth. Returns `(prefixElements, tail?)` where `tail?` is `none` for
    a closed concrete list and `some rest` when an abstract list tail remains. -/
private partial def peelListPrefix (e : Expr) (fuel : Nat := 16) :
    MetaM (Array Expr × Option Expr) := do
  let mut cur := e.consumeMData
  let mut acc : Array Expr := #[]
  while true do
    if cur.isAppOf ``List.nil then return (acc, none)
    if let some #[_, hd, tl] := argumentsOf? cur ``List.cons 3 then
      acc := acc.push hd
      cur := tl.consumeMData
    else break
  if fuel == 0 then return (acc, some cur)
  let curR := (← withTransparency .reducible (whnf cur)).consumeMData
  if curR.isAppOf ``List.nil then return (acc, none)
  if let some #[_, hd, tl] := argumentsOf? curR ``List.cons 3 then
    let (rest, tail?) ← peelListPrefix tl (fuel - 1)
    return (acc.push hd ++ rest, tail?)
  if let some #[_, _, _, _, xs, ys] := argumentsOf? curR ``HAppend.hAppend 6 then
    let (p1, t1?) ← peelListPrefix xs (fuel - 1)
    if t1?.isNone then
      let (p2, t2?) ← peelListPrefix ys (fuel - 1)
      return (acc ++ p1 ++ p2, t2?)
    return (acc, some curR)
  if let some #[_, xs, ys] := argumentsOf? curR ``List.append 3 then
    let (p1, t1?) ← peelListPrefix xs (fuel - 1)
    if t1?.isNone then
      let (p2, t2?) ← peelListPrefix ys (fuel - 1)
      return (acc ++ p1 ++ p2, t2?)
    return (acc, some curR)
  if let some #[_, _, f, xs] := argumentsOf? curR ``List.map 4 then
    let (p1, t1?) ← peelListPrefix xs (fuel - 1)
    if t1?.isNone then
      return (acc ++ p1.map fun x => (mkApp f x).headBeta, none)
    return (acc, some curR)
  if let .const nm _ := curR.getAppFn then
    if nm.getRoot != `CIL || nm == ``MethodContract.footprint then
      if let some u ← unfoldDefinition? curR then
        let u := u.headBeta.consumeMData
        if u != curR then
          let (rest, tail?) ← peelListPrefix u (fuel - 1)
          return (acc ++ rest, tail?)
  return (acc, some curR)

open Lean Meta in
/-- Build a closed cons-list `Expr` of element type `elemTy` from `items` and optional `tail?`. -/
private def mkListExpr (elemTy : Expr) (items : Array Expr)
    (tail? : Option Expr := none) : Expr :=
  let init := tail?.getD (mkApp (mkConst ``List.nil [Level.zero]) elemTy)
  items.foldr (init := init) fun hd tl =>
    mkApp3 (mkConst ``List.cons [Level.zero]) elemTy hd tl

open Lean Meta in
/-- Normalize a list expression to concrete `(pos, elem)` entries, returning `none` if an abstract
    tail remains. -/
private def normalizedListEntries? (e : Expr) : MetaM (Option (Array (Nat × Expr))) := do
  let (items, tail?) ← peelListPrefix e
  if tail?.isSome then return none
  return some (items.mapIdx fun i item => (i, item))

open Lean Meta in
/-- Build a kernel proof of `elem ∈ listExpr` at position `pos` without tactic elaboration. -/
private partial def mkListMemProof (elemTy listExpr : Expr) (pos : Nat) : MetaM (Option Expr) := do
  let (items, tail?) ← peelListPrefix listExpr
  unless pos < items.size do return none
  let mut curTail := mkListExpr elemTy (items.extract (pos + 1) items.size) tail?
  let mut curProof ← mkAppOptM ``List.mem_cons_self
    #[some elemTy, some items[pos]!, some curTail]
  curTail := mkApp3 (mkConst ``List.cons [Level.zero]) elemTy items[pos]! curTail
  for rev in [:pos] do
    let i := pos - 1 - rev
    curProof ← mkAppM ``List.mem_cons_of_mem #[items[i]!, curProof]
    curTail := mkApp3 (mkConst ``List.cons [Level.zero]) elemTy items[i]! curTail
  return some curProof

open Lean Meta in
/-- Build a kernel proof of `∀ x ∈ listExpr, pred x` from per-element witnesses (and optional
    proof for an abstract tail), with zero tactic elaboration. -/
private def mkForallListMem (elemTy pred : Expr) (items witnesses : Array Expr)
    (tail? : Option (Expr × Expr) := none) : MetaM Expr := do
  let (initList, initProof) := match tail? with
    | some (tExpr, tProof) => (tExpr, tProof)
    | none =>
      (mkApp (mkConst ``List.nil [Level.zero]) elemTy,
        mkApp2 (mkConst ``CIL.Safety.forall_mem_nil [Level.zero]) elemTy pred)
  let mut accList := initList
  let mut accProof := initProof
  for revIdx in [:items.size] do
    let i := items.size - 1 - revIdx
    let a := items[i]!
    let w := witnesses[i]!
    accProof := mkApp6 (mkConst ``CIL.Safety.forall_mem_cons [Level.zero])
      elemTy pred a accList w accProof
    accList := mkApp3 (mkConst ``List.cons [Level.zero]) elemTy a accList
  return accProof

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
          let postTy ← reduceContractPostType (← instantiateMVars (← inferType post))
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
/-- Chain `Memory.nextIdentity src ≤ Memory.nextIdentity dst` over `ctx.nextLeEdges`. -/
private def chainNextIdentityLe (ctx : PreconditionMemCtx) (src dst : Expr) :
    MetaM (Option Expr) := do
  if ← exprMemEq src dst then
    return some (← mkAppM ``Nat.le_refl #[mkApp (mkConst ``Memory.nextIdentity) src])
  let mut frontier : Array (Expr × Option Expr) := #[(src, none)]
  let mut visited : Array Expr := #[src]
  let mut head := 0
  while head < frontier.size do
    let (cur, curProof?) := frontier[head]!
    head := head + 1
    for (a, b, edgeProof) in ctx.nextLeEdges do
      unless ← exprMemEq a cur do continue
      let nextProof ← match curProof? with
        | none => pure edgeProof
        | some p => mkAppM ``Nat.le_trans #[p, edgeProof]
      if ← exprMemEq b dst then return some nextProof
      if !(← visited.anyM fun v => exprMemEq v b) then
        visited := visited.push b
        frontier := frontier.push (b, some nextProof)
  return none

open Lean Meta in
/-- Chain `MemoryBelow watermark src dst` across edges `(w, a, b, p)`, weakening any edge whose
    watermark is a higher `Memory.nextIdentity` provably `≥ watermark`. -/
private def chainPreconditionBelow (ctx : PreconditionMemCtx)
    (watermark src dst : Expr) : MetaM (Option Expr) := do
  if ← exprMemEq src dst then return none
  let wMem? := argumentsOf? watermark.consumeMData ``Memory.nextIdentity 1 |>.bind (·[0]?)
  let mut matching : Array (Expr × Expr × Expr) := #[]
  for (w, a, b, p) in ctx.belowEdges do
    let sameW ← do
      if w == watermark then pure true
      else if let (some wM, some eM) :=
          (wMem?, argumentsOf? w.consumeMData ``Memory.nextIdentity 1 |>.bind (·[0]?)) then
        exprMemEq wM eM
      else withNewMCtxDepth (isDefEq w watermark)
    if sameW then
      matching := matching.push (a, b, p)
    else if let (some wM, some eM) :=
        (wMem?, argumentsOf? w.consumeMData ``Memory.nextIdentity 1 |>.bind (·[0]?)) then
      if let some lePrf ← chainNextIdentityLe ctx wM eM then
        try
          let weakened ← mkAppM ``CIL.Safety.MemoryBelow.weaken #[p, lePrf]
          matching := matching.push (a, b, weakened)
        catch _ => pure ()
  if matching.isEmpty then return none
  let mut frontier : Array (Expr × Option Expr) := #[(src, none)]
  let mut visited : Array Expr := #[src]
  let mut head := 0
  while head < frontier.size do
    let (cur, curProof?) := frontier[head]!
    head := head + 1
    for (a, b, edgeProof) in matching do
      unless ← exprMemEq a cur do continue
      let nextProof ← match curProof? with
        | none => pure edgeProof
        | some p => mkAppM ``CIL.Safety.MemoryBelow.trans #[p, edgeProof]
      if ← exprMemEq b dst then return some nextProof
      if !(← visited.anyM fun v => exprMemEq v b) then
        visited := visited.push b
        frontier := frontier.push (b, some nextProof)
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
  let viewTy := mkConst `CIL.Safety.ArgumentView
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
          let view := inItems[pos]!
          let some #[vRef, _] := argumentsOf? (← whnf view) `CIL.Safety.ArgumentView.mk 2
            | continue
          let vAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) vRef)
          if ← withNewMCtxDepth (isDefEq vAlloc allocN) then
            try
              if let some memPrf ← mkListMemProof viewTy vIn pos then
                let p ← mkAppM `CIL.Safety.ValidCall.input_bound #[proof, memPrf]
                if ← sameWatermark vNext then return some p
                bounds := bounds.push (vNext, p)
                break
            catch _ => pure ()
      if env.contains `CIL.Safety.ValidCall.output_bound then
        let (outItems, _) ← peelListPrefix vOut
        for pos in [:outItems.size] do
          let view := outItems[pos]!
          let some #[vRef, _] := argumentsOf? (← whnf view) `CIL.Safety.ArgumentView.mk 2
            | continue
          let vAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) vRef)
          if ← withNewMCtxDepth (isDefEq vAlloc allocN) then
            try
              if let some memPrf ← mkListMemProof viewTy vOut pos then
                let p ← mkAppM `CIL.Safety.ValidCall.output_bound #[proof, memPrf]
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
        if let some leProof ← chainNextIdentityLe ctx srcMem wMem then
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
/-- Count occurrences of free variable `fid` in `root`, memoized per distinct `Expr` subexpression
    so DAG-shared terms (such as deep repeated additions in offsets) are visited in O(|DAG|) time.
    Returns `(count, updatedMemo)` so consecutive queries over related terms share cached counts. -/
private partial def countFVarOccurrencesDAG (fid : FVarId) (root : Expr)
    (memo : Std.HashMap Expr Nat := {}) : Nat × Std.HashMap Expr Nat :=
  if !root.hasFVar then (0, memo)
  else if let some cached := memo[root]? then (cached, memo)
  else
    let (count, memo) := match root with
      | .fvar f => (if f == fid then 1 else 0, memo)
      | .app fn arg =>
        let (c1, memo) := countFVarOccurrencesDAG fid fn memo
        let (c2, memo) := countFVarOccurrencesDAG fid arg memo
        (c1 + c2, memo)
      | .mdata _ b | .proj _ _ b => countFVarOccurrencesDAG fid b memo
      | .lam _ t b _ | .forallE _ t b _ =>
        let (c1, memo) := countFVarOccurrencesDAG fid t memo
        let (c2, memo) := countFVarOccurrencesDAG fid b memo
        (c1 + c2, memo)
      | .letE _ t v b _ =>
        let (c1, memo) := countFVarOccurrencesDAG fid t memo
        let (c2, memo) := countFVarOccurrencesDAG fid v memo
        let (c3, memo) := countFVarOccurrencesDAG fid b memo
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
    (collectLeaves : Expr → Array (Expr × Array FVarId) × Array FVarId)
    (rewriteClosedLeaves : Expr → Array (Expr × Array FVarId) → MetaM (Option (Expr × Expr)))
    (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if !hasBinderCand e then return none
  let rewriteInstBody (bodyInst : Expr) : MetaM (Option (Expr × Expr)) := do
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
        unless ← isTypeCorrect motive do continue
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
      if ← isTypeCorrect motive then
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
    if ← isTypeCorrect motive then
      return some (.proj s idx b', ← mkCongrArg motive eqB)
    return none
  | _ => return none

open Lean Meta in
/-- DAG-memoized core for transporting `@[cil_input_below]` terms (such as `ArgumentView.bytes`,
    `ArgumentView.word`, or registered consumer accessors) back to the earliest preserving caller
    memory. When `onlyMemFid?` is `some fid`, restricts to leaves referencing `fid`; when `none`,
    transports across all post-entry `Memory` fvars in one pass. Builds `PreconditionMemCtx`
    at most once and rewrites each distinct leaf via a single `mkCongrArg` (avoiding `Simp.main`
    overhead and `whnf` blowup on large SIMD terms). -/
private def transportInputsCore (onlyMemFid? : Option FVarId) (expr : Expr) :
    MetaM (Option (Expr × Expr)) := do
  if !expr.hasFVar then return none
  let env ← getEnv
  let lemmaMap := effectiveInputBelowMap env
  if lemmaMap.isEmpty then return none
  let lctx ← getLCtx
  let isTargetMemFVar (fid : FVarId) : Bool :=
    match onlyMemFid? with
    | some want => fid == want
    | none =>
      match lctx.find? fid with
      | some d => !d.isImplementationDetail && !isWalkTailAlias d &&
          d.type.consumeMData.isConstOf ``Memory
      | none => false
  let collectMemFVars (sub : Expr) : Array FVarId := Id.run do
    let mut visited : Std.HashSet Expr := {}
    let mut found : Array FVarId := #[]
    let mut stack : Array Expr := #[sub]
    while !stack.isEmpty do
      let cur := stack.back!
      stack := stack.pop
      if !cur.hasFVar || visited.contains cur then continue
      visited := visited.insert cur
      match cur with
      | .fvar fid =>
        if isTargetMemFVar fid && !found.contains fid then
          found := found.push fid
      | .app fn arg => stack := stack.push fn |>.push arg
      | .mdata _ b | .proj _ _ b => stack := stack.push b
      | .lam _ t b _ | .forallE _ t b _ => stack := stack.push t |>.push b
      | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
      | _ => pure ()
    return found
  -- Single O(|DAG|) pass collecting distinct closed `@[cil_input_below]` leaves in reverse
  -- postorder (so every enclosing read precedes any shared inner read) and recording memory fvars
  -- appearing under binders.
  let collectLeaves (root : Expr) : Array (Expr × Array FVarId) × Array FVarId := Id.run do
    let mut visited : Std.HashSet Expr := {}
    let mut leafSeen : Std.HashSet Expr := {}
    let mut out : Array (Expr × Array FVarId) := #[]
    let mut binderFids : Array FVarId := #[]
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
      let fids := collectMemFVars curC
      if fids.isEmpty then continue
      if curC.hasLooseBVars then
        for fid in fids do
          unless binderFids.contains fid do binderFids := binderFids.push fid
      else if !leafSeen.contains curC then
        leafSeen := leafSeen.insert curC
        out := out.push (curC, fids)
    -- Reverse postorder puts each enclosing read before every read it contains.
    return (out.reverse, binderFids)
  let (candidates, binderMemFids) := collectLeaves expr
  if candidates.isEmpty && binderMemFids.isEmpty then return none
  -- O(|lctx|) pre-check: skip `collectMemoryContext` when no candidate memory is the destination
  -- of a transition (`MemoryBelow`, `EntryMemory`, `LoopFrame`, `ConstructStorage`, `CallResult`,
  -- `Confined`, `FrameInvariants`, `enterFrame`, `write`, `MethodContract.pre`, entry bundle, or
  -- user struct), recursing through `And` conjunctions so bundled hypotheses reach the collector.
  let mut candidateFids : Std.HashSet FVarId := {}
  for (_, fids) in candidates do
    for fid in fids do
      candidateFids := candidateFids.insert fid
  for fid in binderMemFids do
    candidateFids := candidateFids.insert fid
  let candFidArr := candidateFids.toArray
  let mut anyTransitionTarget := false
  for decl in lctx do
    if decl.isImplementationDetail || isWalkTailAlias decl then continue
    if hasMemoryTransitionTarget env candidateFids candFidArr decl.type then
      anyTransitionTarget := true
      break
  unless anyTransitionTarget do return none
  let ctx ← collectMemoryContext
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
  let belowCacheRef ← IO.mkRef ({} : Std.HashMap FVarId (Array (Expr × Expr)))
  let ltCacheRef ← IO.mkRef ({} : Std.HashMap (Expr × Expr) (Option Expr))
  let getBelowForFid (fid : FVarId) : MetaM (Array (Expr × Expr)) := do
    if let some cached := (← belowCacheRef.get)[fid]? then
      return cached
    let beforeMem := mkFVar fid
    let mut arr : Array (Expr × Expr) := #[]
    for src in sortedSrcs do
      if ← exprMemEq src beforeMem then continue
      let wm := mkApp (mkConst ``Memory.nextIdentity) src
      if let some belowProof ← chainPreconditionBelow ctx wm src beforeMem then
        arr := arr.push (src, belowProof)
    belowCacheRef.modify (·.insert fid arr)
    return arr
  let rewriteClosedLeaves (target : Expr) (leaves : Array (Expr × Array FVarId)) :
      MetaM (Option (Expr × Expr)) := do
    if leaves.isEmpty then return none
    let mut rewrites : Array (Expr × Expr × Expr) := #[]
    for (leaf, fids) in leaves do
      let some headNm := leaf.getAppFn.constName? | continue
      let some lemmas := lemmaMap[headNm]? | continue
      let leafArgs := leaf.getAppArgs
      let mut hit? : Option (Expr × Expr) := none
      for fid in fids do
        let belowCandidates ← getBelowForFid fid
        if belowCandidates.isEmpty then continue
        for (_, belowProof) in belowCandidates do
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
                unless ← isDefEq lhsArgs[i]! leafArgs[i]! do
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
              let (newCount, countMemo) := countFVarOccurrencesDAG fid newLeaf
              let (oldCount, _) := countFVarOccurrencesDAG fid leaf countMemo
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
    let mut curExpr := target
    let mut curEq? : Option Expr := none
    for (leaf, newLeaf, leafEq) in rewrites do
      let leafTy ← inferType leaf
      let stepRes? : Option (Expr × Expr) ← withLocalDeclD `x leafTy fun xVar => do
        let body := replaceLeafDAG curExpr leaf xVar
        if body == curExpr then return none
        let motive ← mkLambdaFVars #[xVar] body
        if ← isTypeCorrect motive then
          let nextExpr := replaceLeafDAG curExpr leaf newLeaf
          let stepEq ← mkCongrArg motive leafEq
          let eqTy ← mkEq curExpr nextExpr
          return some (nextExpr, mkApp2 (mkConst ``id [Level.zero]) eqTy stepEq)
        return none
      let stepRes? ← match stepRes? with
        | some res => pure (some res)
        | none =>
          -- Rare dependent-occurrence fallback: single-pass `Simp.main` with full congr theorems.
          let simpCtx ← Simp.mkContext
            (config := { decide := false, zeta := false, beta := false, eta := false,
                         iota := false, proj := false, singlePass := true, dsimp := false })
            (congrTheorems := (← getSimpCongrTheorems))
          let methods : Simp.Methods := {
            pre := fun e => do
              if e == leaf || e.consumeMData == leaf then
                return .done { expr := newLeaf, proof? := some leafEq }
              return .continue
            dpre := fun e => return .done e }
          let (res, _) ← Simp.main curExpr simpCtx (methods := methods)
          if res.expr != curExpr then
            if let some eqP := res.proof? then pure (some (res.expr, eqP))
            else pure none
          else pure none
      if let some (nextExpr, stepEq) := stepRes? then
        curExpr := nextExpr
        curEq? ← match curEq? with
          | none => pure (some stepEq)
          | some prev => pure (some (← mkEqTrans prev stepEq))
    let some finalEq := curEq? | return none
    return some (curExpr, finalEq)
  let mut curExpr := expr
  let mut curEq? : Option Expr := none
  if let some (nextExpr, stepEq) ← rewriteClosedLeaves curExpr candidates then
    curExpr := nextExpr
    curEq? := some stepEq
  -- Binder-aware pass: only runs when `@[cil_input_below]` subterms with loose bvars appeared.
  if !binderMemFids.isEmpty then
    let mut transportableFids : Std.HashSet FVarId := {}
    for fid in binderMemFids do
      if !(← getBelowForFid fid).isEmpty then
        transportableFids := transportableFids.insert fid
    if !transportableFids.isEmpty then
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
                let fids := collectMemFVars curC
                if fids.any (transportableFids.contains ·) then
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
def transportBelowExpr (beforeMem expr : Expr) : MetaM (Option (Expr × Expr)) := do
  let .fvar beforeFid := beforeMem.consumeMData | return none
  transportInputsCore (some beforeFid) expr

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
  -- Same allocation with disjoint constant offsets.
  let off1 := mkApp (mkConst ``Reference.offset) r1
  let off2 := mkApp (mkConst ``Reference.offset) r2
  let (b1, d1) ← splitNatOffset (← whnfR off1)
  let (b2, d2) ← splitNatOffset (← whnfR off2)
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
            else match ← chainNextIdentityLe ctx cur wM with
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
            chainNextIdentityLe ctx cur wM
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
            else match ← chainNextIdentityLe ctx cur wM with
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
      let targetWidth := mkApp2 (mkConst ``List.length [Level.zero])
        (mkApp (mkConst ``BitVec) (mkNatLit 8)) bytes
      let some apartProof ← proveApart ctx rRef rWidth targetRef targetWidth | continue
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
  let proveBetween (view m1 m2 off : Expr) : TacticM (Option Expr) := do
    if ← exprMemEq m1 m2 then
      return some (← mkEqRefl (mkApp3 (mkConst `CIL.Safety.ArgumentView.word) view m1 off))
    let vRef := mkApp (mkConst `CIL.Safety.ArgumentView.reference) view
    let vAlloc := mkApp (mkConst ``Reference.allocation) vRef
    let tryDir (mBefore mAfter : Expr) (flip : Bool) : TacticM (Option Expr) := do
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

open Lean Elab Tactic Meta in
/-- Extract a direct `read` proof for `homeRef` from a `LocalSnapshots sMem sSlots sKnown`
    hypothesis when `homeRef` matches a remembered slot of `sSlots`. -/
private def readFromLocalSnapshots? (ctx : PreconditionMemCtx) (snapProof sMem sSlots sKnown : Expr)
    (targetRef : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let env ← getEnv
  let slotList ← homeSlotWitnesses ctx sSlots
  for (idx, kindExpr, homeRef, slotEq) in slotList do
    if (← matchViewOffset homeRef targetRef).isNone then continue
    let knownAt := (← whnf (mkApp sKnown (mkNatLit idx))).consumeMData
    let some #[_, valExpr] := argumentsOf? knownAt ``Option.some 2 | continue
    let kindW ← whnf kindExpr
    let valW := valExpr.consumeMData
    let knownEq ← mkEqRefl (mkApp2 (mkConst ``Option.some [Level.zero])
      (mkConst ``CIL.Value) valW)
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
              let tryAssignRead (readProof : Expr) : TacticM Bool := do
                let savedR ← saveState
                let rTy := (← instantiateMVars (← inferType readProof)).consumeMData
                let rhsBytesR ← whnfR rhsBytes
                let mut curProof := readProof
                let mut curTy := rTy
                -- Unify or bridge `numberBytes (BitVec.toNat w) 8` (for ghost mvars and `split`
                -- equalities on `ArgumentView.word`) without unfolding `numberBytes`.
                if let some #[tVal, tW] := argumentsOf? rhsBytesR ``numberBytes 2 then
                  let tValR ← whnfR tVal
                  if let some #[_, tBv] := argumentsOf? tValR ``BitVec.toNat 2 then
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
                            else if !(← withNewMCtxDepth (isDefEq pBv tBvR)) then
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
                                  curTy := (← instantiateMVars (← inferType curProof)).consumeMData
                                catch _ => pure ()
                if ← isDefEq curTy target then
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
                        if ← withNewMCtxDepth (isDefEq rWidth widthExpr) then
                          if ← tryAssignRead decl.toExpr then return true
                  else if let some #[_, wRef, wBytes, wAlign] :=
                      argumentsOf? rlhs ``CIL.Safety.write 4 then
                    if let some #[_, _, dstMem] := argumentsOf? (← whnfR rrhs) ``Except.ok 3 then
                      if (← exprMemEq dstMem mem) && (← getNatValue? (← whnf wAlign)) == some 1 then
                        if let some (_, true) ← matchViewOffset wRef ref then
                          let savedW ← saveState
                          try
                            let rb ← mkAppOptM ``CIL.Safety.write_readback
                              #[none, none, none, none, none, some decl.toExpr]
                            let wLen := mkApp2 (mkConst ``List.length [Level.zero])
                              (mkApp (mkConst ``BitVec) (mkNatLit 8)) wBytes
                            if ← withNewMCtxDepth (isDefEq wLen widthExpr) then
                              if ← tryAssignRead rb then return true
                          catch _ => pure ()
                          savedW.restore
                else if let some #[sMem, sSlots, sKnown] :=
                    argumentsOf? dt `CIL.Safety.LocalSnapshots 3 then
                  if ← exprMemEq sMem mem then
                    for (idx, slotExpr) in ← (try listEntries sSlots catch _ => pure #[]) do
                      let some #[kindExpr, homeRef] :=
                          argumentsOf? (← whnf slotExpr) ``LocalSlot.bytes 2 | continue
                      let some (_, true) ← matchViewOffset homeRef ref | continue
                      let knownAt := (← whnf (mkApp sKnown (mkNatLit idx))).consumeMData
                      let some #[_, valExpr] := argumentsOf? knownAt ``Option.some 2 | continue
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
                            let knownEq ← mkEqRefl (mkApp2 (mkConst ``Option.some [Level.zero])
                              (mkConst ``CIL.Value) valW)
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
                    let rb ← mkAppOptM ``CIL.Safety.write_readback
                      #[none, none, none, none, none, some wProof]
                    let wLen := mkApp2 (mkConst ``List.length [Level.zero])
                      (mkApp (mkConst ``BitVec) (mkNatLit 8)) wBytes
                    (directCands, earlierCands) ←
                      pushCand directCands earlierCands (dstMem, wRef, wLen, rb)
                  catch _ => pure ()
              let candidateReads := directCands.reverse ++ earlierCands.reverse
              for (rMem, rRef, rWidth, rProof) in candidateReads do
                let some (deltaExpr, isExactRef) ← matchViewOffset rRef ref | continue
                let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                let some carried ← transportRead ctx rProof rMem rRef rWidth mem | continue
                if isExactRef && (← withNewMCtxDepth (isDefEq rWidth widthExpr)) then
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
                let viewTy := mkConst `CIL.Safety.ArgumentView
                for (vProof, dt) in ctx.hyps do
                  let some #[vMem, vIn, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 | continue
                  let (inItems, _) ← peelListPrefix vIn
                  for pos in [:inItems.size] do
                    let view := inItems[pos]!
                    let viewW ← whnf view
                    let some #[viewed, vwExpr] :=
                      argumentsOf? viewW `CIL.Safety.ArgumentView.mk 2 | continue
                    let some (deltaExpr, isExactRef) ← matchViewOffset viewed ref | continue
                    let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                    let some vwNat ← getNatValue? (← whnf vwExpr) | continue
                    unless deltaNat + 8 ≤ vwNat do continue
                    let some memPrf ← mkListMemProof viewTy vIn pos | continue
                    let buildWordRead (callProof : Expr) : TacticM (Option Expr) := do
                      let savedW ← saveState
                      try
                        let prf ← if isExactRef && deltaNat == 0 &&
                            env.contains `CIL.Safety.ValidCall.input_word_read_zero then
                          let boundPrf ← mkDecideProof
                            (← mkAppM ``LE.le #[mkNatLit 8, mkNatLit vwNat])
                          mkAppM `CIL.Safety.ValidCall.input_word_read_zero
                            #[callProof, view, memPrf, boundPrf]
                        else
                          let boundPrf ← mkDecideProof
                            (← mkAppM ``LE.le #[mkNatLit (deltaNat + 8), mkNatLit vwNat])
                          mkAppM `CIL.Safety.ValidCall.input_word_read
                            #[callProof, view, memPrf, mkNatLit deltaNat, boundPrf]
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
                  let viewTy := mkConst `CIL.Safety.ArgumentView
                  for (vProof, dt) in ctx.hyps do
                    let some #[vMem, vIn, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 | continue
                    let (inItems, _) ← peelListPrefix vIn
                    for pos in [:inItems.size] do
                      let view := inItems[pos]!
                      let viewW ← whnf view
                      let some #[viewed, vwExpr] :=
                        argumentsOf? viewW `CIL.Safety.ArgumentView.mk 2 | continue
                      let some (deltaExpr, isExactRef) ← matchViewOffset viewed ref | continue
                      let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                      let some carriedCall ← transportValidCall ctx vProof vMem vIn mem | continue
                      let some memPrf ← mkListMemProof viewTy vIn pos | continue
                      let savedTry ← saveState
                      try
                        let snapPrf ← mkAppM `CIL.Safety.ValidCall.input_snapshot
                          #[carriedCall, view, memPrf]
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
              let viewTy := mkConst `CIL.Safety.ArgumentView
              let tryValidCalls (valids : Array (Expr × Expr)) : TacticM Bool := do
                for (vProof, outputs) in valids do
                  let (outItems, _) ← peelListPrefix outputs
                  for pos in [:outItems.size] do
                    let view := outItems[pos]!
                    let viewW ← whnf view
                    let some #[viewed, viewWidthExpr] :=
                      argumentsOf? viewW `CIL.Safety.ArgumentView.mk 2 | continue
                    let some (deltaExpr, isExactRef) ← matchViewOffset viewed ref | continue
                    let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                    let some memPrf ← mkListMemProof viewTy outputs pos | continue
                    let savedTry ← saveState
                    try
                      if isExactRef && (← withNewMCtxDepth (isDefEq viewWidthExpr widthExpr)) then
                        let proof ← mkAppM `CIL.Safety.ValidCall.writable
                          #[vProof, view, memPrf]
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
                                #[vProof, view, memPrf, mkNatLit wNat, posPrf, inPrf]
                            else if env.contains `CIL.Safety.ValidCall.output_slice then
                              let inPrf ← mkDecideProof
                                (← mkAppM ``LE.le #[mkNatLit (deltaNat + wNat), mkNatLit vwNat])
                              mkAppM `CIL.Safety.ValidCall.output_slice
                                #[vProof, view, memPrf, mkNatLit deltaNat, mkNatLit wNat,
                                  posPrf, inPrf]
                            else throwError "No output_slice lemma"
                            if ← isDefEq (← inferType proof) target then
                              mvar.assign proof
                              return true
                      savedTry.restore
                    catch _ => savedTry.restore
                return false
              let trySliceWrite (baseRef baseWidthExpr baseAcc : Expr) : TacticM Bool := do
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
                  if let some carried ← transportValidCall ctx vProof vMem vIn mem then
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
      let getTransportedValid (idx : Nat) : TacticM (Option (Expr × Expr × Expr)) := do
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
      let mkReadSliceWitness (rProof rRef rWidth targetRef targetWidth : Expr) :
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
      let mkExistsRead (readPrf : Expr) : MetaM (Option Expr) := do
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
      let findReadableWitness (item : Expr) : TacticM (Option Expr) := do
        let itemW ← whnf item
        let itemRefWidth? := argumentsOf? itemW `CIL.Safety.ArgumentView.mk 2
        -- 1. Direct `ValidCall` exact match.
        let tryValidExact (valids : Array (Expr × Expr × Expr)) : TacticM (Option Expr) := do
          for (vDecl, vIn, _) in valids do
            let (vInItems, _) ← peelListPrefix vIn
            for pos in [:vInItems.size] do
              if ← withNewMCtxDepth (isDefEq vInItems[pos]! item) then
                if let some memPrf ← mkListMemProof viewTy vIn pos then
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
          let tryValidSlice (valids : Array (Expr × Expr × Expr)) : TacticM (Option Expr) := do
            if env.contains `CIL.Safety.ValidCall.input_snapshot then
              for (vDecl, vIn, _) in valids do
                let (vInItems, _) ← peelListPrefix vIn
                for pos in [:vInItems.size] do
                  let vItem := vInItems[pos]!
                  let some #[viewed, vwExpr] :=
                    argumentsOf? (← whnf vItem) `CIL.Safety.ArgumentView.mk 2 | continue
                  if (← matchViewOffset viewed ref).isNone then continue
                  if let some memPrf ← mkListMemProof viewTy vIn pos then
                    try
                      let snap ← mkAppM `CIL.Safety.ValidCall.input_snapshot #[vDecl, vItem, memPrf]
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
          -- 6. Lazy `earlierReads` (check `matchViewOffset` BEFORE `transportRead`).
          for (rMem, rRef, rWidth, _, rDecl) in earlierReads do
            if (← matchViewOffset rRef ref).isNone then continue
            if let some carried ← transportRead ctx rDecl rMem rRef rWidth mem then
              if let some rPrf ← mkReadSliceWitness carried rRef rWidth ref width then
                if let some ex ← mkExistsRead rPrf then return some ex
        return none
      let mkWriteSliceWitness (aProof aRef aWidth targetRef targetWidth : Expr) :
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
      let findWritableWitness (item : Expr) : TacticM (Option Expr) := do
        let itemW ← whnf item
        let itemRefWidth? := argumentsOf? itemW `CIL.Safety.ArgumentView.mk 2
        let tryValidOut (valids : Array (Expr × Expr × Expr)) : TacticM (Option Expr) := do
          for (vDecl, _, vOut) in valids do
            let (vOutItems, _) ← peelListPrefix vOut
            for pos in [:vOutItems.size] do
              let vItem := vOutItems[pos]!
              if ← withNewMCtxDepth (isDefEq vItem item) then
                if let some memPrf ← mkListMemProof viewTy vOut pos then
                  try return some (← mkAppM `CIL.Safety.ValidCall.writable #[vDecl, item, memPrf])
                  catch _ => pure ()
              if let some #[ref, width] := itemRefWidth? then
                let some #[viewed, vwExpr] :=
                  argumentsOf? (← whnf vItem) `CIL.Safety.ArgumentView.mk 2 | continue
                let some (deltaExpr, isExactRef) ← matchViewOffset viewed ref | continue
                let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                let some wNat ← getNatValue? (← whnf width) | continue
                let some vwNat ← getNatValue? (← whnf vwExpr) | continue
                if 0 < wNat && deltaNat + wNat ≤ vwNat then
                  if let some memPrf ← mkListMemProof viewTy vOut pos then
                    try
                      let posPrf ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit wNat])
                      if isExactRef && deltaNat == 0 &&
                          env.contains `CIL.Safety.ValidCall.output_slice_zero then
                        let inPrf ← mkDecideProof
                          (← mkAppM ``LE.le #[mkNatLit wNat, mkNatLit vwNat])
                        return some (← mkAppM `CIL.Safety.ValidCall.output_slice_zero
                          #[vDecl, vItem, memPrf, mkNatLit wNat, posPrf, inPrf])
                      else if env.contains `CIL.Safety.ValidCall.output_slice then
                        let inPrf ← mkDecideProof
                          (← mkAppM ``LE.le #[mkNatLit (deltaNat + wNat), mkNatLit vwNat])
                        return some (← mkAppM `CIL.Safety.ValidCall.output_slice
                          #[vDecl, vItem, memPrf, mkNatLit deltaNat, mkNatLit wNat, posPrf, inPrf])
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
        return none
      -- Solve optional abstract tails from an existing `ValidCall` at `mem` (or transported).
      let findTailProof (tail? : Option Expr) (isInput : Bool) :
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
    let matchOutProj? (outFVar : FVarId) (e : Expr) : MetaM (Option Nat) := do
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
      else if let some (_, lhs, rhs) := pt.eq? then
        let l := lhs.consumeMData
        let r := rhs.consumeMData
        if memEq?.isNone && afterFVar?.isSome then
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
    let tryFastRunReplace : TacticM (Option (Bool × Bool)) := do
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
    let replaceGoalFVar (fvar : FVarId) (rhs eqProof : Expr) : TacticM Bool := do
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
      let stepRet (retFacts : Array Term) : TacticM Unit := do
        evalTactic (← `(tactic| cil_strict cil_refine_by CIL.Safety.run_return_exists
          $methodFound $instructionFound
          (by cil_checked_step_normalized [$[$retFacts:term],*])
          (by cil_checked_side [$[$retFacts:term],*]) ?_))
        -- What is left at a return is the method's postcondition, of the memory the body left
        -- when the frame owns nothing.
        evalTactic (← `(tactic| cil_frame_exit))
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
    let advanceWithPostEqFallback (curFacts : Array Term) : TacticM Unit := do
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
    if ![``CIL.Instruction.ldobj, ``CIL.Instruction.ldind,
        ``CIL.Instruction.ldfld].contains operation && (← cilOnlyInputFacts operation facts) then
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
/-- As `cil_contract_steps`, but stop silently once `continuation` closes the goal. -/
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
/-- Cache a continuation and adapt an existing WP proof once, retaining contextual elaboration. -/
def cilContractContinuation (continuation : Term) : TacticM (Term × TSyntax `tactic) :=
  withMainContext do
  let saved ← saveState
  try
    unless continuation.raw.isIdent || continuation.raw.isOfKind ``Lean.Parser.Term.app do
      throwError "The continuation requires its reached goal"
    let proof ← Term.withoutErrToSorry <| Term.withSynthesize <|
      Term.elabTerm continuation none
    let proof ← instantiateMVars proof
    if proof.hasMVar then throwError "The continuation requires its reached goal"
    let direct ← Term.exprToSyntax proof
    let suffix ← if (← Meta.whnfUntil (← Meta.inferType proof) ``WP).isSome then
      let adapted ← Term.withoutErrToSorry <| Term.withSynthesize <|
        Term.elabTerm (← `(term| CIL.Safety.WP.adequate.mp $direct)) none
      Term.exprToSyntax adapted
    else pure direct
    pure (direct, ← `(tactic| exact $suffix))
  catch _ =>
    -- Contextual terms still receive each reached goal as their expected type.
    saved.restore
    pure (continuation, ← `(tactic| first
      | exact $continuation | exact CIL.Safety.WP.adequate.mp $continuation))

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
              return (← withNewMCtxDepth (isDefEq m memory)) &&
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
      if (← instantiateMVars decl.type).consumeMData.isAppOfArity ``WritableHomes 4 then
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

open Lean Elab Tactic Meta in
/-- Expose stable, accessible aliases on each remaining goal after a walk: `lastCall`,
    `walkBelow`, `lastCallBelow`, `walkHomes`, `lastCallHomes`, `lastCallGrown`, `lastCallPost`,
    `lastLocalMemory`, `lastLocalWrite`, and (on postcondition goals with `leaveFrame`)
    `frameLeaveBelow`, `frameReadback`, and `frameConfined`. `Prop` aliases are introduced as
    tagged `have` hypotheses so `generalize ... at *` never reverts proof terms, while
    `lastLocalMemory` stays a `let` alias. Also transports registered `@[cil_input_below]` terms
    in the goal target back to caller memory. Never shadows user bindings. -/
def exposeWalkTailNames (initialNumIndices : Nat) (initialMem? endMem? : Option Expr) :
    TacticM Unit := do
  let env ← getEnv
  let mut updatedGoals : Array MVarId := #[]
  for goal in ← getGoals do
    if ← goal.isAssigned then continue
    let nextGoal ← goal.withContext do
      let lctx ← getLCtx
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
      let leaveApp? : Option Expr :=
        if (headRunTerm? target).isNone then
          target.find? (·.isAppOfArity ``CIL.Safety.leaveFrame 2)
        else none
      let hasNewerCall := lctx.any fun d =>
        !d.isImplementationDetail && !isWalkTailAlias d &&
          d.type.consumeMData.isAppOf ``CIL.Safety.CallResult &&
          match prevAliasedCallIdx? with
          | some prevIdx => d.index > prevIdx
          | none => true
      if lctx.numIndices ≤ initialNumIndices && !hasNewerCall && leaveApp?.isNone then
        return curGoal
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
      let bestBelowFor (targetMem : Expr) (allowEntrySynthesis : Bool) :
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
      let getRawLeEdges : MetaM (Array (Expr × Expr × MetaM (Option Expr))) := do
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
      let findNextIdentityLe (srcMem dstMem : Expr) : MetaM (Option Expr) := do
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
      let findLastCallPost : MetaM (Option (Expr × Expr)) := do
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
      -- When the walk finishes at a non-`run` postcondition containing `leaveFrame frame final`,
      -- automatically derive `frameLeaveBelow`, `frameReadback`, and `frameConfined` (including
      -- frames carrying `ConstructStorage` temporaries and/or local homes).
      let findLeaveFrameFacts :
          TacticM (Option (Expr × Expr) × Option (Expr × Expr) × Option (Expr × Expr)) := do
        let some leaveApp := leaveApp? | return (none, none, none)
        let #[leaveFrameExpr, leaveFinalMem] := leaveApp.getAppArgs | return (none, none, none)
        -- Candidate caller memories ordered earliest-first in `lctx`.
        let mut rawCallers : Array Expr := callerMems
        for decl in lctx do
          if decl.isImplementationDetail || isWalkTailAlias decl then continue
          let dt := (← instantiateMVars decl.type).consumeMData
          if let some #[vMem, _, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
            if !(← rawCallers.anyM fun m => exprMemEq m vMem) then
              rawCallers := rawCallers.push vMem
        if let some initMem := initialMem? then
          if !(← rawCallers.anyM fun m => exprMemEq m initMem) then
            rawCallers := rawCallers.push initMem
        let rankMem (m : Expr) : Nat := match m.consumeMData with
          | .fvar fid => match lctx.find? fid with
            | some d => d.index
            | none => lctx.numIndices
          | _ => lctx.numIndices
        let sortedCallers := rawCallers.qsort fun a b => rankMem a < rankMem b
        if sortedCallers.isEmpty then return (none, none, none)
        -- Collect `ConstructStorage`, `enterFrame`, `WritableHomes`, and `LE.le` witnesses once.
        let mut storages : Array (Expr × Expr × Expr × Expr) := #[]
        let mut enterFrames : Array (Expr × Expr × Expr) := #[]
        let mut writableHomeDecls : Array (Expr × Expr × Expr × Expr) := #[]
        let mut leFacts : Array (Expr × Expr × Expr) := #[]
        for decl in lctx do
          if decl.isImplementationDetail || isWalkTailAlias decl then continue
          let dt := (← instantiateMVars decl.type).consumeMData
          if let some #[cBefore, cUpd, cTemp, _] :=
              argumentsOf? dt `CIL.Safety.ConstructStorage 4 then
            storages := storages.push (cBefore, cUpd, cTemp, decl.toExpr)
          else if let some #[_, lower, kinds, slots] :=
              argumentsOf? dt `CIL.Safety.WritableHomes 4 then
            writableHomeDecls := writableHomeDecls.push (lower, kinds, slots, decl.toExpr)
          else if let some #[_, lower, kinds, slots] :=
              argumentsOf? dt `CIL.Safety.CompleteWritableHomes 4 then
            if env.contains `CIL.Safety.CompleteWritableHomes.writable then
              try
                let w ← mkAppM `CIL.Safety.CompleteWritableHomes.writable #[decl.toExpr]
                writableHomeDecls := writableHomeDecls.push (lower, kinds, slots, w)
              catch _ => pure ()
          else if let some #[_, _, leLhs, leRhs] := argumentsOf? dt ``LE.le 4 then
            leFacts := leFacts.push (leLhs.consumeMData, leRhs.consumeMData, decl.toExpr)
          else if let some (_, lhs, rhs) := dt.eq? then
            if let some #[_, _, src] := argumentsOf? lhs `CIL.Safety.enterFrame 3 then
              if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                if let some #[_, _, ef, _] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
                  enterFrames := enterFrames.push (src, ef, decl.toExpr)
          else if let .const structName _ := dt.getAppFn then
            if structName.getRoot != `CIL && structName != ``Eq && structName != ``And then
              for fn in findStructFieldsByEqLhsHead env structName `CIL.Safety.enterFrame do
                try
                  let proj ← mkProjection decl.toExpr fn
                  let pt := (← instantiateMVars (← inferType proj)).consumeMData
                  if let some (_, lhs, rhs) := pt.eq? then
                    if let some #[_, _, src] := argumentsOf? lhs `CIL.Safety.enterFrame 3 then
                      if let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                        if let some #[_, _, ef, _] := argumentsOf? (← whnfR pair) ``Prod.mk 4 then
                          enterFrames := enterFrames.push (src, ef, proj)
                catch _ => pure ()
        for (_, hTy, hVal) in completeHomes do
          if let some #[_, lower, kinds, slots] :=
              argumentsOf? hTy.consumeMData `CIL.Safety.CompleteWritableHomes 4 then
            if env.contains `CIL.Safety.CompleteWritableHomes.writable then
              try
                let w ← mkAppM `CIL.Safety.CompleteWritableHomes.writable #[hVal]
                writableHomeDecls := writableHomeDecls.push (lower, kinds, slots, w)
              catch _ => pure ()
        let proveIdFresh (callerMem callerNext idExpr : Expr) : MetaM (Option Expr) := do
          for (leL, leR, p) in leFacts do
            if (← withNewMCtxDepth (isDefEq leL callerNext)) &&
                (← withNewMCtxDepth (isDefEq leR idExpr)) then
              return some p
          let idN ← normalizeAlloc idExpr
          if env.contains `CIL.Safety.ConstructStorage.fresh_le then
            for (cBefore, _, cTemp, sExpr) in storages do
              let tempAlloc := mkApp (mkConst ``Reference.allocation) cTemp
              if ← withNewMCtxDepth (isDefEq tempAlloc idN) then
                if let some grown ← findNextIdentityLe callerMem cBefore then
                  try
                    let freshLe ← mkAppM `CIL.Safety.ConstructStorage.fresh_le #[sExpr]
                    return some (← mkAppM ``Nat.le_trans #[grown, freshLe])
                  catch _ => pure ()
          if env.contains `CIL.Safety.WritableHomes.home_bound then
            for (lower, _, slots, wExpr) in writableHomeDecls do
              unless ← withNewMCtxDepth (isDefEq lower callerNext) do continue
              let (slotItems, _) ← peelListPrefix slots
              for idx in [:slotItems.size] do
                let some #[kindExpr, homeRef] :=
                    argumentsOf? (← whnf slotItems[idx]!) ``LocalSlot.bytes 2 | continue
                let homeAlloc := mkApp (mkConst ``Reference.allocation) homeRef
                if ← withNewMCtxDepth (isDefEq homeAlloc idN) then
                  try
                    let slotTy ← inferType slots
                    let optSome := mkApp2 (mkConst ``Option.some [Level.zero])
                      (mkConst ``LocalSlot) slotItems[idx]!
                    let getElemApp ← mkAppM ``GetElem?.getElem? #[slots, mkNatLit idx]
                    let eqTy ← mkEq getElemApp optSome
                    let slotEq := mkApp2 (mkConst ``id [Level.zero]) eqTy (← mkEqRefl optSome)
                    let _ := slotTy
                    return some (← mkAppM `CIL.Safety.WritableHomes.home_bound
                      #[wExpr, mkNatLit idx, kindExpr, homeRef, slotEq])
                  catch _ => pure ()
          return none
        let enterOwnedFresh? (callerMem targetOwned : Expr) : MetaM (Option Expr) := do
          unless env.contains ``CIL.Safety.enterFrame_fresh do return none
          for (src, ef, setupExpr) in enterFrames do
            unless ← exprMemEq src callerMem do continue
            let efOwned := mkApp (mkConst ``Frame.owned) ef
            if ← withNewMCtxDepth (isDefEq efOwned targetOwned) then
              try
                let fresh ← mkAppOptM ``CIL.Safety.enterFrame_fresh
                  #[none, none, none, none, none, some setupExpr]
                let ownedBounds ← mkAppM ``And.right #[fresh]
                let proof ← withLocalDeclD `id (mkConst ``Nat) fun idVar => do
                  let memTy ← mkAppM ``Membership.mem #[efOwned, idVar]
                  withLocalDeclD `hMem memTy fun hMemVar => do
                    let bound ← mkAppM ``And.left #[mkApp2 ownedBounds idVar hMemVar]
                    mkLambdaFVars #[idVar, hMemVar] bound
                return some proof
              catch _ => pure ()
          return none
        let proveOwnedListFresh (callerMem callerNext ownedList : Expr) :
            MetaM (Option Expr) := do
          let mut cur := ownedList.consumeMData
          let mut headProofs : Array (Expr × Expr) := #[]
          let mut tailProof? : Option Expr := none
          for _ in [:32] do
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
        let mut hitCaller? : Option (Expr × Expr × Expr) := none
        for callerMem in sortedCallers do
          let callerNext := mkApp (mkConst ``Memory.nextIdentity) callerMem
          let frameOwned := mkApp (mkConst ``Frame.owned) leaveFrameExpr
          if let some rawOwned ← proveOwnedListFresh callerMem callerNext frameOwned then
            let expectedTy ← withLocalDeclD `id (mkConst ``Nat) fun idVar => do
              let memTy ← mkAppM ``Membership.mem #[frameOwned, idVar]
              let leTy ← mkAppM ``LE.le #[callerNext, idVar]
              mkForallFVars #[idVar] (← mkArrow memTy leTy)
            if ← withNewMCtxDepth (isDefEq (← inferType rawOwned) expectedTy) then
              let typedOwned := mkApp2 (mkConst ``id [Level.zero]) expectedTy rawOwned
              hitCaller? := some (callerMem, callerNext, typedOwned)
              break
        let some (callerMem, callerNext, ownedFresh) := hitCaller? | return (none, none, none)
        let leaveBelow := mkApp4 (mkConst ``CIL.Safety.leaveFrame_preserves_memory_below)
          leaveFrameExpr leaveFinalMem callerNext ownedFresh
        let leaveBelowTy ← instantiateMVars (← inferType leaveBelow)
        -- Look for a `write preWrite outRef bytes 1 = .ok leaveFinalMem` and matching `read`
        -- at `leaveFinalMem` to derive `frameReadback` and `frameConfined`.
        let mut writeHit? : Option (Expr × Expr × Expr × Expr × Expr) := none
        for step in [:lctx.numIndices] do
          let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
          if decl.isImplementationDetail || isWalkTailAlias decl then continue
          let dt := (← instantiateMVars decl.type).consumeMData
          if let some (_, lhs, rhs) := dt.eq? then
            if let some #[wSrc, wRef, wBytes, wAlign] := argumentsOf? lhs ``CIL.Safety.write 4 then
              let okArgs? ← match argumentsOf? rhs.consumeMData ``Except.ok 3 with
                | some a => pure (some a)
                | none => pure (argumentsOf? (← whnfR rhs) ``Except.ok 3)
              if let some #[_, _, wDst] := okArgs? then
                if ← exprMemEq wDst leaveFinalMem then
                  writeHit? := some (wSrc, wRef, wBytes, wAlign, decl.toExpr)
                  break
        let some (preWrite, outRef, outBytes, outAlign, writtenProof) := writeHit?
          | return (some (leaveBelowTy, leaveBelow), none, none)
        let mut readbackHit? : Option (Expr × Expr) := none
        for step in [:lctx.numIndices] do
          let some decl := lctx.decls[lctx.numIndices - 1 - step]! | continue
          if decl.isImplementationDetail || isWalkTailAlias decl then continue
          let dt := (← instantiateMVars decl.type).consumeMData
          if let some (_, lhs, rhs) := dt.eq? then
            if let some #[rMem, rRef, rWidth, rAlign] := argumentsOf? lhs ``CIL.Safety.read 4 then
              if (← exprMemEq rMem leaveFinalMem) &&
                  (← withNewMCtxDepth (isDefEq rRef outRef)) &&
                  (← withNewMCtxDepth (isDefEq rAlign outAlign)) then
                let okArgs? ← match argumentsOf? rhs.consumeMData ``Except.ok 3 with
                  | some a => pure (some a)
                  | none => pure (argumentsOf? (← whnfR rhs) ``Except.ok 3)
                if let some #[_, _, rBytes] := okArgs? then
                  if ← withNewMCtxDepth (isDefEq rBytes outBytes) then
                    readbackHit? := some (rWidth, decl.toExpr)
                    break
        let some (outWidth, readbackProof) := readbackHit?
          | return (some (leaveBelowTy, leaveBelow), none, none)
        -- Prove `outRef.allocation < callerMem.nextIdentity` from context.
        let ctx ← collectMemoryContext
        let outAlloc := mkApp (mkConst ``Reference.allocation) outRef
        let some outOld ← proveAllocBoundLt ctx outAlloc callerNext
          | return (some (leaveBelowTy, leaveBelow), none, none)
        let frameReadback? : Option (Expr × Expr) ← try
            let shifted ← mkAppM ``MemoryBelow.read
              #[leaveBelow, outRef, outOld, outWidth, outAlign]
            let rb ← mkEqTrans shifted readbackProof
            let rbTy ← instantiateMVars (← inferType rb)
            match ← transportAllInputsFact rb rbTy with
            | some (tTy, tPrf) => pure (some (tTy, tPrf))
            | none => pure (some (rbTy, rb))
          catch _ => pure none
        -- Derive `frameConfined : Confined [(outRef, outWidth)] callerMem (leaveFrame ...)` when
        -- `preWrite` connects back to `callerMem` via `MemoryBelow` + growth (including through
        -- `ConstructStorage` + `CallResult.framed`) and `outBytes.length = outWidth`.
        let frameConfined? : Option (Expr × Expr) ← try
            let mut keptPre? : Option Expr ←
              if ← exprMemEq callerMem preWrite then
                pure (some (← mkAppM ``MemoryBelow.refl #[callerNext, callerMem]))
              else pure none
            if keptPre?.isNone then
              keptPre? ← chainPreconditionBelow ctx callerNext callerMem preWrite
            if keptPre?.isNone && env.contains `CIL.Safety.ConstructStorage.confined_nil then
              for (cBefore, cUpd, _, sExpr) in storages do
                for decl in lctx do
                  if decl.isImplementationDetail || isWalkTailAlias decl then continue
                  let dt := (← instantiateMVars decl.type).consumeMData
                  if let some #[_, _, _, _, _, _, callSrc, callDst, _] :=
                      argumentsOf? dt ``CIL.Safety.CallResult 9 then
                    if (← exprMemEq callSrc cUpd) && (← exprMemEq callDst preWrite) then
                      let framed ← mkAppM ``CIL.Safety.CallResult.framed #[decl.toExpr]
                      let cNil ← mkAppM `CIL.Safety.ConstructStorage.confined_nil #[sExpr, framed]
                      let cBelow ← mkAppM ``Confined.nil_memoryBelow #[cNil]
                      if ← exprMemEq callerMem cBefore then
                        keptPre? := some cBelow
                        break
                      else if let some preBelow ←
                          chainPreconditionBelow ctx callerNext callerMem cBefore then
                        if let some cGrown ← findNextIdentityLe callerMem cBefore then
                          let weakened ← mkAppM ``MemoryBelow.weaken #[cBelow, cGrown]
                          keptPre? := some (← mkAppM ``MemoryBelow.trans #[preBelow, weakened])
                          break
                if keptPre?.isSome then break
            let some keptPre := keptPre? | pure none
            let some growsPre ← findNextIdentityLe callerMem preWrite | pure none
            let lenEqTy ← mkEq (← mkAppM ``List.length #[outBytes]) outWidth
            let lenProof? : Option Expr ← do
              let lenLhs ← mkAppM ``List.length #[outBytes]
              if ← withNewMCtxDepth (isDefEq lenLhs outWidth) then
                pure (some (← mkEqRefl outWidth))
              else
                let lenMVar ← mkFreshExprMVar (some lenEqTy)
                let savedLen ← saveState
                let mut lenSimps : Array Term := #[
                  mkCIdent ``CIL.Safety.numberBytes_length,
                  mkCIdent ``List.length_append,
                  mkCIdent ``List.length_replicate,
                  mkCIdent ``List.length_cons,
                  mkCIdent ``List.length_nil,
                  mkCIdent ``Nat.reduceAdd,
                  mkCIdent ``Nat.reduceMul]
                if env.contains `CIL.Safety.ArgumentView.bytes_length then
                  lenSimps := lenSimps.push (mkCIdent `CIL.Safety.ArgumentView.bytes_length)
                if env.contains `CIL.Safety.sequentialWordBytes_length then
                  lenSimps := lenSimps.push (mkCIdent `CIL.Safety.sequentialWordBytes_length)
                let rem ← try
                    Tactic.run lenMVar.mvarId! do
                      evalTactic (← `(tactic| (
                        try simp only [$[$lenSimps:term],*]
                        all_goals (first | rfl | assumption | decide))))
                  catch _ => pure [lenMVar.mvarId!]
                if rem.isEmpty then
                  pure (some (← instantiateMVars lenMVar))
                else
                  savedLen.restore
                  pure none
            let some lenProof := lenProof? | pure none
            let confined ← mkAppM ``Confined.write_after_below_leaveFrame
              #[keptPre, growsPre, writtenProof, lenProof, ownedFresh]
            pure (some (← instantiateMVars (← inferType confined), confined))
          catch _ => pure none
        return (some (leaveBelowTy, leaveBelow), frameReadback?, frameConfined?)
      let (frameLeaveBelow?, frameReadback?, frameConfined?) ← findLeaveFrameFacts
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
      if let some (frbTy, frbVal) := frameReadback? then
        curGoal ← assertAlias curGoal `frameReadback frbTy frbVal
      if let some (fcTy, fcVal) := frameConfined? then
        curGoal ← assertAlias curGoal `frameConfined fcTy fcVal
      return curGoal
    updatedGoals := updatedGoals.push nextGoal
  setGoals updatedGoals.toList

open Lean Elab Tactic Meta in
/-- Execute `cil_contract_steps` on the focused goal: prepare facts, take at least one step,
    then repeat depth-first across resulting subgoals, exposing `lastCall` and `walkBelow` on
    remaining goals. -/
private def runContractSteps (facts : Array Term) (rewritePurePost : Bool := true) :
    TacticM Unit := do
  let (initialNumIndices, initialMem?) ← withMainContext do
    return ((← getLCtx).numIndices, goalExecMemory? (← instantiateMVars (← getMainTarget)))
  let prepared ← prepareStepFacts facts
  withMainContext <| evalTactic (← `(tactic| cil_contract_prepare [$[$prepared:term],*]))
  let prepared ← reprepareAfterMixedEntry initialNumIndices facts prepared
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
    let (initialNumIndices, initialMem?) ← withMainContext do
      return ((← getLCtx).numIndices, goalExecMemory? (← instantiateMVars (← getMainTarget)))
    let prepared ← prepareStepFacts facts.getElems
    withMainContext <| evalTactic (← `(tactic| cil_contract_prepare [$[$prepared:term],*]))
    let prepared ← reprepareAfterMixedEntry initialNumIndices facts.getElems prepared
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
    let (initialNumIndices, initialMem?) ← withMainContext do
      return ((← getLCtx).numIndices, goalExecMemory? (← instantiateMVars (← getMainTarget)))
    let prepared ← prepareStepFacts facts.getElems
    let (direct, finish) ← cilContractContinuation continuation
    withMainContext <| evalTactic (← `(tactic| (first
      | (cil_strict exact $direct)
      | (
        cil_contract_prepare [$[$prepared:term],*]))))
    unless (← getGoals).isEmpty do
      let prepared ← reprepareAfterMixedEntry initialNumIndices facts.getElems prepared
      withMainContext <| evalTactic (← `(tactic| (
        cil_normal_run
          repeat first
          | (cil_strict $finish)
          | cil_contract_step_normalized [$[$prepared:term],*])))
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
  let tryCall (stepFacts : Array Term) : TacticM Unit := do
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
  let clearStaleCallAliases (g : MVarId) : MetaM MVarId := do
    let mut cur := g
    for aliasName in #[`lastCallPost, `lastCallGrown, `lastCallHomes,
        `lastCallBelow, `lastCall] do
      cur ← cur.withContext do
        match (← getLCtx).findFromUserName? aliasName with
        | some d => if isWalkTailAlias d then cur.tryClear d.fvarId else pure cur
        | none => pure cur
    return cur
  let dischargeAfterCall (stepFacts : Array Term) : TacticM Unit := do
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
          return (← withNewMCtxDepth (isDefEq m memory)) &&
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

end CIL.Safety
