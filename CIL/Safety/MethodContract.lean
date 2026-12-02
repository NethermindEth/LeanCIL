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
    {left right : Nat} {writing : Bool} {first second : List (BitVec 8)}
    (covered : access m2 base (left + right) 1 writing = .ok ())
    (wLow : CIL.Safety.write m0 base first 1 = .ok m1) (lowLen : first.length = left)
    (wHigh : CIL.Safety.write m1 { base with offset := base.offset + left } second 1 = .ok m2)
    (highLen : second.length = right) :
    Confined [(base, left + right)] m0 m2 ∧
      read m2 base left 1 = .ok first ∧
      read m2 base (left + right) 1 = .ok (first ++ second) := by
  have cLow : Confined [(base, left + right)] m0 m1 := Confined.write_prefix wLow (by omega)
  have cHigh : Confined [(base, left + right)] m1 m2 := Confined.write_offset wHigh (by omega)
  have ⟨rLow, rFull⟩ := read_after_two_writes covered wLow lowLen wHigh highLen
  exact ⟨cLow.trans cHigh, rLow, rFull⟩

/-- After an initial confined write to `[(base, left + right)]` with lower readback `first`,
    intervening allocations and writes above `watermark` followed by a rewrite of the upper
    `right` bytes keep confinement on `[(base, left + right)]` and compose the full readback. -/
theorem Confined.repair_upper_write {m0 m1 m2 m3 : Memory} {base : Reference}
    {watermark left right : Nat} {writing : Bool} {first second : List (BitVec 8)}
    (initial : Confined [(base, left + right)] m0 m1)
    (low : read m1 base left 1 = .ok first)
    (below : MemoryBelow watermark m1 m2) (grown : m1.nextIdentity ≤ m2.nextIdentity)
    (old : base.allocation < watermark) (within : m0.nextIdentity ≤ watermark)
    (wHigh : CIL.Safety.write m2 { base with offset := base.offset + left } second 1 = .ok m3)
    (highLen : second.length = right)
    (covered : access m3 base (left + right) 1 writing = .ok ()) :
    Confined [(base, left + right)] m0 m3 ∧
      read m3 base left 1 = .ok first ∧
      read m3 base (left + right) 1 = .ok (first ++ second) := by
  have lowMid : read m2 base left 1 = .ok first := (below.read base old left 1).trans low
  have cMid : Confined [(base, left + right)] m0 m2 :=
    initial.then_below (below.weaken within) grown
  have cHigh : Confined [(base, left + right)] m2 m3 := Confined.write_offset wHigh (by omega)
  have ⟨rLow, rFull⟩ := read_after_high_write covered lowMid wHigh highLen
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
/-- Closes a `Memory.WellFormed` goal from a local hypothesis or a `ValidCall`, `EntryMemory`,
    `LoopFrame`, or `Checked.entryMemory` hypothesis in scope. -/
elab "cil_well_formed_side" : tactic => withMainContext do
  let env ← getEnv
  let target ← instantiateMVars (← getMainTarget)
  let some #[memory] := argumentsOf? target ``Memory.WellFormed 1
    | throwError "Expected a Memory.WellFormed goal"
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let type := (← instantiateMVars declaration.type).consumeMData
    if ← isDefEq type target then
      (← getMainGoal).assign declaration.toExpr
      return
    if let some #[callMem, _, _] := argumentsOf? type `CIL.Safety.ValidCall 3 then
      if ← isDefEq callMem memory then
        let proj ← mkAppM `CIL.Safety.ValidCall.wellFormed #[declaration.toExpr]
        (← getMainGoal).assign proj
        return
    if let some #[_, entryMem] := argumentsOf? type `CIL.Safety.EntryMemory 2 then
      if ← isDefEq entryMem memory then
        let proj ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[declaration.toExpr]
        (← getMainGoal).assign proj
        return
    if let some #[_, _, fMem, _, _, _] := argumentsOf? type `CIL.Safety.LoopFrame 6 then
      if (← isDefEq fMem memory) && env.contains `CIL.Safety.LoopFrame.wellFormed then
        let proj ← mkAppM `CIL.Safety.LoopFrame.wellFormed #[declaration.toExpr]
        (← getMainGoal).assign proj
        return
    if let .const structName _ := type.getAppFn then
      if let some info := getStructureInfo? env structName then
        if info.fieldNames.contains `entryMemory && env.contains `CIL.Safety.EntryMemory.wellFormed
            then
          try
            let proj ← mkProjection declaration.toExpr `entryMemory
            let pType := (← instantiateMVars (← inferType proj)).consumeMData
            if let some #[_, entryMem] := argumentsOf? pType `CIL.Safety.EntryMemory 2 then
              if ← isDefEq entryMem memory then
                let wf ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[proj]
                (← getMainGoal).assign wf
                return
          catch _ => pure ()
        if info.fieldNames.size ≤ 8 && structName.getRoot != `CIL then
          for fieldName in info.fieldNames do
            try
              let proj ← mkProjection declaration.toExpr fieldName
              let pType := (← instantiateMVars (← inferType proj)).consumeMData
              if let some #[callMem, _, _] := argumentsOf? pType `CIL.Safety.ValidCall 3 then
                if ← isDefEq callMem memory then
                  let wf ← mkAppM `CIL.Safety.ValidCall.wellFormed #[proj]
                  (← getMainGoal).assign wf
                  return
              else if pType.isAppOfArity ``Memory.WellFormed 1 then
                if ← isDefEq pType.appArg! memory then
                  (← getMainGoal).assign proj
                  return
            catch _ => pure ()
  throwError "No Memory.WellFormed evidence found in local context"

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
        if structName.getRoot != `CIL && structName != ``Eq && structName != ``And then
          if let some info := getStructureInfo? env structName then
            if info.fieldNames.size ≤ 8 then
              for fieldName in info.fieldNames do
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
      | cil_strict refine CIL.Safety.invoke_exists_of_run
          (by cil_lookup [$[$facts:term],*])
          (by cil_checked_side [$[$facts:term],*])
          (by cil_checked_side [$[$facts:term],*]) ?_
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

open Lean Meta in
/-- Unfold `MethodContract.pre` and recursively split every `And` goal (and consumer `Prop`
    structures whose fields are propositions) into atomic conjuncts, closing any whole
    conjunction already proved by an assumption before splitting it. -/
private partial def splitAndGoals (goals : List MVarId) : MetaM (List MVarId) := do
  let mut out : List MVarId := []
  for goal in goals do
    let raw ← goal.withContext do
      let t := (← instantiateMVars (← goal.getType)).consumeMData
      if t.isAppOf ``MethodContract.pre || t.isProj then
        match ← unfoldDefinition? t with
        | some u => pure u.headBeta
        | none =>
          match ← reduceProj? t with
          | some u => pure u.headBeta
          | none => pure t
      else pure t
    let rawHead := raw.consumeMData.getAppFn
    -- Keep atomic CIL world/call/equality/apartness goals folded so `whnf` never unfolds
    -- `StaticWorldValid` (or large static descriptor lists) or destroys `Ne`/`Apart`.
    if rawHead.isConstOf `CIL.Safety.StaticWorldValid ||
        rawHead.isConstOf `CIL.Safety.StaticRegistryValid ||
        rawHead.isConstOf `CIL.Safety.ValidCall ||
        rawHead.isConstOf ``Memory.WellFormed ||
        rawHead.isConstOf ``Eq ||
        rawHead.isConstOf ``Ne ||
        rawHead.isConstOf ``Not ||
        rawHead.isConstOf ``CIL.Safety.Apart ||
        rawHead.isConstOf ``CIL.Safety.WordsDisjoint then
      -- Defer to `closeConjunctByHead` instead of running unfiltered `assumptionCore`, which
      -- would unfold `read`/`access` equalities against unrelated hypotheses.
      let goal' ← goal.replaceTargetDefEq raw
      out := out ++ [goal']
      continue
    if ← goal.assumptionCore then continue
    let target ← goal.withContext do whnf raw
    let goal' ← goal.replaceTargetDefEq target
    if target.isAppOfArity ``And 2 then
      if ← goal'.assumptionCore then continue
      let subgoals ← goal'.apply (mkConst ``And.intro)
      out := out ++ (← splitAndGoals subgoals)
    else if let .const structName levels := target.getAppFn then
      if ← isSplitPropStructure structName then
        if ← goal'.assumptionCore then continue
        let some (.inductInfo ind) := (← getEnv).find? structName | out := out ++ [goal']; continue
        let [ctorName] := ind.ctors | out := out ++ [goal']; continue
        let subgoals ← goal'.apply (mkConst ctorName levels)
        out := out ++ (← splitAndGoals subgoals)
      else
        out := out ++ [goal']
    else
      out := out ++ [goal']
  return out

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
    let targetMemRef? : Option (Expr × Expr) := match target.eq? with
      | some (_, lhs, _) =>
        let l := lhs.consumeMData
        if l.isAppOfArity ``CIL.Safety.read 4 || l.isAppOfArity ``CIL.Safety.access 5 ||
            l.isAppOfArity ``CIL.Safety.form 2 then
          some (l.getAppArgs[0]!, l.getAppArgs[1]!)
        else none
      | none => none
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let dType := (← instantiateMVars decl.type).consumeMData
      let dHead? := match dType.eq? with
        | some (_, lhs, _) => lhs.consumeMData.getAppFn.constName?
        | none => dType.getAppFn.constName?
      if targetHead?.isSome && dHead?.isSome && targetHead? != dHead? then
        continue
      if let some (tMem, tRef) := targetMemRef? then
        let some (_, dlhs, _) := dType.eq? | continue
        let dl := dlhs.consumeMData
        if dl.getAppNumArgs < 2 then continue
        let dMem := dl.getAppArgs[0]!.consumeMData
        let dRef := dl.getAppArgs[1]!.consumeMData
        let tMemC := tMem.consumeMData
        let tRefC := tRef.consumeMData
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
/-- Extract `(whProof, hMem, lower, slots)` from a `WritableHomes`, `CompleteWritableHomes`,
    `NumericHomes`, `LoopFrame`, or `bind_entry` `Checked` structure. When `mem?` is `some mem`,
    requires `hMem` to be definitionally equal to `mem`. -/
private def writableHomesFromPair? (proof type : Expr) (mem? : Option Expr := none) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let env ← getEnv
  let dt := type.consumeMData
  let matchesMem (hMem : Expr) : MetaM Bool := match mem? with
    | none => pure true
    | some mem => withNewMCtxDepth (isDefEq hMem mem)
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
/-- Expand local hypotheses into `(proof, type)` pairs, recursively projecting `And`, consumer
    `Prop` structures (`isSplitPropStructure`), `CallResult` (`framed` and `post`), and
    `bind_entry` `Checked` fields without calling `whnf` on arbitrary declarations. -/
private partial def collectUnpackedHyps : MetaM (Array (Expr × Expr)) := do
  let env ← getEnv
  let mut out : Array (Expr × Expr) := #[]
  let rec visit (proof type : Expr) (depth : Nat) (acc : Array (Expr × Expr)) :
      MetaM (Array (Expr × Expr)) := do
    let dt := (← instantiateMVars type).consumeMData
    let mut acc := acc.push (proof, dt)
    if depth == 0 then return acc
    if let some #[left, right] := argumentsOf? dt ``And 2 then
      acc ← visit (mkApp3 (mkConst ``And.left) left right proof) left depth acc
      acc ← visit (mkApp3 (mkConst ``And.right) left right proof) right depth acc
      return acc
    if dt.isAppOfArity ``CIL.Safety.CallResult 9 then
      try
        let framed ← mkAppM ``CIL.Safety.CallResult.framed #[proof]
        acc := acc.push (framed, (← instantiateMVars (← inferType framed)).consumeMData)
        let post ← mkAppM ``CIL.Safety.CallResult.post #[proof]
        let postTy ← reduceContractPostType (← instantiateMVars (← inferType post))
        let typedPost := mkApp2 (mkConst ``id [Level.zero]) postTy post
        acc ← visit typedPost postTy (depth - 1) acc
      catch _ => pure ()
      return acc
    if let .const structName _ := dt.getAppFn then
      if let some info := getStructureInfo? env structName then
        if info.fieldNames.size ≤ 8 && (← isSplitPropStructure structName) then
          for fieldName in info.fieldNames do
            try
              let proj ← mkProjection proof fieldName
              let projTy ← instantiateMVars (← inferType proj)
              acc ← visit proj projTy (depth - 1) acc
            catch _ => pure ()
        else if info.fieldNames.contains `setup || info.fieldNames.contains `entryMemory then
          for fieldName in info.fieldNames do
            try
              let proj ← mkProjection proof fieldName
              let projTy := (← instantiateMVars (← inferType proj)).consumeMData
              unless projTy.isForall do
                let head := projTy.getAppFn
                if head.isConstOf ``Eq ||
                    head.isConstOf `CIL.Safety.EntryMemory ||
                    head.isConstOf `CIL.Safety.EntryHome ||
                    head.isConstOf `CIL.Safety.NumericEntryHome ||
                    head.isConstOf `CIL.Safety.StaticWorldValid ||
                    head.isConstOf `CIL.Safety.ValidCall ||
                    head.isConstOf `CIL.Safety.WritableHomes ||
                    head.isConstOf `CIL.Safety.CompleteWritableHomes then
                  acc := acc.push (proj, projTy)
            catch _ => pure ()
    return acc
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    out ← visit decl.toExpr decl.type 4 out
  return out

open Lean Meta in
/-- Memory relations and unpacked hypotheses gathered lazily for precondition discharge. -/
private structure PreconditionMemCtx where
  hyps : Array (Expr × Expr)
  formedAt : Array (Expr × Expr)
  enterSetups : Array (Expr × Expr × Expr)
  belowEdges : Array (Expr × Expr × Expr × Expr)
  writeEdges : Array (Expr × Expr × Expr × Expr × Expr)
  confinedEdges : Array (Expr × Expr × Expr × Expr)
  accessBelowEdges : Array (Expr × Expr × Expr × Expr)
  callEdges : Array (Expr × Expr × Expr × Expr)
  nextLeEdges : Array (Expr × Expr × Expr)

open Lean Meta in
/-- Collect unpacked hypotheses, `Memory.WellFormed` proofs, `enterFrame` setups, `MemoryBelow`,
    `write`, `Confined`, `AccessBelow`, `CallResult`, and `nextIdentity` growth edges, propagating
    `WellFormed` across `enterFrame`, `write`, and `CallResult`. -/
private def collectMemoryContext : MetaM PreconditionMemCtx := do
  let env ← getEnv
  let hyps ← collectUnpackedHyps
  let mut formedAt : Array (Expr × Expr) := #[]
  let mut enterSetups : Array (Expr × Expr × Expr) := #[]
  let mut belowEdges : Array (Expr × Expr × Expr × Expr) := #[]
  let mut writeEdges : Array (Expr × Expr × Expr × Expr × Expr) := #[]
  let mut confinedEdges : Array (Expr × Expr × Expr × Expr) := #[]
  let mut accessBelowEdges : Array (Expr × Expr × Expr × Expr) := #[]
  let mut callEdges : Array (Expr × Expr × Expr × Expr) := #[]
  let mut nextLeEdges : Array (Expr × Expr × Expr) := #[]
  for (proof, dt) in hyps do
    if dt.isAppOfArity ``Memory.WellFormed 1 then
      formedAt := formedAt.push (dt.appArg!, proof)
    else if let some #[vMem, _, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
      formedAt := formedAt.push (vMem, ← mkAppM `CIL.Safety.ValidCall.wellFormed #[proof])
    else if let some #[srcMem, eMem] := argumentsOf? dt `CIL.Safety.EntryMemory 2 then
      if env.contains `CIL.Safety.EntryMemory.wellFormed then
        formedAt := formedAt.push (eMem, ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[proof])
      if env.contains `CIL.Safety.EntryMemory.kept then
        let kept ← mkAppM `CIL.Safety.EntryMemory.kept #[proof]
        belowEdges := belowEdges.push
          (mkApp (mkConst ``Memory.nextIdentity) srcMem, srcMem, eMem, kept)
      if env.contains `CIL.Safety.EntryMemory.grown then
        nextLeEdges := nextLeEdges.push
          (srcMem, eMem, ← mkAppM `CIL.Safety.EntryMemory.grown #[proof])
    else if let some #[w, srcMem, dstMem] := argumentsOf? dt `CIL.Safety.MemoryBelow 3 then
      belowEdges := belowEdges.push (w, srcMem, dstMem, proof)
    else if let some #[w, srcMem, dstMem] := argumentsOf? dt `CIL.Safety.AccessBelow 3 then
      accessBelowEdges := accessBelowEdges.push (w, srcMem, dstMem, proof)
    else if let some #[_, _, fMem, _, _, _] := argumentsOf? dt `CIL.Safety.LoopFrame 6 then
      if env.contains `CIL.Safety.LoopFrame.wellFormed then
        formedAt := formedAt.push (fMem, ← mkAppM `CIL.Safety.LoopFrame.wellFormed #[proof])
    else if let some #[fp, srcMem, dstMem] := argumentsOf? dt ``CIL.Safety.Confined 3 then
      confinedEdges := confinedEdges.push (srcMem, dstMem, fp, proof)
      nextLeEdges := nextLeEdges.push
        (srcMem, dstMem, ← mkAppM ``CIL.Safety.Confined.grows #[proof])
      if (← whnf fp).isAppOf ``List.nil then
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
        nextLeEdges := nextLeEdges.push (m1, m2, proof)
    if let some (caller, entered, setupProof) ← extractEnterSetupPair? proof dt then
      enterSetups := enterSetups.push (caller, entered, setupProof)
      if env.contains ``CIL.Safety.enterFrame_preserves_caller_memory then
        try
          let kept ← mkAppOptM ``CIL.Safety.enterFrame_preserves_caller_memory
            #[none, none, none, none, none, some setupProof]
          belowEdges := belowEdges.push
            (mkApp (mkConst ``Memory.nextIdentity) caller, caller, entered, kept)
        catch _ => pure ()
      if env.contains `CIL.Safety.enterFrame_setup then
        try
          let setupSt ← mkAppOptM `CIL.Safety.enterFrame_setup
            #[none, none, none, none, none, some setupProof]
          let grown ← mkProjection setupSt `grown
          nextLeEdges := nextLeEdges.push (caller, entered, grown)
        catch _ => pure ()
    if let some (_, lhs, rhs) := dt.eq? then
      if let some #[wMem, targetRef, bytes, _] := argumentsOf? lhs ``CIL.Safety.write 4 then
        if let some #[_, _, dstMem] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
          writeEdges := writeEdges.push (wMem, dstMem, targetRef, bytes, proof)
          try
            let eqNext ← mkAppM ``CIL.Safety.write_nextIdentity #[proof]
            let leNext ← mkAppM ``Nat.le_of_eq #[← mkEqSymm eqNext]
            nextLeEdges := nextLeEdges.push (wMem, dstMem, leNext)
          catch _ => pure ()
  -- Propagate `WellFormed` forward across `enterFrame`, `write`, and `CallResult` edges.
  let mut changed := true
  while changed do
    changed := false
    let hasFormed (m : Expr) : MetaM Bool :=
      formedAt.anyM fun (fm, _) => withNewMCtxDepth (isDefEq fm m)
    let findFormed (m : Expr) : MetaM (Option Expr) := do
      for (fm, fp) in formedAt do
        if ← withNewMCtxDepth (isDefEq fm m) then return some fp
      return none
    for (caller, entered, setupProof) in enterSetups do
      if !(← hasFormed entered) then
        if let some fProof ← findFormed caller then
          try
            let wf ← mkAppOptM ``CIL.Safety.enterFrame_preserves_wellFormed
              #[none, none, none, none, none, some fProof, some setupProof]
            formedAt := formedAt.push (entered, wf)
            changed := true
          catch _ => pure ()
    for (src, dst, _, _, wProof) in writeEdges do
      if !(← hasFormed dst) then
        if let some fProof ← findFormed src then
          try
            let wf ← mkAppOptM ``CIL.Safety.write_preserves_wellFormed
              #[none, none, none, none, none, some fProof, some wProof]
            formedAt := formedAt.push (dst, wf)
            changed := true
          catch _ => pure ()
    for (_, src, dst, callProof) in callEdges do
      if !(← hasFormed dst) then
        if let some fProof ← findFormed src then
          try
            let wf ← mkAppM ``CIL.Safety.CallResult.wellFormed #[callProof, fProof]
            formedAt := formedAt.push (dst, wf)
            changed := true
          catch _ => pure ()
  return PreconditionMemCtx.mk hyps formedAt enterSetups belowEdges writeEdges confinedEdges
    accessBelowEdges callEdges nextLeEdges

open Lean Meta in
/-- Find a `Memory.WellFormed` proof for `mem` in `ctx`. -/
private def PreconditionMemCtx.findFormed? (ctx : PreconditionMemCtx) (mem : Expr) :
    MetaM (Option Expr) := do
  for (fMem, fProof) in ctx.formedAt do
    if ← withNewMCtxDepth (isDefEq fMem mem) then return some fProof
  return none

open Lean Meta in
/-- Normalize `{ r with offset := ... }.allocation` to `r.allocation` without full `whnf`. -/
private def normalizeAlloc (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let some #[ref] := argumentsOf? e ``Reference.allocation 1 then
    let refW ← whnfR ref
    if let some #[alloc, _] := argumentsOf? refW ``Reference.mk 2 then
      return alloc.consumeMData
  return e

open Lean Meta in
/-- Chain `Memory.nextIdentity src ≤ Memory.nextIdentity dst` over `ctx.nextLeEdges`. -/
private def chainNextIdentityLe (ctx : PreconditionMemCtx) (src dst : Expr) :
    MetaM (Option Expr) := do
  if ← withNewMCtxDepth (isDefEq src dst) then
    return some (← mkAppM ``Nat.le_refl #[mkApp (mkConst ``Memory.nextIdentity) src])
  let mut frontier : Array (Expr × Option Expr) := #[(src, none)]
  let mut visited : Array Expr := #[src]
  let mut head := 0
  while head < frontier.size do
    let (cur, curProof?) := frontier[head]!
    head := head + 1
    for (a, b, edgeProof) in ctx.nextLeEdges do
      unless ← withNewMCtxDepth (isDefEq a cur) do continue
      let nextProof ← match curProof? with
        | none => pure edgeProof
        | some p => mkAppM ``Nat.le_trans #[p, edgeProof]
      if ← withNewMCtxDepth (isDefEq b dst) then return some nextProof
      if !(← visited.anyM fun v => withNewMCtxDepth (isDefEq v b)) then
        visited := visited.push b
        frontier := frontier.push (b, some nextProof)
  return none

open Lean Meta in
/-- Chain `MemoryBelow watermark src dst` across edges `(watermark, src, dst, proof)`. -/
private def chainPreconditionBelow (edges : Array (Expr × Expr × Expr × Expr))
    (watermark src dst : Expr) : MetaM (Option Expr) := do
  if ← withNewMCtxDepth (isDefEq src dst) then return none
  let mut matching : Array (Expr × Expr × Expr) := #[]
  for (w, a, b, p) in edges do
    if ← withNewMCtxDepth (isDefEq w watermark) then
      matching := matching.push (a, b, p)
  if matching.isEmpty then return none
  let mut frontier : Array (Expr × Option Expr) := #[(src, none)]
  let mut visited : Array Expr := #[src]
  let mut head := 0
  while head < frontier.size do
    let (cur, curProof?) := frontier[head]!
    head := head + 1
    for (a, b, edgeProof) in matching do
      unless ← withNewMCtxDepth (isDefEq a cur) do continue
      let nextProof ← match curProof? with
        | none => pure edgeProof
        | some p => mkAppM `CIL.Safety.MemoryBelow.trans #[p, edgeProof]
      if ← withNewMCtxDepth (isDefEq b dst) then return some nextProof
      if !(← visited.anyM fun v => withNewMCtxDepth (isDefEq v b)) then
        visited := visited.push b
        frontier := frontier.push (b, some nextProof)
  return none

open Lean Elab Tactic Meta in
/-- Prove `alloc < watermark` from local `<` hypotheses, `ValidCall.input_bound` / `output_bound`,
    `Memory.WellFormed.access_bound` / `form_bound`, and `nextIdentity` growth edges. -/
private def proveAllocBoundLt (ctx : PreconditionMemCtx) (alloc watermark : Expr) :
    TacticM (Option Expr) := do
  let env ← getEnv
  let allocN ← normalizeAlloc alloc
  let mut bounds : Array (Expr × Expr) := #[]
  for (proof, dt) in ctx.hyps do
    if let some #[_, _, lhs, rhs] := argumentsOf? dt ``LT.lt 4 then
      let lhsN ← normalizeAlloc lhs
      if ← withNewMCtxDepth (isDefEq lhsN allocN) then
        bounds := bounds.push (rhs, proof)
    else if let some #[vMem, vIn, vOut] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
      let vNext := mkApp (mkConst ``Memory.nextIdentity) vMem
      if env.contains `CIL.Safety.ValidCall.input_bound then
        for (pos, view) in ← (try listEntries vIn catch _ => pure #[]) do
          let some #[vRef, _] := argumentsOf? (← whnf view) `CIL.Safety.ArgumentView.mk 2 | continue
          let vAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) vRef)
          if ← withNewMCtxDepth (isDefEq vAlloc allocN) then
            let savedB ← saveState
            try
              let vT ← Term.exprToSyntax proof
              let memT ← `(List.mem_of_getElem? (i := $(quote pos)) rfl)
              let p ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
                (← `($(mkCIdent `CIL.Safety.ValidCall.input_bound) $vT $memT)) none
              let p ← instantiateMVars p
              unless p.hasMVar do bounds := bounds.push (vNext, p)
            catch _ => savedB.restore
      if env.contains `CIL.Safety.ValidCall.output_bound then
        for (pos, view) in ← (try listEntries vOut catch _ => pure #[]) do
          let some #[vRef, _] := argumentsOf? (← whnf view) `CIL.Safety.ArgumentView.mk 2 | continue
          let vAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) vRef)
          if ← withNewMCtxDepth (isDefEq vAlloc allocN) then
            let savedB ← saveState
            try
              let vT ← Term.exprToSyntax proof
              let memT ← `(List.mem_of_getElem? (i := $(quote pos)) rfl)
              let p ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
                (← `($(mkCIdent `CIL.Safety.ValidCall.output_bound) $vT $memT)) none
              let p ← instantiateMVars p
              unless p.hasMVar do bounds := bounds.push (vNext, p)
            catch _ => savedB.restore
    else if let some (_, lhs, rhs) := dt.eq? then
      if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
        if let some #[aMem, aRef, _, _, _] := argumentsOf? lhs ``CIL.Safety.access 5 then
          let aAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) aRef)
          if ← withNewMCtxDepth (isDefEq aAlloc allocN) then
            if let some wf ← ctx.findFormed? aMem then
              try
                let p ← mkAppM ``Memory.WellFormed.access_bound #[wf, proof]
                bounds := bounds.push (mkApp (mkConst ``Memory.nextIdentity) aMem, p)
              catch _ => pure ()
        else if let some #[rMem, rRef, _, _] := argumentsOf? lhs ``CIL.Safety.read 4 then
          let rAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) rRef)
          if ← withNewMCtxDepth (isDefEq rAlloc allocN) then
            if let some wf ← ctx.findFormed? rMem then
              try
                let acc ← mkAppM ``CIL.Safety.read_access #[proof]
                let p ← mkAppM ``Memory.WellFormed.access_bound #[wf, acc]
                bounds := bounds.push (mkApp (mkConst ``Memory.nextIdentity) rMem, p)
              catch _ => pure ()
        else if let some #[fMem, fRef] := argumentsOf? lhs ``CIL.Safety.form 2 then
          let fAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) fRef)
          if ← withNewMCtxDepth (isDefEq fAlloc allocN) then
            if let some wf ← ctx.findFormed? fMem then
              if env.contains `CIL.Safety.Memory.WellFormed.form_bound then
                try
                  let p ← mkAppM `CIL.Safety.Memory.WellFormed.form_bound #[wf, proof]
                  bounds := bounds.push (mkApp (mkConst ``Memory.nextIdentity) fMem, p)
                catch _ => pure ()
  for (w, ltProof) in bounds do
    if ← withNewMCtxDepth (isDefEq w watermark) then return some ltProof
  if let some #[wMem] := argumentsOf? watermark ``Memory.nextIdentity 1 then
    for (w, ltProof) in bounds do
      if let some #[srcMem] := argumentsOf? w ``Memory.nextIdentity 1 then
        if let some leProof ← chainNextIdentityLe ctx srcMem wMem then
          return some (← mkAppM ``Nat.lt_of_lt_of_le #[ltProof, leProof])
  return none

open Lean Elab Tactic Meta in
/-- Prove `alloc1 ≠ alloc2` from direct/symmetric `≠` hypotheses, `WritableHomes.distinct` across
    any `WritableHomes` in scope, or caller-vs-home watermark bounds (`alloc < w ≤ home`). -/
private def proveAllocNe (ctx : PreconditionMemCtx) (alloc1 alloc2 : Expr) :
    TacticM (Option Expr) := do
  let a1 ← normalizeAlloc alloc1
  let a2 ← normalizeAlloc alloc2
  -- 1. Direct or symmetric `Ne` / `Not (Eq ...)` hypothesis.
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
  -- 2. Distinct slots in any `WritableHomes` (independent of which memory it is stated at).
  let mut lowerBounds : Array (Expr × Expr × Expr) := #[]
  for (proof, dt) in ctx.hyps do
    if let some (whProof, _, lower, slots) ← writableHomesFromPair? proof dt none then
      let entries ← try listEntries slots catch _ => pure #[]
      let mut idx1? : Option (Nat × Expr × Expr) := none
      let mut idx2? : Option (Nat × Expr × Expr) := none
      for (slotIdx, slot) in entries do
        let some #[kindExpr, homeRef] := argumentsOf? (← whnf slot) ``LocalSlot.bytes 2 | continue
        let homeAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) homeRef)
        if idx1?.isNone && (← withNewMCtxDepth (isDefEq homeAlloc a1)) then
          idx1? := some (slotIdx, kindExpr, homeRef)
        if idx2?.isNone && (← withNewMCtxDepth (isDefEq homeAlloc a2)) then
          idx2? := some (slotIdx, kindExpr, homeRef)
      if let (some (i, k1, r1), some (j, k2, r2)) := (idx1?, idx2?) then
        if i ≠ j then
          let savedD ← saveState
          try
            let whT ← Term.exprToSyntax whProof
            let k1T ← Term.exprToSyntax k1
            let k2T ← Term.exprToSyntax k2
            let r1T ← Term.exprToSyntax r1
            let r2T ← Term.exprToSyntax r2
            let iT := Syntax.mkNumLit (toString i)
            let jT := Syntax.mkNumLit (toString j)
            let prf ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
              (← `(CIL.Safety.WritableHomes.distinct $whT $iT $jT $k1T $k2T $r1T $r2T
                (by decide) rfl rfl)) none
            let prf ← instantiateMVars prf
            unless prf.hasMVar do return some prf
          catch _ => savedD.restore
      -- Record `lower ≤ home.allocation` for any matching slot in this `WritableHomes`.
      for (slotIdx, kindExpr, homeRef) in
          (#[idx1?, idx2?].filterMap id) do
        let savedB ← saveState
        try
          let whT ← Term.exprToSyntax whProof
          let kT ← Term.exprToSyntax kindExpr
          let rT ← Term.exprToSyntax homeRef
          let idxT := Syntax.mkNumLit (toString slotIdx)
          let p ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
            (← `(CIL.Safety.WritableHomes.home_bound $whT $idxT $kT $rT rfl)) none
          let p ← instantiateMVars p
          unless p.hasMVar do
            let hAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) homeRef)
            lowerBounds := lowerBounds.push (lower, hAlloc, p)
        catch _ => savedB.restore
    else if let some #[callerMem, _, _, homeRef] := argumentsOf? dt `CIL.Safety.EntryHome 4 then
      let hAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) homeRef)
      if (← withNewMCtxDepth (isDefEq hAlloc a1)) || (← withNewMCtxDepth (isDefEq hAlloc a2)) then
        if (← getEnv).contains `CIL.Safety.EntryHome.fresh then
          try
            let p ← mkAppM `CIL.Safety.EntryHome.fresh #[proof]
            lowerBounds := lowerBounds.push (mkApp (mkConst ``Memory.nextIdentity) callerMem,
              hAlloc, p)
          catch _ => pure ()
    else if let some #[callerMem, _, _, _, homeRef] :=
        argumentsOf? dt `CIL.Safety.NumericEntryHome 5 then
      let hAlloc ← normalizeAlloc (mkApp (mkConst ``Reference.allocation) homeRef)
      if (← withNewMCtxDepth (isDefEq hAlloc a1)) || (← withNewMCtxDepth (isDefEq hAlloc a2)) then
        if (← getEnv).contains `CIL.Safety.NumericEntryHome.fresh then
          try
            let p ← mkAppM `CIL.Safety.NumericEntryHome.fresh #[proof]
            lowerBounds := lowerBounds.push (mkApp (mkConst ``Memory.nextIdentity) callerMem,
              hAlloc, p)
          catch _ => pure ()
    else if let some #[_, _, lhs, rhs] := argumentsOf? dt ``LE.le 4 then
      let rN ← normalizeAlloc rhs
      if (← withNewMCtxDepth (isDefEq rN a1)) || (← withNewMCtxDepth (isDefEq rN a2)) then
        lowerBounds := lowerBounds.push (lhs, rN, proof)
  -- 3. Caller allocation `< watermark ≤ home allocation`.
  for (w, boundedAlloc, leProof) in lowerBounds do
    if ← withNewMCtxDepth (isDefEq boundedAlloc a2) then
      if let some ltProof ← proveAllocBoundLt ctx a1 w then
        return some (← mkAppM ``Nat.ne_of_lt #[← mkAppM ``Nat.lt_of_lt_of_le #[ltProof, leProof]])
    if ← withNewMCtxDepth (isDefEq boundedAlloc a1) then
      if let some ltProof ← proveAllocBoundLt ctx a2 w then
        return some (← mkAppM ``Nat.ne_of_gt #[← mkAppM ``Nat.lt_of_lt_of_le #[ltProof, leProof]])
  return none

open Lean Elab Tactic Meta in
/-- Prove `Apart r1 w1 (r2, w2)` (the disjunction `r1.allocation ≠ r2.allocation ∨
    r1.offset + w1 ≤ r2.offset ∨ r2.offset + w2 ≤ r1.offset`) from allocation inequality,
    disjoint constant offsets on the same base reference, or existing `Apart`/`WordsDisjoint`
    hypotheses. -/
private def proveApart (ctx : PreconditionMemCtx) (r1 w1 r2 w2 : Expr) :
    TacticM (Option Expr) := do
  let a1 := mkApp (mkConst ``Reference.allocation) r1
  let a2 := mkApp (mkConst ``Reference.allocation) r2
  let apartTarget ← mkAppM ``CIL.Safety.Apart #[r1, w1, ← mkAppM ``Prod.mk #[r2, w2]]
  if let some neProof ← proveAllocNe ctx a1 a2 then
    let savedA ← saveState
    try
      let neT ← Term.exprToSyntax neProof
      let prf ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
        (← `(Or.inl $neT)) (some apartTarget)
      let prf ← instantiateMVars prf
      unless prf.hasMVar do return some prf
    catch _ => savedA.restore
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
      if let some #[_, _, hr2, hw2] := argumentsOf? (← whnfR hEntry) ``Prod.mk 4 then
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
/-- Prove `∀ entry ∈ footprint, Apart r width entry` for a concrete cons-list footprint. -/
private def proveApartAll (ctx : PreconditionMemCtx) (r width footprint : Expr) :
    TacticM (Option Expr) := do
  let entries ← try listEntries footprint catch _ => return none
  let mut witnesses : Array Term := #[]
  for (_, entry) in entries do
    let some #[_, _, er, ew] := argumentsOf? (← whnfR entry) ``Prod.mk 4 | return none
    let some wProof ← proveApart ctx r width er ew | return none
    witnesses := witnesses.push (← Term.exprToSyntax wProof)
  let savedP ← saveState
  try
    let rT ← Term.exprToSyntax r
    let wT ← Term.exprToSyntax width
    let fpT ← Term.exprToSyntax footprint
    let targetType ← Term.elabTerm
      (← `(∀ entry ∈ $fpT, CIL.Safety.Apart $rT $wT entry)) none
    let goal ← mkFreshExprMVar (some targetType)
    let rem ← Tactic.run goal.mvarId! do
      if witnesses.isEmpty then
        evalTactic (← `(tactic| (intro _ h; exact nomatch h)))
      else
        let memId := mkIdent (← mkFreshUserName `member)
        let eqId := mkIdent (← mkFreshUserName `eqEntry)
        evalTactic (← `(tactic| (
          intro _ $memId:ident
          simp only [List.mem_cons, List.not_mem_nil, or_false] at $memId:ident)))
        for i in [:witnesses.size] do
          let w := witnesses[i]!
          if i + 1 < witnesses.size then
            evalTactic (← `(tactic|
              refine Or.elim $memId:ident
                (fun $eqId:ident => by subst $eqId:ident; exact $w)
                (fun $memId:ident => ?_)))
          else
            evalTactic (← `(tactic| (subst $memId:ident; exact $w)))
    if rem.isEmpty then
      let prf ← instantiateMVars goal
      unless prf.hasMVar do return some prf
  catch _ => pure ()
  savedP.restore
  return none

open Lean Meta in
/-- Transport `StaticWorldValid descriptors` to `mem` across multi-hop chains of `enterFrame`,
    `write`, and `CallResult` (`CallResult.staticWorld`). -/
private def transportStaticWorld (ctx : PreconditionMemCtx) (descriptors mem : Expr) :
    MetaM (Option Expr) := do
  let env ← getEnv
  let frontierRef ← IO.mkRef (#[] : Array (Expr × Expr))
  let visitedRef ← IO.mkRef (#[] : Array Expr)
  let descMatches (d : Expr) : MetaM Bool := do
    if ← withReducible (withNewMCtxDepth (isDefEq d descriptors)) then return true
    withNewMCtxDepth (isDefEq d descriptors)
  for (proof, dt) in ctx.hyps do
    if let some #[d, wMem] := argumentsOf? dt `CIL.Safety.StaticWorldValid 2 then
      if ← descMatches d then
        if ← withNewMCtxDepth (isDefEq wMem mem) then return some proof
        let visited ← visitedRef.get
        if !(← visited.anyM fun v => withNewMCtxDepth (isDefEq v wMem)) then
          visitedRef.set (visited.push wMem)
          frontierRef.modify (·.push (wMem, proof))
  if (← frontierRef.get).isEmpty then return none
  let pushNext (dst nextProof : Expr) : MetaM (Option Expr) := do
    if ← withNewMCtxDepth (isDefEq dst mem) then return some nextProof
    let visited ← visitedRef.get
    if !(← visited.anyM fun v => withNewMCtxDepth (isDefEq v dst)) then
      visitedRef.set (visited.push dst)
      frontierRef.modify (·.push (dst, nextProof))
    return none
  let mut head := 0
  while head < (← frontierRef.get).size do
    let (cur, curProof) := (← frontierRef.get)[head]!
    head := head + 1
    if env.contains `CIL.Safety.enterFrame_preserves_static_world then
      for (caller, entered, setupProof) in ctx.enterSetups do
        unless ← withNewMCtxDepth (isDefEq caller cur) do continue
        let some fProof ← ctx.findFormed? caller | continue
        try
          let next ← mkAppOptM `CIL.Safety.enterFrame_preserves_static_world
            #[some descriptors, none, none, none, none, none,
              some fProof, some curProof, some setupProof]
          if let some hit ← pushNext entered next then return some hit
        catch _ => pure ()
    if env.contains ``CIL.Safety.write_preserves_static_world then
      for (src, dst, _, _, wProof) in ctx.writeEdges do
        unless ← withNewMCtxDepth (isDefEq src cur) do continue
        try
          let next ← mkAppOptM ``CIL.Safety.write_preserves_static_world
            #[some descriptors, none, none, none, none, none, some curProof, some wProof]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
    for (prog, src, dst, callProof) in ctx.callEdges do
      unless ← withNewMCtxDepth (isDefEq src cur) do continue
      let progDescs := mkApp (mkConst `CIL.Safety.programStaticDescriptors) prog
      unless ← descMatches progDescs do continue
      let some fProof ← ctx.findFormed? src | continue
      try
        let next ← mkAppM ``CIL.Safety.CallResult.staticWorld #[callProof, fProof, curProof]
        if let some hit ← pushNext dst next then return some hit
      catch _ => pure ()
  return none

open Lean Elab Tactic Meta in
/-- Transport `ValidCall` from `vMem` to `mem` across multi-hop chains of `enterFrame`, `write`,
    `MemoryBelow`, `AccessBelow`, and `Confined` (empty footprint or apart inputs). -/
private def transportValidCall (ctx : PreconditionMemCtx) (vProof vMem vIn mem : Expr) :
    TacticM (Option Expr) := do
  let env ← getEnv
  if ← withNewMCtxDepth (isDefEq vMem mem) then return some vProof
  let frontierRef ← IO.mkRef #[(vMem, vProof)]
  let visitedRef ← IO.mkRef #[vMem]
  let pushNext (dst nextProof : Expr) : MetaM (Option Expr) := do
    if ← withNewMCtxDepth (isDefEq dst mem) then return some nextProof
    let visited ← visitedRef.get
    if !(← visited.anyM fun v => withNewMCtxDepth (isDefEq v dst)) then
      visitedRef.set (visited.push dst)
      frontierRef.modify (·.push (dst, nextProof))
    return none
  let mut head := 0
  while head < (← frontierRef.get).size do
    let (cur, curProof) := (← frontierRef.get)[head]!
    head := head + 1
    if env.contains `CIL.Safety.ValidCall.after_enterFrame then
      for (caller, entered, setupProof) in ctx.enterSetups do
        unless ← withNewMCtxDepth (isDefEq caller cur) do continue
        try
          let next ← mkAppM `CIL.Safety.ValidCall.after_enterFrame #[curProof, setupProof]
          if let some hit ← pushNext entered next then return some hit
        catch _ => pure ()
    if env.contains `CIL.Safety.ValidCall.after_write then
      for (src, dst, _, _, wProof) in ctx.writeEdges do
        unless ← withNewMCtxDepth (isDefEq src cur) do continue
        try
          let next ← mkAppM `CIL.Safety.ValidCall.after_write #[curProof, wProof]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
    let curNext := mkApp (mkConst ``Memory.nextIdentity) cur
    if env.contains `CIL.Safety.ValidCall.after_memoryBelow then
      for (w, src, dst, belowProof) in ctx.belowEdges do
        unless (← withNewMCtxDepth (isDefEq src cur)) &&
            (← withNewMCtxDepth (isDefEq w curNext)) do continue
        let some fDst ← ctx.findFormed? dst | continue
        try
          let next ← mkAppM `CIL.Safety.ValidCall.after_memoryBelow #[curProof, belowProof, fDst]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
    if env.contains `CIL.Safety.ValidCall.after_below then
      for (w, src, dst, accBelow) in ctx.accessBelowEdges do
        unless (← withNewMCtxDepth (isDefEq src cur)) &&
            (← withNewMCtxDepth (isDefEq w curNext)) do continue
        let some fDst ← ctx.findFormed? dst | continue
        try
          let covers ← mkAppM ``Nat.le_refl #[curNext]
          let next ← mkAppM `CIL.Safety.ValidCall.after_below
            #[curProof, accBelow, covers, fDst]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
    if env.contains `CIL.Safety.ValidCall.after_confined then
      for (src, dst, fp, cProof) in ctx.confinedEdges do
        unless ← withNewMCtxDepth (isDefEq src cur) do continue
        let some fDst ← ctx.findFormed? dst | continue
        let fpW ← whnf fp
        if fpW.isAppOf ``List.nil then
          let savedC ← saveState
          try
            let vT ← Term.exprToSyntax curProof
            let cT ← Term.exprToSyntax cProof
            let fT ← Term.exprToSyntax fDst
            let next ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
              (← `($(mkCIdent `CIL.Safety.ValidCall.after_confined) $vT $cT $fT
                (fun _ _ _ h => nomatch h))) none
            let next ← instantiateMVars next
            unless next.hasMVar do
              if let some hit ← pushNext dst next then return some hit
          catch _ => savedC.restore
        else
          -- Non-empty footprint: check that every input view is apart from every footprint entry.
          let inEntries ← try listEntries vIn catch _ => continue
          let mut inWitnesses : Array Term := #[]
          let mut allOk := true
          for (_, view) in inEntries do
            let some #[vRef, vW] := argumentsOf? (← whnf view) `CIL.Safety.ArgumentView.mk 2
              | allOk := false; break
            let some apartAll ← proveApartAll ctx vRef vW fp | allOk := false; break
            inWitnesses := inWitnesses.push (← Term.exprToSyntax apartAll)
          if allOk then
            let savedC ← saveState
            try
              let vT ← Term.exprToSyntax curProof
              let cT ← Term.exprToSyntax cProof
              let fT ← Term.exprToSyntax fDst
              let vInT ← Term.exprToSyntax vIn
              let fpT ← Term.exprToSyntax fp
              let apartTy ← Term.elabTerm
                (← `(∀ input ∈ $vInT, ∀ entry ∈ $fpT,
                  CIL.Safety.Apart input.reference input.width entry)) none
              let apartGoal ← mkFreshExprMVar (some apartTy)
              let rem ← Tactic.run apartGoal.mvarId! do
                if inWitnesses.isEmpty then
                  evalTactic (← `(tactic| (intro _ h; exact nomatch h)))
                else
                  let memId := mkIdent (← mkFreshUserName `member)
                  let eqId := mkIdent (← mkFreshUserName `eqIn)
                  evalTactic (← `(tactic| (
                    intro _ $memId:ident
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at $memId:ident)))
                  for i in [:inWitnesses.size] do
                    let w := inWitnesses[i]!
                    if i + 1 < inWitnesses.size then
                      evalTactic (← `(tactic|
                        refine Or.elim $memId:ident
                          (fun $eqId:ident => by subst $eqId:ident; exact $w)
                          (fun $memId:ident => ?_)))
                    else
                      evalTactic (← `(tactic| (subst $memId:ident; exact $w)))
              if rem.isEmpty then
                let apartPrf ← instantiateMVars apartGoal
                unless apartPrf.hasMVar do
                  let aT ← Term.exprToSyntax apartPrf
                  let next ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
                    (← `($(mkCIdent `CIL.Safety.ValidCall.after_confined) $vT $cT $fT $aT)) none
                  let next ← instantiateMVars next
                  unless next.hasMVar do
                    if let some hit ← pushNext dst next then return some hit
            catch _ => savedC.restore
  return none

open Lean Meta in
/-- Transport `WritableHomes` from `hMem` to `mem` across multi-hop chains of `write`, `Confined`,
    and `MemoryBelow`. -/
private def transportWritableHomes (ctx : PreconditionMemCtx) (whProof hMem mem : Expr) :
    MetaM (Option Expr) := do
  let env ← getEnv
  if ← withNewMCtxDepth (isDefEq hMem mem) then return some whProof
  let frontierRef ← IO.mkRef #[(hMem, whProof)]
  let visitedRef ← IO.mkRef #[hMem]
  let pushNext (dst nextProof : Expr) : MetaM (Option Expr) := do
    if ← withNewMCtxDepth (isDefEq dst mem) then return some nextProof
    let visited ← visitedRef.get
    if !(← visited.anyM fun v => withNewMCtxDepth (isDefEq v dst)) then
      visitedRef.set (visited.push dst)
      frontierRef.modify (·.push (dst, nextProof))
    return none
  let mut head := 0
  while head < (← frontierRef.get).size do
    let (cur, curProof) := (← frontierRef.get)[head]!
    head := head + 1
    if env.contains `CIL.Safety.WritableHomes.after_write then
      for (src, dst, _, _, wProof) in ctx.writeEdges do
        unless ← withNewMCtxDepth (isDefEq src cur) do continue
        try
          let next ← mkAppM `CIL.Safety.WritableHomes.after_write #[curProof, wProof]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
    if env.contains `CIL.Safety.WritableHomes.after_confined then
      for (src, dst, _, cProof) in ctx.confinedEdges do
        unless ← withNewMCtxDepth (isDefEq src cur) do continue
        let some fCur ← ctx.findFormed? cur | continue
        try
          let next ← mkAppM `CIL.Safety.WritableHomes.after_confined #[curProof, cProof, fCur]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
    if env.contains `CIL.Safety.WritableHomes.after_below then
      let curNext := mkApp (mkConst ``Memory.nextIdentity) cur
      for (w, src, dst, belowProof) in ctx.belowEdges do
        unless (← withNewMCtxDepth (isDefEq src cur)) &&
            (← withNewMCtxDepth (isDefEq w curNext)) do continue
        let some fCur ← ctx.findFormed? cur | continue
        try
          let next ← mkAppM `CIL.Safety.WritableHomes.after_below #[curProof, fCur, belowProof]
          if let some hit ← pushNext dst next then return some hit
        catch _ => pure ()
  return none

open Lean Elab Tactic Meta in
/-- Transport `read rMem rRef rWidth 1 = .ok bytes` to `mem` across multi-hop chains of
    `MemoryBelow` (any watermark above `rRef.allocation`), disjoint `write`s, and `Confined`
    calls whose footprint is apart from `(rRef, rWidth)`. -/
private def transportRead (ctx : PreconditionMemCtx) (rProof rMem rRef rWidth mem : Expr) :
    TacticM (Option Expr) := do
  if ← withNewMCtxDepth (isDefEq rMem mem) then return some rProof
  let rAlloc := mkApp (mkConst ``Reference.allocation) rRef
  let frontierRef ← IO.mkRef #[(rMem, rProof)]
  let visitedRef ← IO.mkRef #[rMem]
  let pushNext (dst nextProof : Expr) : MetaM (Option Expr) := do
    if ← withNewMCtxDepth (isDefEq dst mem) then return some nextProof
    let visited ← visitedRef.get
    if !(← visited.anyM fun v => withNewMCtxDepth (isDefEq v dst)) then
      visitedRef.set (visited.push dst)
      frontierRef.modify (·.push (dst, nextProof))
    return none
  let mut head := 0
  while head < (← frontierRef.get).size do
    let (cur, curProof) := (← frontierRef.get)[head]!
    head := head + 1
    for (w, src, dst, belowProof) in ctx.belowEdges do
      unless ← withNewMCtxDepth (isDefEq src cur) do continue
      let some bound ← proveAllocBoundLt ctx rAlloc w | continue
      try
        let eqRead ← mkAppOptM ``CIL.Safety.MemoryBelow.read
          #[none, none, none, some belowProof, some rRef, some bound,
            some rWidth, some (mkNatLit 1)]
        let next ← mkEqTrans eqRead curProof
        if let some hit ← pushNext dst next then return some hit
      catch _ => pure ()
    for (src, dst, targetRef, bytes, wProof) in ctx.writeEdges do
      unless ← withNewMCtxDepth (isDefEq src cur) do continue
      let targetWidth := mkApp2 (mkConst ``List.length [Level.zero])
        (mkApp (mkConst ``BitVec) (mkNatLit 8)) bytes
      let some apartProof ← proveApart ctx rRef rWidth targetRef targetWidth | continue
      try
        let next ← mkAppM ``CIL.Safety.write_preserves_disjoint_read
          #[wProof, curProof, apartProof]
        if let some hit ← pushNext dst next then return some hit
      catch _ => pure ()
    for (src, dst, fp, cProof) in ctx.confinedEdges do
      unless ← withNewMCtxDepth (isDefEq src cur) do continue
      let some fCur ← ctx.findFormed? cur | continue
      let some apartAll ← proveApartAll ctx rRef rWidth fp | continue
      try
        let next ← mkAppM ``CIL.Safety.Confined.read_apart #[cProof, fCur, curProof, apartAll]
        if let some hit ← pushNext dst next then return some hit
      catch _ => pure ()
  return none

open Lean Elab Tactic Meta in
/-- Derive an atomic precondition conjunct that is not directly a top-level assumption:
    - `mem.WellFormed` from `ValidCall`, `EntryMemory`, `LoopFrame`, `Checked`, `enterFrame`,
      `write`, or `CallResult`;
    - `StaticWorldValid descriptors mem` from unpacked hypotheses and multi-hop transport;
    - allocation inequalities `≠`, `Apart`, `WordsDisjoint`, and `∀ entry ∈ [...], Apart ...`
      from `WritableHomes.distinct`, caller-vs-home watermark bounds, or offset disjointness;
    - `ArgumentView.word` equality across `MemoryBelow`;
    - `read mem ref width 1 = .ok rhs` from transported/sliced reads and `ValidCall` inputs;
    - `access mem ref width 1 writing = .ok ()` from `ValidCall`, `WritableHomes`, `EntryHome`,
      `NumericEntryHome`, and transported reads/accesses. -/
private def closePreconditionConjunct (mvar : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    mvar.withContext do
      let env ← getEnv
      let target := (← instantiateMVars (← mvar.getType)).consumeMData
      let ctxCache ← IO.mkRef (none : Option PreconditionMemCtx)
      let getCtx : TacticM PreconditionMemCtx := do
        if let some c ← ctxCache.get then return c
        let c ← collectMemoryContext
        ctxCache.set (some c)
        return c
      -- 1. `mem.WellFormed`
      if target.isAppOfArity ``Memory.WellFormed 1 then
        let mem := target.appArg!
        if let some fProof ← (← getCtx).findFormed? mem then
          mvar.assign fProof
          return true
        return false
      -- 2. `StaticWorldValid descriptors mem` (direct unpacked or multi-hop transported)
      if let some #[descriptors, mem] := argumentsOf? target `CIL.Safety.StaticWorldValid 2 then
        if let some proof ← transportStaticWorld (← getCtx) descriptors mem then
          let savedA ← saveState
          if ← isDefEq (← inferType proof) target then
            mvar.assign proof
            return true
          savedA.restore
        return false
      -- 3. Allocation inequality `a1 ≠ a2` / `¬ a1 = a2` / `a1 = a2 → False`
      let nePair? : Option (Expr × Expr) :=
        if let some #[_, l, r] := argumentsOf? target ``Ne 3 then some (l, r)
        else if let some #[inner] := argumentsOf? target ``Not 1 then
          match inner.consumeMData.eq? with
          | some (_, l, r) => some (l, r)
          | none => none
        else match target with
          | .forallE _ dom body _ =>
            if body.consumeMData.isConstOf ``False then
              match dom.consumeMData.eq? with
              | some (_, l, r) => some (l, r)
              | none => none
            else none
          | _ => none
      if let some (l, r) := nePair? then
        if let some prf ← proveAllocNe (← getCtx) l r then
          let savedA ← saveState
          if ← isDefEq (← inferType prf) target then
            mvar.assign prf
            return true
          savedA.restore
      -- 4. `Apart`, `WordsDisjoint`, unfolded `Or (a1 ≠ a2) _`, or `∀ entry ∈ fp, Apart ...`
      if let some #[r1, w1, entry] := argumentsOf? target ``CIL.Safety.Apart 3 then
        if let some #[_, _, r2, w2] := argumentsOf? (← whnfR entry) ``Prod.mk 4 then
          if let some prf ← proveApart (← getCtx) r1 w1 r2 w2 then
            let savedA ← saveState
            if ← isDefEq (← inferType prf) target then
              mvar.assign prf
              return true
            savedA.restore
      if let some #[r1, r2] := argumentsOf? target ``CIL.Safety.WordsDisjoint 2 then
        if let some prf ← proveApart (← getCtx) r1 (mkNatLit 8) r2 (mkNatLit 8) then
          let savedA ← saveState
          if ← isDefEq (← inferType prf) target then
            mvar.assign prf
            return true
          savedA.restore
      if let some #[leftDisj, _] := argumentsOf? target ``Or 2 then
        let leftC := leftDisj.consumeMData
        let leftNe? : Option (Expr × Expr) :=
          if let some #[_, l, r] := argumentsOf? leftC ``Ne 3 then some (l, r)
          else if let some #[inner] := argumentsOf? leftC ``Not 1 then
            match inner.consumeMData.eq? with
            | some (_, l, r) => some (l, r)
            | none => none
          else none
        if let some (l, r) := leftNe? then
          if let some nePrf ← proveAllocNe (← getCtx) l r then
            let savedA ← saveState
            try
              let neT ← Term.exprToSyntax nePrf
              let prf ← Term.withoutErrToSorry <| Term.withSynthesize <|
                Term.elabTerm (← `(Or.inl $neT)) (some target)
              let prf ← instantiateMVars prf
              unless prf.hasMVar do
                mvar.assign prf
                return true
            catch _ => pure ()
            savedA.restore
      if target.isForall then
        let ctx ← getCtx
        let savedF ← saveState
        try
          let resolved ← forallTelescope target fun xs body => do
            if xs.size == 2 then
              let memTy := (← instantiateMVars (← inferType xs[1]!)).consumeMData
              if let some #[_, _, _, fp, elem] := argumentsOf? memTy ``Membership.mem 5 then
                if ← withNewMCtxDepth (isDefEq elem xs[0]!) then
                  if let some #[r, w, eArg] := argumentsOf? body.consumeMData ``CIL.Safety.Apart 3
                      then
                    if ← withNewMCtxDepth (isDefEq eArg xs[0]!) then
                      return ← proveApartAll ctx r w fp
            return none
          if let some prf := resolved then
            if ← isDefEq (← inferType prf) target then
              mvar.assign prf
              return true
        catch _ => pure ()
        savedF.restore
      -- 5. `ArgumentView.word` equality across `MemoryBelow`
      if let some (_, lhs, rhs) := target.eq? then
        if let (some #[v1, m1, o1], some #[v2, m2, o2]) :=
            (argumentsOf? lhs.consumeMData `CIL.Safety.ArgumentView.word 3,
             argumentsOf? rhs.consumeMData `CIL.Safety.ArgumentView.word 3) then
          if (← withNewMCtxDepth (isDefEq v1 v2)) && (← withNewMCtxDepth (isDefEq o1 o2)) &&
              env.contains `CIL.Safety.ArgumentView.word_below then
            let ctx ← getCtx
            let vRef := mkApp (mkConst `CIL.Safety.ArgumentView.reference) v1
            let vAlloc := mkApp (mkConst ``Reference.allocation) vRef
            let tryDir (mBefore mAfter : Expr) (flip : Bool) : TacticM Bool := do
              for (w, _, _, _) in ctx.belowEdges do
                let some belowPrf ← chainPreconditionBelow ctx.belowEdges w mBefore mAfter
                  | continue
                let some boundPrf ← proveAllocBoundLt ctx vAlloc w | continue
                let savedW ← saveState
                try
                  let prf ← mkAppM `CIL.Safety.ArgumentView.word_below
                    #[belowPrf, v1, boundPrf, o1]
                  let prf ← if flip then mkEqSymm prf else pure prf
                  if ← isDefEq (← inferType prf) target then
                    mvar.assign prf
                    return true
                catch _ => pure ()
                savedW.restore
              return false
            if ← tryDir m2 m1 false then return true
            if ← tryDir m1 m2 true then return true
      -- 6. `read mem ref width 1 = .ok rhs`
      if let some (_, lhs, rhs) := target.eq? then
        if let some #[_, _, rhsBytes] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
          if let some #[mem, ref, widthExpr, alignExpr] :=
              argumentsOf? lhs ``CIL.Safety.read 4 then
            if (← getNatValue? (← whnf alignExpr)) == some 1 then
              let ctx ← getCtx
              let widthNat? ← getNatValue? (← whnf widthExpr)
              let tryAssignRead (readProof : Expr) : TacticM Bool := do
                let savedR ← saveState
                let rTy := (← instantiateMVars (← inferType readProof)).consumeMData
                -- When `rhsBytes` is `numberBytes (BitVec.toNat ?w) 8` with an unassigned ghost
                -- mvar `?w`, unify `?w` directly before `isDefEq` so `numberBytes` never unfolds.
                if let some #[tVal, _] := argumentsOf? rhsBytes.consumeMData ``numberBytes 2 then
                  if let some #[_, tBv] := argumentsOf? tVal.consumeMData ``BitVec.toNat 2 then
                    if tBv.isMVar then
                      if let some (_, _, pRhs) := rTy.eq? then
                        if let some #[_, _, pBytes] :=
                            argumentsOf? (← whnfR pRhs) ``Except.ok 3 then
                          if let some #[pVal, _] := argumentsOf? pBytes.consumeMData ``numberBytes 2
                              then
                            if let some #[_, pBv] := argumentsOf? pVal.consumeMData ``BitVec.toNat 2
                                then
                              discard <| isDefEq tBv pBv
                if ← isDefEq rTy target then
                  mvar.assign readProof
                  return true
                savedR.restore
                return false
              -- 6a. Direct or transported `read` hypotheses (including `NumericEntryHome.loaded`)
              --     and slices of wider reads.
              let mut candidateReads : Array (Expr × Expr × Expr × Expr) := #[]
              for (proof, dt) in ctx.hyps do
                if let some (_, rlhs, rrhs) := dt.eq? then
                  if (← whnfR rrhs).isAppOfArity ``Except.ok 3 then
                    if let some #[rMem, rRef, rWidth, rAlign] :=
                        argumentsOf? rlhs ``CIL.Safety.read 4 then
                      if (← getNatValue? (← whnf rAlign)) == some 1 then
                        candidateReads := candidateReads.push (rMem, rRef, rWidth, proof)
                else if let some #[_, eMem, kindExpr, _, homeRef] :=
                    argumentsOf? dt `CIL.Safety.NumericEntryHome 5 then
                  if env.contains `CIL.Safety.NumericEntryHome.loaded then
                    try
                      let loaded ← mkAppM `CIL.Safety.NumericEntryHome.loaded #[proof]
                      let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
                      candidateReads := candidateReads.push (eMem, homeRef, wExpr, loaded)
                    catch _ => pure ()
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
              -- 6b. 8-byte word reads from `ValidCall` input views (direct or transported from
              --     caller memory, keeping `input.word callerMem delta` or `input.word mem delta`).
              if widthNat? == some 8 && env.contains `CIL.Safety.ValidCall.input_word_read then
                for (vProof, dt) in ctx.hyps do
                  let some #[vMem, vIn, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 | continue
                  for (pos, view) in ← (try listEntries vIn catch _ => pure #[]) do
                    let viewW ← whnf view
                    let some #[viewed, vwExpr] :=
                      argumentsOf? viewW `CIL.Safety.ArgumentView.mk 2 | continue
                    let some (deltaExpr, isExactRef) ← matchViewOffset viewed ref | continue
                    let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                    let some vwNat ← getNatValue? (← whnf vwExpr) | continue
                    unless deltaNat + 8 ≤ vwNat do continue
                    -- Try `input_word_read` at `vMem` transported to `mem` (keeps `view.word`).
                    let buildWordRead (callProof : Expr) : TacticM (Option Expr) := do
                      let savedW ← saveState
                      try
                        let callT ← Term.exprToSyntax callProof
                        let viewT ← Term.exprToSyntax viewW
                        let memT ← `(List.mem_of_getElem? (i := $(quote pos)) rfl)
                        let prfT ← if isExactRef && deltaNat == 0 &&
                            env.contains `CIL.Safety.ValidCall.input_word_read_zero then
                          pure (Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.input_word_read_zero)
                            #[callT, viewT, memT,
                              ← `(by (try dsimp only); first | decide | omega)])
                        else
                          let dT := Syntax.mkNumLit (toString deltaNat)
                          pure (Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.input_word_read)
                            #[callT, viewT, memT, dT,
                              ← `(by (try dsimp only); first | decide | omega)])
                        let prf ← Term.withoutErrToSorry <| Term.withSynthesize <|
                          Term.elabTerm prfT none
                        let prf ← instantiateMVars prf
                        if !prf.hasMVar then return some prf
                      catch _ => pure ()
                      savedW.restore
                      return none
                    if let some baseRead ← buildWordRead vProof then
                      if let some carried ← transportRead ctx baseRead vMem ref (mkNatLit 8) mem
                          then
                        if ← tryAssignRead carried then return true
                    if !(← withNewMCtxDepth (isDefEq vMem mem)) then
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
                    for (pos, view) in ← (try listEntries vIn catch _ => pure #[]) do
                      let viewW ← whnf view
                      let some #[viewed, vwExpr] :=
                        argumentsOf? viewW `CIL.Safety.ArgumentView.mk 2 | continue
                      let some (deltaExpr, isExactRef) ← matchViewOffset viewed ref | continue
                      let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                      let some carriedCall ← transportValidCall ctx vProof vMem vIn mem | continue
                      let savedTry ← saveState
                      try
                        let callT ← Term.exprToSyntax carriedCall
                        let viewT ← Term.exprToSyntax viewW
                        let memT ← `(List.mem_of_getElem? (i := $(quote pos)) rfl)
                        let snapT ← `($(mkCIdent `CIL.Safety.ValidCall.input_snapshot)
                          $callT $viewT $memT)
                        if isExactRef && (← withNewMCtxDepth (isDefEq vwExpr widthExpr)) then
                          let prf ← Term.withoutErrToSorry <| Term.withSynthesize <|
                            Term.elabTerm (← `(CIL.Safety.read_access $snapT)) (some target)
                          let prf ← instantiateMVars prf
                          unless prf.hasMVar do
                            mvar.assign prf
                            return true
                        if let (some wNat, some vwNat) :=
                            (widthNat?, ← getNatValue? (← whnf vwExpr)) then
                          if 0 < wNat && deltaNat + wNat ≤ vwNat then
                            if let some formedProof ← getFormedAtMem then
                              let fT ← Term.exprToSyntax formedProof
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
              -- Writable access: try direct `ValidCall` outputs and matching writable homes first,
              -- computing `collectMemoryContext` lazily only when unpacking/transport is needed.
              let tryValidCalls (valids : Array (Expr × Expr)) : TacticM Bool := do
                for (vProof, outputs) in valids do
                  for (pos, view) in ← (try listEntries outputs catch _ => pure #[]) do
                    let viewW ← whnf view
                    let some #[viewed, viewWidthExpr] :=
                      argumentsOf? viewW `CIL.Safety.ArgumentView.mk 2 | continue
                    let some (deltaExpr, isExactRef) ← matchViewOffset viewed ref | continue
                    let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                    let savedTry ← saveState
                    try
                      let callT ← Term.exprToSyntax vProof
                      let viewT ← Term.exprToSyntax viewW
                      let memT ← `(List.mem_of_getElem? (i := $(quote pos)) rfl)
                      if isExactRef && (← withNewMCtxDepth (isDefEq viewWidthExpr widthExpr)) then
                        let proof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
                          (← `(CIL.Safety.ValidCall.writable $callT $viewT $memT)) (some target)
                        let proof ← instantiateMVars proof
                        unless proof.hasMVar do
                          mvar.assign proof
                          return true
                      if let some wNat := widthNat? then
                        if let some vwNat ← getNatValue? (← whnf viewWidthExpr) then
                          if 0 < wNat && deltaNat + wNat ≤ vwNat then
                            let wT := Syntax.mkNumLit (toString wNat)
                            let proofT ← if isExactRef && deltaNat == 0 &&
                                env.contains `CIL.Safety.ValidCall.output_slice_zero then
                              pure (Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.output_slice_zero)
                                #[callT, viewT, memT, wT,
                                  ← `(by (try dsimp only); first | decide | omega),
                                  ← `(by (try dsimp only); first | decide | omega)])
                            else if env.contains `CIL.Safety.ValidCall.output_slice then
                              let dT := Syntax.mkNumLit (toString deltaNat)
                              pure (Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.output_slice)
                                #[callT, viewT, memT, dT, wT,
                                  ← `(by (try dsimp only); first | decide | omega),
                                  ← `(by (try dsimp only); first | decide | omega)])
                            else throwError "No output_slice lemma"
                            let proof ← Term.withoutErrToSorry <| Term.withSynthesize <|
                              Term.elabTerm proofT (some target)
                            let proof ← instantiateMVars proof
                            unless proof.hasMVar do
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
                  let fT ← Term.exprToSyntax formedProof
                  let aT ← Term.exprToSyntax baseAcc
                  let wT := Syntax.mkNumLit (toString wNat)
                  let proofT ← if isExactRef && deltaNat == 0 then
                      pure (Syntax.mkApp (mkCIdent ``CIL.Safety.access_slice_zero)
                        #[fT, aT, wT,
                          ← `(by (try dsimp only); first | decide | omega),
                          ← `(by (try dsimp only); first | decide | omega)])
                    else
                      let dT := Syntax.mkNumLit (toString deltaNat)
                      pure (Syntax.mkApp (mkCIdent ``CIL.Safety.access_slice)
                        #[fT, aT, dT, wT,
                          ← `(by (try dsimp only); first | decide | omega),
                          ← `(by (try dsimp only); first | decide | omega)])
                  let proof ← Term.withoutErrToSorry <| Term.withSynthesize <|
                    Term.elabTerm proofT (some target)
                  let proof ← instantiateMVars proof
                  unless proof.hasMVar do
                    mvar.assign proof
                    return true
                  savedTry.restore
                  return false
                catch _ => savedTry.restore; return false
              -- Fast pass over top-level declarations before unpacking.
              let mut directValids : Array (Expr × Expr) := #[]
              for decl in ← getLCtx do
                if decl.isImplementationDetail then continue
                let dt := (← instantiateMVars decl.type).consumeMData
                if let some #[vMem, _, outputs] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
                  if ← withNewMCtxDepth (isDefEq vMem mem) then
                    directValids := directValids.push (decl.toExpr, outputs)
              if ← tryValidCalls directValids then return true
              -- Full pass over unpacked hypotheses with multi-hop `ValidCall` and `WritableHomes`.
              let ctx ← getCtx
              let mut unpackedDirect : Array (Expr × Expr) := #[]
              let mut earlierValids : Array (Expr × Expr × Expr × Expr) := #[]
              for (proof, dt) in ctx.hyps do
                if let some #[vMem, vIn, outputs] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
                  if ← withNewMCtxDepth (isDefEq vMem mem) then
                    unpackedDirect := unpackedDirect.push (proof, outputs)
                  else
                    earlierValids := earlierValids.push (proof, vMem, vIn, outputs)
                if env.contains `CIL.Safety.WritableHomes.writable_at then
                  if let some (whProof, hMem, _, slots) ← writableHomesFromPair? proof dt none then
                    for (slotIdx, slot) in ← (try listEntries slots catch _ => pure #[]) do
                      let some #[kindExpr, homeRef] :=
                        argumentsOf? (← whnf slot) ``LocalSlot.bytes 2 | continue
                      if (← matchViewOffset homeRef ref).isNone then continue
                      let some whAtMem ← transportWritableHomes ctx whProof hMem mem | continue
                      let savedTry ← saveState
                      try
                        let whT ← Term.exprToSyntax whAtMem
                        let slotEqT ← `(show _[$(quote slotIdx)]? = some _ from rfl)
                        let baseAcc ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
                          (← `($(mkCIdent `CIL.Safety.WritableHomes.writable_at) $whT $slotEqT))
                          none
                        let baseAcc ← instantiateMVars baseAcc
                        unless baseAcc.hasMVar do
                          let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
                          if ← trySliceWrite homeRef wExpr baseAcc then return true
                        savedTry.restore
                      catch _ => savedTry.restore
                if let some #[_, eMem, kindExpr, homeRef] :=
                    argumentsOf? dt `CIL.Safety.EntryHome 4 then
                  if (← withNewMCtxDepth (isDefEq eMem mem)) &&
                      env.contains `CIL.Safety.EntryHome.writable then
                    try
                      let acc ← mkAppM `CIL.Safety.EntryHome.writable #[proof]
                      let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
                      if ← trySliceWrite homeRef wExpr acc then return true
                    catch _ => pure ()
                else if let some #[_, eMem, kindExpr, _, homeRef] :=
                    argumentsOf? dt `CIL.Safety.NumericEntryHome 5 then
                  if (← withNewMCtxDepth (isDefEq eMem mem)) &&
                      env.contains `CIL.Safety.NumericEntryHome.writable then
                    try
                      let acc ← mkAppM `CIL.Safety.NumericEntryHome.writable #[proof]
                      let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
                      if ← trySliceWrite homeRef wExpr acc then return true
                    catch _ => pure ()
                if let some (_, alhs, arhs) := dt.eq? then
                  if (← whnfR arhs).isAppOfArity ``Except.ok 3 then
                    if let some #[aMem, aRef, aWidth, aAlign, aWr] :=
                        argumentsOf? alhs ``CIL.Safety.access 5 then
                      if (← withNewMCtxDepth (isDefEq aMem mem)) &&
                          (← getNatValue? (← whnf aAlign)) == some 1 &&
                          (← whnf aWr).isConstOf ``Bool.true then
                        if ← trySliceWrite aRef aWidth proof then return true
              if ← tryValidCalls unpackedDirect then return true
              if !earlierValids.isEmpty then
                let mut transported : Array (Expr × Expr) := #[]
                for (vProof, vMem, vIn, outputs) in earlierValids do
                  if let some carried ← transportValidCall ctx vProof vMem vIn mem then
                    transported := transported.push (carried, outputs)
                if ← tryValidCalls transported then return true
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
/-- Discharge a `ValidCall memory inputs outputs` goal from `Memory.WellFormed`, existing
    `ValidCall` views (including caller `ValidCall`s transported across `enterFrame`,
    `EntryMemory`, or `MemoryBelow`), checked `read`/`access` hypotheses (including slices and
    transported reads), and writable local homes (`WritableHomes`, `CompleteWritableHomes`,
    `LoopFrame.homes`, `EntryHome`, `NumericEntryHome`, and `bind_entry` `Checked`). -/
private def closeValidCallGoal (mvar : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    mvar.withContext do
      let env ← getEnv
      let target ← whnf (← instantiateMVars (← mvar.getType))
      let some #[mem, inputsExpr, outputsExpr] := argumentsOf? target `CIL.Safety.ValidCall 3
        | return false
      if ← closeConjunctByHead mvar then return true
      let ctx ← collectMemoryContext
      let some formedProof ← ctx.findFormed? mem | return false
      let inItems ← listEntries inputsExpr
      let outItems ← listEntries outputsExpr
      let mut reads : Array (Expr × Expr × Expr × Expr) := #[]
      let mut earlierReads : Array (Expr × Expr × Expr × Expr × Expr) := #[]
      let mut writes : Array (Expr × Expr × Expr) := #[]
      let mut validCalls : Array (Expr × Array (Nat × Expr) × Array (Nat × Expr)) := #[]
      let mut earlierValidCalls : Array (Expr × Expr × Expr × Expr) := #[]
      for (proof, dt) in ctx.hyps do
        if let some #[vMem, vIn, vOut] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
          if ← withNewMCtxDepth (isDefEq vMem mem) then
            let inEntries ← try listEntries vIn catch _ => pure #[]
            let outEntries ← try listEntries vOut catch _ => pure #[]
            validCalls := validCalls.push (proof, inEntries, outEntries)
          else
            earlierValidCalls := earlierValidCalls.push (proof, vMem, vIn, vOut)
        -- Only elaborate `WritableHomes.writable_at` when `outputsExpr` is nonempty.
        if !outItems.isEmpty && env.contains `CIL.Safety.WritableHomes.writable_at then
          if let some (whProof, hMem, _, slots) ← writableHomesFromPair? proof dt none then
            if let some whAtMem ← transportWritableHomes ctx whProof hMem mem then
              for (slotIdx, slot) in ← (try listEntries slots catch _ => pure #[]) do
                let some #[kindExpr, homeRef] :=
                  argumentsOf? (← whnf slot) ``LocalSlot.bytes 2 | continue
                let savedH ← saveState
                try
                  let whT ← Term.exprToSyntax whAtMem
                  let slotEqT ← `(show _[$(quote slotIdx)]? = some _ from rfl)
                  let accProof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
                    (← `($(mkCIdent `CIL.Safety.WritableHomes.writable_at) $whT $slotEqT)) none
                  let accProof ← instantiateMVars accProof
                  unless accProof.hasMVar do
                    let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
                    writes := writes.push (homeRef, wExpr, accProof)
                catch _ => savedH.restore
        -- Collect `EntryHome` / `NumericEntryHome` writable and read facts (at `mem` or earlier).
        if let some #[_, eMem, kindExpr, homeRef] := argumentsOf? dt `CIL.Safety.EntryHome 4 then
          if (← withNewMCtxDepth (isDefEq eMem mem)) &&
              env.contains `CIL.Safety.EntryHome.writable then
            let accProof ← mkAppM `CIL.Safety.EntryHome.writable #[proof]
            writes := writes.push
              (homeRef, mkApp (mkConst `CIL.Safety.localWidth) kindExpr, accProof)
        else if let some #[_, eMem, kindExpr, _, homeRef] :=
            argumentsOf? dt `CIL.Safety.NumericEntryHome 5 then
          let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
          if (← withNewMCtxDepth (isDefEq eMem mem)) &&
              env.contains `CIL.Safety.NumericEntryHome.writable then
            let accProof ← mkAppM `CIL.Safety.NumericEntryHome.writable #[proof]
            writes := writes.push (homeRef, wExpr, accProof)
          if env.contains `CIL.Safety.NumericEntryHome.loaded then
            let loadedProof ← mkAppM `CIL.Safety.NumericEntryHome.loaded #[proof]
            let lType := (← instantiateMVars (← inferType loadedProof)).consumeMData
            if let some (_, _, rhs) := lType.eq? then
              if let some #[_, _, bytes] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                if ← withNewMCtxDepth (isDefEq eMem mem) then
                  reads := reads.push (homeRef, wExpr, bytes, loadedProof)
                else
                  earlierReads := earlierReads.push (eMem, homeRef, wExpr, bytes, loadedProof)
        if let some (_, lhs, rhs) := dt.eq? then
          if let some #[rMem, rRef, rWidth, rAlign] := argumentsOf? lhs ``CIL.Safety.read 4 then
            if (← getNatValue? (← whnf rAlign)) == some 1 then
              if let some #[_, _, bytes] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                if ← withNewMCtxDepth (isDefEq rMem mem) then
                  reads := reads.push (rRef, rWidth, bytes, proof)
                else
                  earlierReads := earlierReads.push (rMem, rRef, rWidth, bytes, proof)
          else if let some #[aMem, aRef, aWidth, aAlign, aWr] :=
              argumentsOf? lhs ``CIL.Safety.access 5 then
            if (← withNewMCtxDepth (isDefEq aMem mem)) &&
                (← getNatValue? (← whnf aAlign)) == some 1 &&
                (← whnf aWr).isConstOf ``Bool.true then
              if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
                writes := writes.push (aRef, aWidth, proof)
      -- Transport earlier `ValidCall`s across multi-hop chains to `mem`.
      for (vProof, vMem, vIn, vOut) in earlierValidCalls do
        if let some carried ← transportValidCall ctx vProof vMem vIn mem then
          let inEntries ← try listEntries vIn catch _ => pure #[]
          let outEntries ← try listEntries vOut catch _ => pure #[]
          validCalls := validCalls.push (carried, inEntries, outEntries)
      -- Transport earlier reads across `MemoryBelow`, disjoint `write`s, and `Confined` calls.
      for (rMem, rRef, rWidth, bytes, rProof) in earlierReads do
        if let some transported ← transportRead ctx rProof rMem rRef rWidth mem then
          reads := reads.push (rRef, rWidth, bytes, transported)
      let formedTerm ← Term.exprToSyntax formedProof
      let mut inWitnesses : Array Term := #[]
      for (_, item) in inItems do
        let itemW ← whnf item
        let mut hit? : Option Term := none
        for (vDecl, vIn, _) in validCalls do
          for (pos, vItem) in vIn do
            if ← withNewMCtxDepth (isDefEq vItem item) then
              let vTerm ← Term.exprToSyntax vDecl
              hit? := some (← `(term|
                CIL.Safety.ValidCall.readable $vTerm _
                  (List.mem_of_getElem? (i := $(quote pos)) rfl)))
              break
          if hit?.isSome then break
        if hit?.isNone then
          if let some #[ref, width] := argumentsOf? itemW `CIL.Safety.ArgumentView.mk 2 then
            for (rRef, rWidth, bytes, rDecl) in reads do
              if (← withNewMCtxDepth (isDefEq rRef ref)) &&
                  (← withNewMCtxDepth (isDefEq rWidth width)) then
                let bTerm ← Term.exprToSyntax bytes
                let rTerm ← Term.exprToSyntax rDecl
                hit? := some (← `(term| ⟨$bTerm, $rTerm⟩))
                break
            -- Fallback: slice a wider read covering `ref` at offset `delta`.
            if hit?.isNone then
              if let some wNat ← getNatValue? (← whnf width) then
                for (rRef, rWidth, _, rDecl) in reads do
                  let some (deltaExpr, isExactRef) ← matchViewOffset rRef ref | continue
                  let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                  let some rwNat ← getNatValue? (← whnf rWidth) | continue
                  if 0 < wNat && deltaNat + wNat ≤ rwNat then
                    let rTerm ← Term.exprToSyntax rDecl
                    let wT := Syntax.mkNumLit (toString wNat)
                    let sliced ← if isExactRef && deltaNat == 0 then
                        pure (Syntax.mkApp (mkCIdent ``CIL.Safety.read_slice_bytes_zero)
                          #[formedTerm, rTerm, wT,
                            ← `(by (try dsimp only); first | decide | omega),
                            ← `(by (try dsimp only); first | decide | omega)])
                      else
                        let dT := Syntax.mkNumLit (toString deltaNat)
                        pure (Syntax.mkApp (mkCIdent ``CIL.Safety.read_slice_bytes)
                          #[formedTerm, rTerm, dT, wT,
                            ← `(by (try dsimp only); first | decide | omega),
                            ← `(by (try dsimp only); first | decide | omega)])
                    hit? := some (← `(term| ⟨_, $sliced⟩))
                    break
            -- Fallback: slice a wider `ValidCall` input view covering `ref` at offset `delta`.
            if hit?.isNone && env.contains `CIL.Safety.ValidCall.input_snapshot then
              if let some wNat ← getNatValue? (← whnf width) then
                for (vDecl, vIn, _) in validCalls do
                  for (pos, vItem) in vIn do
                    let vItemW ← whnf vItem
                    let some #[viewed, vwExpr] :=
                      argumentsOf? vItemW `CIL.Safety.ArgumentView.mk 2 | continue
                    let some (deltaExpr, isExactRef) ← matchViewOffset viewed ref | continue
                    let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                    let some vwNat ← getNatValue? (← whnf vwExpr) | continue
                    if 0 < wNat && deltaNat + wNat ≤ vwNat then
                      let callT ← Term.exprToSyntax vDecl
                      let viewT ← Term.exprToSyntax vItemW
                      let memT ← `(List.mem_of_getElem? (i := $(quote pos)) rfl)
                      let snapT ← `($(mkCIdent `CIL.Safety.ValidCall.input_snapshot)
                        $callT $viewT $memT)
                      let wT := Syntax.mkNumLit (toString wNat)
                      let sliced ← if isExactRef && deltaNat == 0 then
                          pure (Syntax.mkApp (mkCIdent ``CIL.Safety.read_slice_bytes_zero)
                            #[formedTerm, snapT, wT,
                              ← `(by (try dsimp only); first | decide | omega),
                              ← `(by (try dsimp only); first | decide | omega)])
                        else
                          let dT := Syntax.mkNumLit (toString deltaNat)
                          pure (Syntax.mkApp (mkCIdent ``CIL.Safety.read_slice_bytes)
                            #[formedTerm, snapT, dT, wT,
                              ← `(by (try dsimp only); first | decide | omega),
                              ← `(by (try dsimp only); first | decide | omega)])
                      hit? := some (← `(term| ⟨_, $sliced⟩))
                      break
                  if hit?.isSome then break
        let some hit := hit? | return false
        inWitnesses := inWitnesses.push hit
      let mut outWitnesses : Array Term := #[]
      for (_, item) in outItems do
        let itemW ← whnf item
        let mut hit? : Option Term := none
        for (vDecl, _, vOut) in validCalls do
          for (pos, vItem) in vOut do
            if ← withNewMCtxDepth (isDefEq vItem item) then
              let vTerm ← Term.exprToSyntax vDecl
              hit? := some (← `(term|
                CIL.Safety.ValidCall.writable $vTerm _
                  (List.mem_of_getElem? (i := $(quote pos)) rfl)))
              break
          if hit?.isSome then break
        if hit?.isNone then
          if let some #[ref, width] := argumentsOf? itemW `CIL.Safety.ArgumentView.mk 2 then
            for (aRef, aWidth, aDecl) in writes do
              if (← withNewMCtxDepth (isDefEq aRef ref)) &&
                  (← withNewMCtxDepth (isDefEq aWidth width)) then
                hit? := some (← Term.exprToSyntax aDecl)
                break
            -- Fallback: slice a wider `ValidCall` output covering `ref` at offset `delta`.
            if hit?.isNone then
              if let some wNat ← getNatValue? (← whnf width) then
                for (vDecl, _, vOut) in validCalls do
                  for (pos, vItem) in vOut do
                    let vItemW ← whnf vItem
                    let some #[viewed, vwExpr] :=
                      argumentsOf? vItemW `CIL.Safety.ArgumentView.mk 2 | continue
                    let some (deltaExpr, isExactRef) ← matchViewOffset viewed ref | continue
                    let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                    let some vwNat ← getNatValue? (← whnf vwExpr) | continue
                    if 0 < wNat && deltaNat + wNat ≤ vwNat then
                      let callT ← Term.exprToSyntax vDecl
                      let viewT ← Term.exprToSyntax vItemW
                      let memT ← `(List.mem_of_getElem? (i := $(quote pos)) rfl)
                      let wT := Syntax.mkNumLit (toString wNat)
                      if isExactRef && deltaNat == 0 &&
                          env.contains `CIL.Safety.ValidCall.output_slice_zero then
                        hit? := some (Syntax.mkApp
                          (mkCIdent `CIL.Safety.ValidCall.output_slice_zero)
                          #[callT, viewT, memT, wT,
                            ← `(by (try dsimp only); first | decide | omega),
                            ← `(by (try dsimp only); first | decide | omega)])
                        break
                      else if env.contains `CIL.Safety.ValidCall.output_slice then
                        let dT := Syntax.mkNumLit (toString deltaNat)
                        hit? := some (Syntax.mkApp (mkCIdent `CIL.Safety.ValidCall.output_slice)
                          #[callT, viewT, memT, dT, wT,
                            ← `(by (try dsimp only); first | decide | omega),
                            ← `(by (try dsimp only); first | decide | omega)])
                        break
                  if hit?.isSome then break
            -- Fallback: slice a wider writable access or local home covering `ref` at `delta`.
            if hit?.isNone then
              if let some wNat ← getNatValue? (← whnf width) then
                for (aRef, aWidth, aDecl) in writes do
                  let some (deltaExpr, isExactRef) ← matchViewOffset aRef ref | continue
                  let some deltaNat ← getNatValue? (← whnf deltaExpr) | continue
                  let some awNat ← getNatValue? (← whnf aWidth) | continue
                  if 0 < wNat && deltaNat + wNat ≤ awNat then
                    let aTerm ← Term.exprToSyntax aDecl
                    let wT := Syntax.mkNumLit (toString wNat)
                    if isExactRef && deltaNat == 0 then
                      hit? := some (Syntax.mkApp (mkCIdent ``CIL.Safety.access_slice_zero)
                        #[formedTerm, aTerm, wT,
                          ← `(by (try dsimp only); first | decide | omega),
                          ← `(by (try dsimp only); first | decide | omega)])
                    else
                      let dT := Syntax.mkNumLit (toString deltaNat)
                      hit? := some (Syntax.mkApp (mkCIdent ``CIL.Safety.access_slice)
                        #[formedTerm, aTerm, dT, wT,
                          ← `(by (try dsimp only); first | decide | omega),
                          ← `(by (try dsimp only); first | decide | omega)])
                    break
        let some hit := hit? | return false
        outWitnesses := outWitnesses.push hit
      let solveList (witnesses : Array Term) : TacticM Unit := do
        if witnesses.isEmpty then
          evalTactic (← `(tactic| (intro _ h; exact nomatch h)))
        else
          let memId := mkIdent (← mkFreshUserName `member)
          let eqId := mkIdent (← mkFreshUserName `eqView)
          evalTactic (← `(tactic| (
            intro _ $memId:ident
            simp only [List.mem_cons, List.not_mem_nil, or_false] at $memId:ident)))
          for i in [:witnesses.size] do
            let w := witnesses[i]!
            if i + 1 < witnesses.size then
              evalTactic (← `(tactic|
                refine Or.elim $memId:ident
                  (fun $eqId:ident => by subst $eqId:ident; exact $w)
                  (fun $memId:ident => ?_)))
            else
              evalTactic (← `(tactic| (subst $memId:ident; exact $w)))
      let rem ← Tactic.run mvar do
        evalTactic (← `(tactic|
          refine CIL.Safety.ValidCall.mk $formedTerm ?_ ?_))
        let [gIn, gOut] ← getGoals | throwError "Expected readable and writable subgoals"
        setGoals [gIn]
        solveList inWitnesses
        let rIn ← getGoals
        setGoals [gOut]
        solveList outWitnesses
        let rOut ← getGoals
        setGoals (rIn ++ rOut)
      if rem.isEmpty then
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
/-- In non-snapshot mode, unpack `SpanView.validate`, `read`, and `form` from `call.post` and,
    for empty-footprint calls, lazily carry `WellFormed`, `MemoryBelow`, `ValidCall` (via
    `cilOutputCall`), `StaticWorldValid`, and bare `read`/`form` to `afterMem`. -/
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
                withNewMCtxDepth (isDefEq m afterMem)
              else if let some #[m, _, _, _] := argumentsOf? l ``CIL.Safety.read 4 then
                withNewMCtxDepth (isDefEq m afterMem)
              else if let some #[m, _] := argumentsOf? l ``CIL.Safety.form 2 then
                withNewMCtxDepth (isDefEq m afterMem)
              else pure false
            if isTargetMem then
              let nm ← mkFreshUserName `cilOutputFact
              replaceMainGoal [(← addFact (← getMainGoal) nm pt p).2]
    catch _ => savedPost.restore
  -- Scan `lctx` cheaply for facts directly at `beforeMem` before checking the next instruction
  -- or unfolding `CallResult.framed`; return immediately when nothing needs carrying.
  let mut formedBefore? : Option Expr := none
  let mut validBefores : Array Expr := #[]
  let mut readBefores : Array Expr := #[]
  let mut formBefores : Array Expr := #[]
  let mut worldBefores : Array (Expr × Expr) := #[]
  let matchesBefore (m : Expr) : MetaM Bool :=
    if m == beforeMem then pure true else withNewMCtxDepth (isDefEq m beforeMem)
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    if dt.isAppOfArity ``Memory.WellFormed 1 then
      if formedBefore?.isNone && (← matchesBefore dt.appArg!) then
        formedBefore? := some decl.toExpr
    else if let some #[vMem, _, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
      if ← matchesBefore vMem then
        validBefores := validBefores.push decl.toExpr
    else if let some #[d, wMem] := argumentsOf? dt ``StaticWorldValid 2 then
      if ← matchesBefore wMem then
        worldBefores := worldBefores.push (d, decl.toExpr)
    else if let some (_, hlhs, hrhs) := dt.eq? then
      let l := hlhs.consumeMData
      if let some #[rMem, _, _, _] := argumentsOf? l ``CIL.Safety.read 4 then
        if (← matchesBefore rMem) && (← whnfR hrhs).isAppOfArity ``Except.ok 3 then
          readBefores := readBefores.push decl.toExpr
      else if let some #[fMem, _] := argumentsOf? l ``CIL.Safety.form 2 then
        if (← matchesBefore fMem) && (← whnfR hrhs).isAppOfArity ``Except.ok 3 then
          formBefores := formBefores.push decl.toExpr
  if validBefores.isEmpty && readBefores.isEmpty &&
      formBefores.isEmpty && worldBefores.isEmpty then
    return
  -- Skip empty-footprint carry completely when the next instruction is a scalar or void `ret`
  -- that reads no memory.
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
    try
      let lookup ← mkAppM ``GetElem?.getElem? #[args[0]!, args[2]!]
      let some #[_, body] := argumentsOf? (← whnf lookup) ``Option.some 2 | return false
      let code ← mkAppM ``CIL.Method.code #[body]
      let instr ← mkAppM ``GetElem?.getElem? #[code, args[3]!]
      let some #[_, op] := argumentsOf? (← whnf instr) ``Option.some 2 | return false
      return op.consumeMData.isConstOf ``CIL.Instruction.ret
    catch _ => return false
  if skipEmptyCarry then return
  let savedEmpty ← saveState
  try
    let framed ← mkAppM ``CIL.Safety.CallResult.framed #[callDecl.toExpr]
    let framedTy ← instantiateMVars (← inferType framed)
    let framedW ← match ← unfoldDefinition? framedTy.consumeMData with
      | some u => pure u.headBeta
      | none => pure framedTy
    let some #[fp, _, _] := argumentsOf? framedW ``CIL.Safety.Confined 3 | return
    unless (← whnf fp).isAppOf ``List.nil do return
    if formedBefore?.isNone then
      if let some v0 := validBefores[0]? then
        formedBefore? := some (← mkAppM `CIL.Safety.ValidCall.wellFormed #[v0])
    let framedClean := mkApp2 (mkConst ``id [Level.zero])
      (mkApp3 (mkConst ``CIL.Safety.Confined)
        (mkApp (mkConst ``List.nil [Level.zero])
          (mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
            (mkConst ``Reference) (mkConst ``Nat)))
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
            let fcT ← Term.exprToSyntax framedClean
            let faT ← Term.exprToSyntax fAfter
            for vProof in validBefores do
              let savedV ← saveState
              try
                let vT ← Term.exprToSyntax vProof
                let nextV ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
                  (← `($(mkCIdent `CIL.Safety.ValidCall.after_confined)
                    $vT $fcT $faT (fun _ _ _ h => nomatch h))) none
                let nextV ← instantiateMVars nextV
                unless nextV.hasMVar do
                  let nextVTy ← instantiateMVars (← inferType nextV)
                  let nm ← mkFreshUserName `cilOutputCall
                  replaceMainGoal [(← addFact (← getMainGoal) nm nextVTy nextV).2]
                  carriedValidRef.set true
              catch _ => savedV.restore
    let carriedValid ← carriedValidRef.get
    if let some fBefore := formedBefore? then
      withMainContext do
        if !readBefores.isEmpty then
          let fBeforeT ← Term.exprToSyntax fBefore
          let fcT ← Term.exprToSyntax framedClean
          for rProof in readBefores do
            let savedR ← saveState
            try
              let rT ← Term.exprToSyntax rProof
              let nextR ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
                (← `(CIL.Safety.Confined.read_apart
                  $fcT $fBeforeT $rT (fun _ h => nomatch h))) none
              let nextR ← instantiateMVars nextR
              unless nextR.hasMVar do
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
            if ← withReducible (withNewMCtxDepth (isDefEq d progDescs)) then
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
    restricts extraction to `List Value` or `Value` call outputs so non-`ret` steps do not retry
    with scalar equalities that cannot unblock a failing store or load. -/
private def callPostOutputEqs (stackExpr : Expr) (abstractStackOnly : Bool := false) :
    TacticM (Array Term) := withMainContext do
  let stackExpr ← instantiateMVars stackExpr
  let mut eqs : Array Term := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    let some #[_, outTy, _, _, _, _, _, _, outExpr] := argumentsOf? dt ``CIL.Safety.CallResult 9
      | continue
    if abstractStackOnly then
      let outTyC := outTy.consumeMData
      let isAbstractStack := outTyC.isConstOf ``CIL.Safety.Value ||
        (outTyC.isAppOfArity ``List 1 && outTyC.appArg!.consumeMData.isConstOf ``CIL.Safety.Value)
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
            eqs := eqs.push (← Term.exprToSyntax proof)
          else if r == mkFVar outFVar && !l.containsFVar outFVar then
            let sym ← mkEqSymm proof
            eqs := eqs.push (← Term.exprToSyntax sym)
    catch _ => pure ()
  return eqs

open Lean Elab Tactic Meta in
/-- Apply a matching contract and expose its `CallResult` to the caller continuation. When
    `inSnapshotMode` is `false`, lazily carries non-snapshot facts across empty-footprint calls. -/
def cilContractApply (methodFound instructionFound : Term) (facts : Array Term)
    (inSnapshotMode : Bool := false) : TacticM Unit := do
  let mut candidates := facts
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
        let mut remainingPre : List MVarId := []
        let hadGhostMVar := (← instantiateMVars input).hasExprMVar
        let closedDirectly ← if hadGhostMVar then pure false else do
          if ← closeConjunctByHead permitted then pure true else closeValidCallGoal permitted
        if !closedDirectly then
          let beforePrecondition ← saveState
          let closedBySimpOnly ←
            if facts.isEmpty then pure false
            else try
                evalTactic (← `(tactic| focus (simp only [$[$facts:term],*]; done)))
                pure true
              catch _ =>
                beforePrecondition.restore
                pure false
          if !closedBySimpOnly then
            -- Unfold `MethodContract.pre` and split conjunctions so single preconditions and
            -- individual conjuncts can discharge via direct hypothesis lookup or `simp`, and
            -- instantiate ghost contract inputs (e.g. a local home's remembered value). Keep a
            -- partial split only when it resolved ghost metavariables; otherwise leave the
            -- original precondition goal untouched when not every conjunct closed.
            let savedSplit ← saveState
            try
              let subgoals ← Tactic.run permitted do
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
                    if ← closeValidCallGoal curGoal then continue
                    if ← closePreconditionConjunct curGoal then continue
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
                      evalTactic (← `(tactic| (simp [$[$facts:term],*]; done)))
                    else if hadGhostMVar then
                      evalTactic (← `(tactic| (
                        first | assumption | trivial | rfl | (simp [$[$facts:term],*]; done))))
                    else
                      evalTactic (← `(tactic|
                        first | assumption | (simp [$[$facts:term],*]; done)))
                  catch _ =>
                    savedSub.restore
                    if !hadGhostMVar then throwError "Conjunct remained open"
                    unsolved := unsolved ++ [subgoal]
                setGoals unsolved
              if subgoals.isEmpty || (hadGhostMVar && !(← instantiateMVars input).hasExprMVar) then
                remainingPre := subgoals
              else
                savedSplit.restore
            catch _ => savedSplit.restore
        if (← instantiateMVars input).hasExprMVar then
          throwError "The contract input has fields not determined by the call or precondition"
        setGoals [continuation]
        let (called, output, call) ← continuation.withContext cilCallNames
        evalTactic (← `(tactic| (
          intro $called:ident $output:ident $call:ident
          cil_unfold_contracts
          cil_stack_cleanup)))
        withMainContext do
          let postTarget ← instantiateMVars (← getMainTarget)
          if (postTarget.find? fun e =>
              e.isConstOf ``Prod.fst || e.isConstOf ``Prod.snd).isSome then
            evalTactic (← `(tactic| try dsimp only [Prod.fst, Prod.snd]))
        -- In non-snapshot mode, lazily carry `ValidCall`, `WellFormed`, `MemoryBelow`, `form`,
        -- `read`, and `call.post` facts across empty-footprint calls so straight-line walks
        -- without local homes continue stepping past pure helper calls.
        unless inSnapshotMode do
          carryNonSnapshotCallFacts call.getId
        let remaining ← getGoals
        let preGoals ← if !remainingPre.isEmpty then pure remainingPre
          else if ← permitted.isAssigned then pure [] else pure [permitted]
        setGoals (remaining ++ preGoals ++ siblings)
        return
      catch _ => saved.restore
  throwError "No matching contract with an established precondition"

open Lean Elab Tactic Meta in
/-- Take one contract-stepping instruction step using pre-normalized `facts`. When
    `inSnapshotMode` is `true`, leaves post-call fact transport to the snapshot walker. -/
def cilContractStepNormalized (facts : Array Term) (inSnapshotMode : Bool := false) :
    TacticM Unit := withMainContext do
    -- The lookups read the supplied facts, so they run on the record of those facts.
    let (methodFound, instructionFound, operation) ← withNormalNodes facts <|
      cilFetchedOp ``CIL.Safety.run_next_exists some 4 facts
    let currentFacts := facts ++ (← cilOutputFacts operation)
    let facts := currentFacts
    withNormalNodes currentFacts do
    if callsCallee operation && !(← unlinkedModelSite operation instructionFound facts) then
      let saved ← saveState
      try cilContractApply methodFound instructionFound facts inSnapshotMode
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
            let mut suppliedForms : Array Expr := #[]
            for f in facts do
              let savedF ← saveState
              try
                let fExpr ← Term.withoutErrToSorry <| Term.elabTerm f none
                let fType := (← instantiateMVars (← inferType fExpr)).consumeMData
                if let some (_, lhs, rhs) := fType.eq? then
                  if let some #[m, r] := argumentsOf? lhs ``CIL.Safety.form 2 then
                    if (← withNewMCtxDepth (isDefEq m memory)) &&
                        (← whnfR rhs).isAppOfArity ``Except.ok 3 then
                      suppliedForms := suppliedForms.push r
              catch _ => pure ()
              savedF.restore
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
              for d in ← getLCtx do
                if d.isImplementationDetail then continue
                let some (_, lhs, rhs) := (← instantiateMVars d.type).consumeMData.eq? | continue
                let some #[m, r] := argumentsOf? lhs ``CIL.Safety.form 2 | continue
                if (← withNewMCtxDepth (isDefEq m memory)) &&
                    (← withNewMCtxDepth (isDefEq r refExpr)) &&
                    (← whnfR rhs).isAppOfArity ``Except.ok 3 then
                  hit? := some d.toExpr; break
              if hit?.isNone then
                hit? ← deriveFormFromContext memory refExpr
              if let some fp := hit? then
                extraForms := extraForms.push (← Term.exprToSyntax fp)
                suppliedForms := suppliedForms.push refExpr
          if extraForms.isEmpty then throw firstErr
          cilContractApply methodFound instructionFound (facts ++ extraForms) inSnapshotMode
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
        let extra ← withMainContext do
          let target ← instantiateMVars (← getMainTarget)
          let some runApp := headRunTerm? target | return #[]
          let args := runApp.getAppArgs
          let mut out ← callPostOutputEqs args[6]! (abstractStackOnly := true)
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
                out := out.push (← Term.exprToSyntax fp)
          return out
        if extra.isEmpty then throw err
        advance (curFacts ++ extra)
    unless [``CIL.Instruction.stind, ``CIL.Instruction.stobj, ``CIL.Instruction.stfld,
        ``CIL.Instruction.initobj, ``CIL.Instruction.ldflda, ``CIL.Instruction.ldobj,
        ``CIL.Instruction.ldsflda, ``CIL.Instruction.ldarga, ``CIL.Instruction.ldloca,
        ``CIL.Instruction.call].contains operation do
      advanceWithPostEqFallback facts
      return
    let saved ← saveState
    if operation != ``CIL.Instruction.ldobj && (← cilOnlyInputFacts operation facts) then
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
        let postEqs ← withMainContext do
          let target ← instantiateMVars (← getMainTarget)
          let some runApp := headRunTerm? target | return #[]
          callPostOutputEqs runApp.getAppArgs[6]! (abstractStackOnly := true)
        if postEqs.isEmpty then throw error
        advance (facts ++ postEqs)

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
        if declaration.isImplementationDetail || before.contains declaration.fvarId then continue
        let stated := (← instantiateMVars declaration.type).consumeMData
        unless stated.isAppOf ``CIL.Safety.CallResult do continue
        let arguments := stated.getAppArgs
        let mut current := goal
        if let some (.fvar final) := arguments[arguments.size - 2]? then
          current ← current.rename final called
        if let some (.fvar result) := arguments.back? then current ← current.rename result output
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
private def cilNoCallDiagnostic : TacticM MessageData := do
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
private def reprepareAfterMixedEntry (initialCount : Nat) (facts prepared : Array Term) :
    TacticM (Array Term) := withMainContext do
  let lctx ← getLCtx
  if lctx.size == initialCount then return prepared
  let mut sawHomes := false
  for decl in lctx do
    if decl.index ≥ initialCount && !decl.isImplementationDetail then
      if (← instantiateMVars decl.type).consumeMData.isAppOfArity ``WritableHomes 4 then
        sawHomes := true
        break
  if sawHomes then prepareStepFacts facts else return prepared

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cil_contract_steps [$facts:term,*] with $called:ident $output:ident $call:ident) =>
    withMainContext do
    let before := (← getLCtx).getFVarIds
    evalTactic (← `(tactic| cil_contract_steps [$facts,*]))
    unless ← cilNameCall before called.getId output.getId call.getId do
      throwError (← cilNoCallDiagnostic)
  | `(tactic| cil_contract_steps [$facts:term,*]) => do
    let initialCount ← withMainContext do return (← getLCtx).size
    let prepared ← prepareStepFacts facts.getElems
    withMainContext <| evalTactic (← `(tactic| cil_contract_prepare [$[$prepared:term],*]))
    let prepared ← reprepareAfterMixedEntry initialCount facts.getElems prepared
    try
      withMainContext <| evalTactic (← `(tactic| (
        cil_normal_run
          cil_steps_from "cil_contract_steps took no step: the method or instruction lookup, or \
            the first step, did not close; pass the lookup hypothesis, feature facts or step facts"
            cil_contract_step_normalized [$[$prepared:term],*])))
    catch err =>
      let diag ← cilNoCallDiagnostic
      let diagStr ← diag.toString
      if (diagStr.splitOn "missing `form").length > 1 then
        throwError diag
      throw err
  | `(tactic| cil_contract_steps $count:num [$facts:term,*]) => do
    let initialCount ← withMainContext do return (← getLCtx).size
    let prepared ← prepareStepFacts facts.getElems
    withMainContext <| evalTactic (← `(tactic| cil_contract_prepare [$[$prepared:term],*]))
    let prepared ← reprepareAfterMixedEntry initialCount facts.getElems prepared
    let next ← `(tactic| cil_contract_step_normalized [$[$prepared:term],*])
    withNormalRun do
      for _ in [:count.getNat] do
        let saved ← saveState
        try
          evalTactic next
        catch _ =>
          saved.restore
          break
  | `(tactic| cil_contract_steps [$facts:term,*] until $continuation) => do
    let initialCount ← withMainContext do return (← getLCtx).size
    let prepared ← prepareStepFacts facts.getElems
    let (direct, finish) ← cilContractContinuation continuation
    withMainContext <| evalTactic (← `(tactic| (first
      | (cil_strict exact $direct)
      | (
        cil_contract_prepare [$[$prepared:term],*]))))
    unless (← getGoals).isEmpty do
      let prepared ← reprepareAfterMixedEntry initialCount facts.getElems prepared
      withMainContext <| evalTactic (← `(tactic| (
        cil_normal_run
          repeat first
          | (cil_strict $finish)
          | cil_contract_step_normalized [$[$prepared:term],*])))

open Lean Elab Tactic Meta in
/-- Run `cil_contract_call` with fallback derivation of missing `Memory.WellFormed` and stack
    reference `form` facts (including from `LoopFrame`), and a clear diagnostic on failure. -/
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
  let saved ← saveState
  try
    tryCall facts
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
          withNewMCtxDepth (isDefEq dt.appArg! memory)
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
    site: leaves the `precondition`, then the continuation over the callee's final memory,
    typed output and `CallResult`. -/
syntax "cil_contract_call" term:max term:max (" at " ident)? "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| cil_contract_call $holds $input $[at $site:ident]? [$facts:term,*]) =>
    cilContractCallElab holds input site facts.getElems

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
