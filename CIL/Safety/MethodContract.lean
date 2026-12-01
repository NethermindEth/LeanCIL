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
  -- Carry any `StaticWorldValid` hypothesis in scope across the newly entered frame.
  withMainContext do
    let some setupDecl := (← getLCtx).findFromUserName? setupId.getId | return
    let setupType := (← instantiateMVars setupDecl.type).consumeMData
    let some (_, lhs, _) := setupType.eq? | return
    let some #[_, _, callerMem] := argumentsOf? lhs ``CIL.Safety.enterFrame 3 | return
    let mut callerFormed? : Option Expr := none
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let dt := (← instantiateMVars decl.type).consumeMData
      if let some #[m] := argumentsOf? dt ``Memory.WellFormed 1 then
        if ← withNewMCtxDepth (isDefEq m callerMem) then
          callerFormed? := some decl.toExpr; break
      else if let some #[m, _, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
        if ← withNewMCtxDepth (isDefEq m callerMem) then
          callerFormed? := some (← mkAppM `CIL.Safety.ValidCall.wellFormed #[decl.toExpr]); break
      else if let some #[_, m] := argumentsOf? dt `CIL.Safety.EntryMemory 2 then
        if ← withNewMCtxDepth (isDefEq m callerMem) then
          callerFormed? := some (← mkAppM `CIL.Safety.EntryMemory.wellFormed #[decl.toExpr]); break
    let some callerFormed := callerFormed? | return
    let decls := (← getLCtx).decls.toArray
    for decl? in decls do
      let some decl := decl? | continue
      if decl.isImplementationDetail then continue
      let dt := (← instantiateMVars decl.type).consumeMData
      if let some #[descriptors, m] := argumentsOf? dt ``StaticWorldValid 2 then
        if ← withNewMCtxDepth (isDefEq m callerMem) then
          let saved ← saveState
          try
            let proof ← mkAppOptM ``enterFrame_preserves_static_world
              #[some descriptors, none, none, none, none, none,
                some callerFormed, some decl.toExpr, some setupDecl.toExpr]
            let proofType ← instantiateMVars (← inferType proof)
            replaceMainGoal [(← addFact (← getMainGoal) decl.userName proofType proof).2]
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
    let raw ← goal.withContext do instantiateMVars (← goal.getType)
    let rawHead := raw.consumeMData.getAppFn
    -- Keep atomic CIL world/call/equality goals folded so `whnf` never unfolds `StaticWorldValid`
    -- (and any large static descriptor lists inside it) into raw conjunctions.
    if rawHead.isConstOf `CIL.Safety.StaticWorldValid ||
        rawHead.isConstOf `CIL.Safety.StaticRegistryValid ||
        rawHead.isConstOf `CIL.Safety.ValidCall ||
        rawHead.isConstOf ``Memory.WellFormed ||
        rawHead.isConstOf ``Eq then
      -- Defer to `closeConjunctByHead` instead of running unfiltered `assumptionCore`, which
      -- would unfold `read`/`access` equalities against unrelated hypotheses.
      out := out ++ [goal]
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

open Lean Elab Tactic Meta in
/-- Extract a `WritableHomes` expression (at `mem`) from a local declaration: direct
    `WritableHomes`, `CompleteWritableHomes.writable`, `LoopFrame.homes`, or a `bind_entry`
    `Checked` structure's `.writableHomes`. -/
private def writableHomesAt? (decl : LocalDecl) (mem : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let dt := (← instantiateMVars decl.type).consumeMData
  if let some #[hMem, _, _, slots] := argumentsOf? dt `CIL.Safety.WritableHomes 4 then
    if ← withNewMCtxDepth (isDefEq hMem mem) then return some (decl.toExpr, slots)
  else if let some #[hMem, _, _, slots] :=
      argumentsOf? dt `CIL.Safety.CompleteWritableHomes 4 then
    if (← withNewMCtxDepth (isDefEq hMem mem)) &&
        env.contains `CIL.Safety.CompleteWritableHomes.writable then
      return some (← mkAppM `CIL.Safety.CompleteWritableHomes.writable #[decl.toExpr], slots)
  else if let some #[_, _, fMem, _, slots, _] := argumentsOf? dt `CIL.Safety.LoopFrame 6 then
    if (← withNewMCtxDepth (isDefEq fMem mem)) && env.contains `CIL.Safety.LoopFrame.homes then
      return some (← mkAppM `CIL.Safety.LoopFrame.homes #[decl.toExpr], slots)
  else if let .const structName levels := dt.getAppFn then
    let whName := structName ++ `writableHomes
    if env.contains whName then
      try
        let app := mkAppN (mkConst whName levels) (dt.getAppArgs.push decl.toExpr)
        let appType := (← instantiateMVars (← inferType app)).consumeMData
        if let some #[hMem, _, _, slots] := argumentsOf? appType `CIL.Safety.WritableHomes 4 then
          if ← withNewMCtxDepth (isDefEq hMem mem) then return some (app, slots)
      catch _ => pure ()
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

open Lean Meta in
/-- Extract `(caller, entered, setupProof)` from an `enterFrame` equality or a structure's
    `.setup` field (such as a `bind_entry` `Checked` structure). -/
private def extractEnterSetup? (decl : LocalDecl) : MetaM (Option (Expr × Expr × Expr)) := do
  let checkSetup (proof type : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
    let some (_, lhs, rhs) := type.consumeMData.eq? | return none
    let some #[_, _, caller] := argumentsOf? lhs ``enterFrame 3 | return none
    let some #[_, _, pair] := argumentsOf? (← whnfR rhs) ``Except.ok 3 | return none
    let some #[_, _, _, entered] := argumentsOf? (← whnfR pair) ``Prod.mk 4 | return none
    return some (caller, entered, proof)
  let dt := (← instantiateMVars decl.type).consumeMData
  if let some hit ← checkSetup decl.toExpr dt then return some hit
  if let .const structName _ := dt.getAppFn then
    if let some info := getStructureInfo? (← getEnv) structName then
      if info.fieldNames.contains `setup then
        try
          let proj ← mkProjection decl.toExpr `setup
          return ← checkSetup proj (← instantiateMVars (← inferType proj))
        catch _ => pure ()
  return none

open Lean Meta in
/-- Collect all `Memory.WellFormed` proofs, `enterFrame` setups, and `MemoryBelow` edges
    (including `EntryMemory.kept` and `enterFrame_preserves_caller_memory`) in the local context,
    deriving `entered.WellFormed` across `enterFrame` when the caller is well-formed. -/
private def collectMemoryContext :
    MetaM (Array (Expr × Expr) × Array (Expr × Expr × Expr) ×
      Array (Expr × Expr × Expr × Expr)) := do
  let env ← getEnv
  let mut formedAt : Array (Expr × Expr) := #[]
  let mut enterSetups : Array (Expr × Expr × Expr) := #[]
  let mut belowEdges : Array (Expr × Expr × Expr × Expr) := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dt := (← instantiateMVars decl.type).consumeMData
    if dt.isAppOfArity ``Memory.WellFormed 1 then
      formedAt := formedAt.push (dt.appArg!, decl.toExpr)
    else if let some #[vMem, _, _] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
      formedAt := formedAt.push (vMem, ← mkAppM `CIL.Safety.ValidCall.wellFormed #[decl.toExpr])
    else if let some #[srcMem, eMem] := argumentsOf? dt `CIL.Safety.EntryMemory 2 then
      if env.contains `CIL.Safety.EntryMemory.wellFormed then
        formedAt := formedAt.push (eMem, ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[decl.toExpr])
      if env.contains `CIL.Safety.EntryMemory.kept then
        let kept ← mkAppM `CIL.Safety.EntryMemory.kept #[decl.toExpr]
        belowEdges := belowEdges.push
          (mkApp (mkConst ``Memory.nextIdentity) srcMem, srcMem, eMem, kept)
    else if let some #[w, srcMem, dstMem] := argumentsOf? dt `CIL.Safety.MemoryBelow 3 then
      belowEdges := belowEdges.push (w, srcMem, dstMem, decl.toExpr)
    else if let some #[_, _, fMem, _, _, _] := argumentsOf? dt `CIL.Safety.LoopFrame 6 then
      if env.contains `CIL.Safety.LoopFrame.wellFormed then
        formedAt := formedAt.push (fMem, ← mkAppM `CIL.Safety.LoopFrame.wellFormed #[decl.toExpr])
    if let some (caller, entered, setupProof) ← extractEnterSetup? decl then
      enterSetups := enterSetups.push (caller, entered, setupProof)
      if env.contains ``CIL.Safety.enterFrame_preserves_caller_memory then
        try
          let kept ← mkAppOptM ``CIL.Safety.enterFrame_preserves_caller_memory
            #[none, none, none, none, none, some setupProof]
          belowEdges := belowEdges.push
            (mkApp (mkConst ``Memory.nextIdentity) caller, caller, entered, kept)
        catch _ => pure ()
    if let .const structName _ := dt.getAppFn then
      if let some info := getStructureInfo? env structName then
        if info.fieldNames.contains `entryMemory then
          try
            let proj ← mkProjection decl.toExpr `entryMemory
            let pType := (← instantiateMVars (← inferType proj)).consumeMData
            if let some #[srcMem, eMem] := argumentsOf? pType `CIL.Safety.EntryMemory 2 then
              if env.contains `CIL.Safety.EntryMemory.wellFormed then
                formedAt := formedAt.push
                  (eMem, ← mkAppM `CIL.Safety.EntryMemory.wellFormed #[proj])
              if env.contains `CIL.Safety.EntryMemory.kept then
                let kept ← mkAppM `CIL.Safety.EntryMemory.kept #[proj]
                belowEdges := belowEdges.push
                  (mkApp (mkConst ``Memory.nextIdentity) srcMem, srcMem, eMem, kept)
          catch _ => pure ()
  for (caller, entered, setupProof) in enterSetups do
    let hasEntered ← formedAt.anyM fun (m, _) => withNewMCtxDepth (isDefEq m entered)
    if !hasEntered then
      for (fMem, fProof) in formedAt do
        if ← withNewMCtxDepth (isDefEq fMem caller) then
          try
            let wf ← mkAppOptM ``CIL.Safety.enterFrame_preserves_wellFormed
              #[none, none, none, none, none, some fProof, some setupProof]
            formedAt := formedAt.push (entered, wf)
            break
          catch _ => pure ()
  return (formedAt, enterSetups, belowEdges)

open Lean Elab Tactic Meta in
/-- Derive an atomic precondition conjunct that is not directly an assumption:
    - `mem.WellFormed` from `ValidCall`, `EntryMemory`, `LoopFrame`, `Checked`, or `enterFrame`;
    - `access mem ref width 1 true = .ok ()` from `ValidCall.writable` / `ValidCall.output_slice`
      (including `ValidCall`s transported across `enterFrame` or `MemoryBelow`), `WritableHomes`,
      `EntryHome`, or slicing a wider writable access;
    - `access mem ref width 1 false = .ok ()` from `read_access` (including wider reads);
    - `StaticWorldValid descriptors mem` from `enterFrame_preserves_static_world`. -/
private def closePreconditionConjunct (mvar : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    mvar.withContext do
      let env ← getEnv
      let target := (← instantiateMVars (← mvar.getType)).consumeMData
      -- 1. `mem.WellFormed`
      if target.isAppOfArity ``Memory.WellFormed 1 then
        let mem := target.appArg!
        let (formedAt, _, _) ← collectMemoryContext
        for (fMem, fProof) in formedAt do
          if ← withNewMCtxDepth (isDefEq fMem mem) then
            mvar.assign fProof
            return true
        return false
      -- 2. `StaticWorldValid descriptors mem` across `enterFrame`
      if let some #[descriptors, mem] := argumentsOf? target `CIL.Safety.StaticWorldValid 2 then
        if env.contains `CIL.Safety.enterFrame_preserves_static_world then
          let (formedAt, enterSetups, _) ← collectMemoryContext
          let mut worlds : Array (Expr × Expr) := #[]
          for decl in ← getLCtx do
            if decl.isImplementationDetail then continue
            let dt := (← instantiateMVars decl.type).consumeMData
            if let some #[d, wMem] := argumentsOf? dt `CIL.Safety.StaticWorldValid 2 then
              if ← withReducible (withNewMCtxDepth (isDefEq d descriptors)) then
                worlds := worlds.push (wMem, decl.toExpr)
          for (caller, entered, setupProof) in enterSetups do
            unless ← withNewMCtxDepth (isDefEq entered mem) do continue
            for (wMem, worldProof) in worlds do
              unless ← withNewMCtxDepth (isDefEq wMem caller) do continue
              for (fMem, fProof) in formedAt do
                unless ← withNewMCtxDepth (isDefEq fMem caller) do continue
                let savedApp ← saveState
                try
                  let proof ← mkAppOptM `CIL.Safety.enterFrame_preserves_static_world
                    #[some descriptors, none, none, none, none, none,
                      some fProof, some worldProof, some setupProof]
                  if ← isDefEq (← inferType proof) target then
                    mvar.assign proof
                    return true
                  savedApp.restore
                catch _ => savedApp.restore
        return false
      -- 3. `access mem ref width 1 writing = .ok ()`
      if let some (_, lhs, rhs) := target.eq? then
        if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
          if let some #[mem, ref, widthExpr, alignExpr, writingExpr] :=
              argumentsOf? lhs ``CIL.Safety.access 5 then
            if (← getNatValue? (← whnf alignExpr)) == some 1 then
              let isWrite := (← whnf writingExpr).isConstOf ``Bool.true
              let widthNat? ← getNatValue? (← whnf widthExpr)
              let memCtxCache ← IO.mkRef
                (none : Option (Array (Expr × Expr) × Array (Expr × Expr × Expr) ×
                  Array (Expr × Expr × Expr × Expr)))
              let getMemCtx := do
                if let some cached ← memCtxCache.get then return cached
                let computed ← collectMemoryContext
                memCtxCache.set (some computed)
                return computed
              let getFormedAtMem := do
                let (formedAt, _, _) ← getMemCtx
                for (fMem, fProof) in formedAt do
                  if ← withNewMCtxDepth (isDefEq fMem mem) then return some fProof
                return none
              if !isWrite then
                -- `read_access` for readable access (exact or sliced from a wider read).
                for decl in ← getLCtx do
                  if decl.isImplementationDetail then continue
                  let dt := (← instantiateMVars decl.type).consumeMData
                  if let some (_, rlhs, rrhs) := dt.eq? then
                    if (← whnfR rrhs).isAppOfArity ``Except.ok 3 then
                      if let some #[rMem, rRef, rWidth, rAlign] :=
                          argumentsOf? rlhs ``CIL.Safety.read 4 then
                        if (← withNewMCtxDepth (isDefEq rMem mem)) &&
                            (← getNatValue? (← whnf rAlign)) == some 1 then
                          if (← withNewMCtxDepth (isDefEq rRef ref)) &&
                              (← withNewMCtxDepth (isDefEq rWidth widthExpr)) then
                            mvar.assign (← mkAppM ``CIL.Safety.read_access #[decl.toExpr])
                            return true
                          if let some wNat := widthNat? then
                            if let some (deltaExpr, isExactRef) ← matchViewOffset rRef ref then
                              if let (some deltaNat, some rwNat) :=
                                  (← getNatValue? (← whnf deltaExpr),
                                   ← getNatValue? (← whnf rWidth)) then
                                if 0 < wNat && deltaNat + wNat ≤ rwNat then
                                  if let some formedProof ← getFormedAtMem then
                                    let savedTry ← saveState
                                    try
                                      let fT ← Term.exprToSyntax formedProof
                                      let rT ← Term.exprToSyntax decl.toExpr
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
                                      let proof ← Term.withoutErrToSorry <| Term.withSynthesize <|
                                        Term.elabTerm (← `(CIL.Safety.read_access $slicedT))
                                          (some target)
                                      let proof ← instantiateMVars proof
                                      unless proof.hasMVar do
                                        mvar.assign proof
                                        return true
                                      savedTry.restore
                                    catch _ => savedTry.restore
                return false
              -- Writable access: try direct `ValidCall` outputs and matching writable homes first,
              -- computing `collectMemoryContext` lazily only when transport or slicing is needed.
              let mut directValids : Array (Expr × Expr) := #[]
              let mut earlierValids : Array (Expr × Expr × Expr) := #[]
              for decl in ← getLCtx do
                if decl.isImplementationDetail then continue
                let dt := (← instantiateMVars decl.type).consumeMData
                if let some #[vMem, _, outputs] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
                  if ← withNewMCtxDepth (isDefEq vMem mem) then
                    directValids := directValids.push (decl.toExpr, outputs)
                  else
                    earlierValids := earlierValids.push (decl.toExpr, vMem, outputs)
              let tryValidCalls (valids : Array (Expr × Expr)) : TacticM Bool := do
                for (vProof, outputs) in valids do
                  for (pos, view) in ← listEntries outputs do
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
              if ← tryValidCalls directValids then return true
              -- Writable homes (match reference offset BEFORE elaborating `writable_at`) and wider
              -- raw writable `access` hypotheses.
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
              for decl in ← getLCtx do
                if decl.isImplementationDetail then continue
                let dt := (← instantiateMVars decl.type).consumeMData
                if env.contains `CIL.Safety.WritableHomes.writable_at then
                  if let some (whProof, slots) ← writableHomesAt? decl mem then
                    for (slotIdx, slot) in ← listEntries slots do
                      let some #[kindExpr, homeRef] :=
                        argumentsOf? (← whnf slot) ``LocalSlot.bytes 2 | continue
                      -- Check offset match before elaborating `WritableHomes.writable_at`.
                      if (← matchViewOffset homeRef ref).isNone then continue
                      let savedTry ← saveState
                      try
                        let whT ← Term.exprToSyntax whProof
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
                if let some (_, alhs, arhs) := dt.eq? then
                  if (← whnfR arhs).isAppOfArity ``Except.ok 3 then
                    if let some #[aMem, aRef, aWidth, aAlign, aWr] :=
                        argumentsOf? alhs ``CIL.Safety.access 5 then
                      if (← withNewMCtxDepth (isDefEq aMem mem)) &&
                          (← getNatValue? (← whnf aAlign)) == some 1 &&
                          (← whnf aWr).isConstOf ``Bool.true then
                        if ← trySliceWrite aRef aWidth decl.toExpr then return true
              -- Finally transport earlier `ValidCall`s via `enterFrame` or `MemoryBelow`.
              if !earlierValids.isEmpty then
                let (_, enterSetups, belowEdges) ← getMemCtx
                let mut transported : Array (Expr × Expr) := #[]
                for (vDecl, vMem, outputs) in earlierValids do
                  let mut carried? : Option Expr := none
                  if env.contains `CIL.Safety.ValidCall.after_enterFrame then
                    for (caller, entered, setupProof) in enterSetups do
                      if (← withNewMCtxDepth (isDefEq caller vMem)) &&
                          (← withNewMCtxDepth (isDefEq entered mem)) then
                        try
                          carried? := some (← mkAppM `CIL.Safety.ValidCall.after_enterFrame
                            #[vDecl, setupProof])
                          break
                        catch _ => pure ()
                  if carried?.isNone && env.contains `CIL.Safety.ValidCall.after_memoryBelow then
                    if let some formedProof ← getFormedAtMem then
                      let srcNext := mkApp (mkConst ``Memory.nextIdentity) vMem
                      if let some belowProof ←
                          chainPreconditionBelow belowEdges srcNext vMem mem then
                        try
                          carried? := some (← mkAppM `CIL.Safety.ValidCall.after_memoryBelow
                            #[vDecl, belowProof, formedProof])
                        catch _ => pure ()
                  if let some carried := carried? then
                    transported := transported.push (carried, outputs)
                if ← tryValidCalls transported then return true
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
      let (formedAt, enterSetups, belowEdges) ← collectMemoryContext
      let mut formed? : Option Expr := none
      for (fMem, fProof) in formedAt do
        if ← withNewMCtxDepth (isDefEq fMem mem) then formed? := some fProof; break
      let some formedProof := formed? | return false
      let inItems ← listEntries inputsExpr
      let outItems ← listEntries outputsExpr
      let mut reads : Array (Expr × Expr × Expr × Expr) := #[]
      let mut earlierReads : Array (Expr × Expr × Expr × Expr × Expr) := #[]
      let mut writes : Array (Expr × Expr × Expr) := #[]
      let mut validCalls : Array (Expr × Array (Nat × Expr) × Array (Nat × Expr)) := #[]
      let mut earlierValidCalls : Array (Expr × Expr × Expr × Expr) := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let dt := (← instantiateMVars decl.type).consumeMData
        if let some #[vMem, vIn, vOut] := argumentsOf? dt `CIL.Safety.ValidCall 3 then
          if ← withNewMCtxDepth (isDefEq vMem mem) then
            let inEntries ← try listEntries vIn catch _ => pure #[]
            let outEntries ← try listEntries vOut catch _ => pure #[]
            validCalls := validCalls.push (decl.toExpr, inEntries, outEntries)
          else
            earlierValidCalls := earlierValidCalls.push (decl.toExpr, vMem, vIn, vOut)
        -- Only elaborate `WritableHomes.writable_at` when `outputsExpr` is nonempty.
        if !outItems.isEmpty && env.contains `CIL.Safety.WritableHomes.writable_at then
          if let some (whProof, slots) ← writableHomesAt? decl mem then
            for (slotIdx, slot) in ← listEntries slots do
              let some #[kindExpr, homeRef] :=
                argumentsOf? (← whnf slot) ``LocalSlot.bytes 2 | continue
              let savedH ← saveState
              try
                let whT ← Term.exprToSyntax whProof
                let slotEqT ← `(show _[$(quote slotIdx)]? = some _ from rfl)
                let accProof ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm
                  (← `($(mkCIdent `CIL.Safety.WritableHomes.writable_at) $whT $slotEqT)) none
                let accProof ← instantiateMVars accProof
                unless accProof.hasMVar do
                  let wExpr := mkApp (mkConst `CIL.Safety.localWidth) kindExpr
                  writes := writes.push (homeRef, wExpr, accProof)
              catch _ => savedH.restore
        -- Collect `EntryHome` / `NumericEntryHome` writable and read facts at `mem`.
        if let some #[_, eMem, kindExpr, homeRef] := argumentsOf? dt `CIL.Safety.EntryHome 4 then
          if (← withNewMCtxDepth (isDefEq eMem mem)) &&
              env.contains `CIL.Safety.EntryHome.writable then
            let accProof ← mkAppM `CIL.Safety.EntryHome.writable #[decl.toExpr]
            writes := writes.push
              (homeRef, mkApp (mkConst `CIL.Safety.localWidth) kindExpr, accProof)
        else if let some #[_, eMem, kindExpr, _, homeRef] :=
            argumentsOf? dt `CIL.Safety.NumericEntryHome 5 then
          if ← withNewMCtxDepth (isDefEq eMem mem) then
            if env.contains `CIL.Safety.NumericEntryHome.writable then
              let accProof ← mkAppM `CIL.Safety.NumericEntryHome.writable #[decl.toExpr]
              writes := writes.push
                (homeRef, mkApp (mkConst `CIL.Safety.localWidth) kindExpr, accProof)
            if env.contains `CIL.Safety.NumericEntryHome.loaded then
              let loadedProof ← mkAppM `CIL.Safety.NumericEntryHome.loaded #[decl.toExpr]
              let lType := (← instantiateMVars (← inferType loadedProof)).consumeMData
              if let some (_, _, rhs) := lType.eq? then
                if let some #[_, _, bytes] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                  reads := reads.push
                    (homeRef, mkApp (mkConst `CIL.Safety.localWidth) kindExpr, bytes, loadedProof)
        if let some (_, lhs, rhs) := dt.eq? then
          if let some #[rMem, rRef, rWidth, rAlign] := argumentsOf? lhs ``CIL.Safety.read 4 then
            if (← getNatValue? (← whnf rAlign)) == some 1 then
              if let some #[_, _, bytes] := argumentsOf? (← whnfR rhs) ``Except.ok 3 then
                if ← withNewMCtxDepth (isDefEq rMem mem) then
                  reads := reads.push (rRef, rWidth, bytes, decl.toExpr)
                else
                  earlierReads := earlierReads.push (rMem, rRef, rWidth, bytes, decl.toExpr)
          else if let some #[aMem, aRef, aWidth, aAlign, aWr] :=
              argumentsOf? lhs ``CIL.Safety.access 5 then
            if (← withNewMCtxDepth (isDefEq aMem mem)) &&
                (← getNatValue? (← whnf aAlign)) == some 1 &&
                (← whnf aWr).isConstOf ``Bool.true then
              if (← whnfR rhs).isAppOfArity ``Except.ok 3 then
                writes := writes.push (aRef, aWidth, decl.toExpr)
      -- Transport earlier `ValidCall`s across `enterFrame` or `EntryMemory`/`MemoryBelow`.
      for (vDecl, vMem, vIn, vOut) in earlierValidCalls do
        let mut carried? : Option Expr := none
        if env.contains `CIL.Safety.ValidCall.after_enterFrame then
          for (caller, entered, setupProof) in enterSetups do
            if (← withNewMCtxDepth (isDefEq caller vMem)) &&
                (← withNewMCtxDepth (isDefEq entered mem)) then
              let savedT ← saveState
              try
                carried? := some (← mkAppM `CIL.Safety.ValidCall.after_enterFrame
                  #[vDecl, setupProof])
                break
              catch _ => savedT.restore
        if carried?.isNone && env.contains `CIL.Safety.ValidCall.after_memoryBelow then
          let srcNext := mkApp (mkConst ``Memory.nextIdentity) vMem
          if let some belowProof ← chainPreconditionBelow belowEdges srcNext vMem mem then
            let savedT ← saveState
            try
              carried? := some (← mkAppM `CIL.Safety.ValidCall.after_memoryBelow
                #[vDecl, belowProof, formedProof])
            catch _ => savedT.restore
        if let some carried := carried? then
          let inEntries ← try listEntries vIn catch _ => pure #[]
          let outEntries ← try listEntries vOut catch _ => pure #[]
          validCalls := validCalls.push (carried, inEntries, outEntries)
      -- Transport earlier reads across `EntryMemory`/`MemoryBelow`.
      if env.contains `CIL.Safety.MemoryBelow.read then
        for (rMem, rRef, rWidth, bytes, rDecl) in earlierReads do
          let srcNext := mkApp (mkConst ``Memory.nextIdentity) rMem
          let some belowProof ← chainPreconditionBelow belowEdges srcNext rMem mem | continue
          let mut srcFormed? : Option Expr := none
          for (fMem, fProof) in formedAt do
            if ← withNewMCtxDepth (isDefEq fMem rMem) then srcFormed? := some fProof; break
          let some srcFormed := srcFormed? | continue
          let savedT ← saveState
          try
            let acc ← mkAppM ``CIL.Safety.read_access #[rDecl]
            let bound ← mkAppM ``Memory.WellFormed.access_bound #[srcFormed, acc]
            let eqRead ← mkAppOptM `CIL.Safety.MemoryBelow.read
              #[none, none, none, some belowProof, some rRef, some bound,
                some rWidth, some (mkNatLit 1)]
            let transported ← mkEqTrans eqRead rDecl
            reads := reads.push (rRef, rWidth, bytes, transported)
          catch _ => savedT.restore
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

open Lean Elab Tactic Meta in
/-- Apply a matching contract and expose its `CallResult` to the caller continuation. -/
def cilContractApply (methodFound instructionFound : Term) (facts : Array Term) : TacticM Unit := do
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
                    let isCheckedMemEq := match curTy.eq? with
                      | some (_, lhs, _) =>
                        let l := lhs.consumeMData
                        l.isAppOfArity ``CIL.Safety.read 4 ||
                        l.isAppOfArity ``CIL.Safety.access 5 ||
                        l.isAppOfArity ``CIL.Safety.form 2
                      | none => false
                    if hadGhostMVar && isCheckedMemEq then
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
        let remaining ← getGoals
        let preGoals ← if !remainingPre.isEmpty then pure remainingPre
          else if ← permitted.isAssigned then pure [] else pure [permitted]
        setGoals (remaining ++ preGoals ++ siblings)
        return
      catch _ => saved.restore
  throwError "No matching contract with an established precondition"

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cil_contract_step [$facts:term,*]) => do
    let prepared ← prepareStepFacts facts.getElems
    withMainContext <| evalTactic (← `(tactic|
      cil_contract_step_normalized [$[$prepared:term],*]))
  | `(tactic| cil_contract_step_normalized [$facts:term,*]) => withMainContext do
    -- The lookups read the supplied facts, so they run on the record of those facts.
    let (methodFound, instructionFound, operation) ← withNormalNodes facts.getElems <|
      cilFetchedOp ``CIL.Safety.run_next_exists some 4 facts.getElems
    let currentFacts := facts.getElems ++ (← cilOutputFacts operation)
    let facts := currentFacts
    withNormalNodes currentFacts do
    if callsCallee operation && !(← unlinkedModelSite operation instructionFound facts) then
      let saved ← saveState
      try cilContractApply methodFound instructionFound facts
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
          cilContractApply methodFound instructionFound (facts ++ extraForms)
      return
    if operation == ``CIL.Instruction.ret then
      evalTactic (← `(tactic| cil_strict cil_refine_by CIL.Safety.run_return_exists
        $methodFound $instructionFound
        (by cil_checked_step_normalized [$[$facts:term],*])
        (by cil_checked_side [$[$facts:term],*]) ?_))
      -- What is left at a return is the method's postcondition, of the memory the body left
      -- when the frame owns nothing.
      evalTactic (← `(tactic| cil_frame_exit))
      (← getMainGoal).setTag `postcondition
      return
    let advance (facts : Array Term) := do
      evalTactic (← `(tactic| (
        cil_strict cil_refine_by CIL.Safety.run_next_exists (post := _)
          $methodFound $instructionFound
          (by cil_checked_step_normalized [$[$facts:term],*]) ?_
        cil_stack_cleanup)))
    unless [``CIL.Instruction.stind, ``CIL.Instruction.stobj, ``CIL.Instruction.stfld,
        ``CIL.Instruction.initobj, ``CIL.Instruction.ldflda, ``CIL.Instruction.ldobj,
        ``CIL.Instruction.ldsflda, ``CIL.Instruction.ldarga, ``CIL.Instruction.ldloca,
        ``CIL.Instruction.call].contains operation do
      advance facts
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
      if prepared.size == facts.size then throw error
      advance prepared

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
      let pcMsg : MessageData := match ← (Meta.evalNat pcExpr).run with
        | some pc => m!"{pc}"
        | none => m!"{pcExpr}"
      let opMsg ← try
          let lookup ← mkAppM ``GetElem?.getElem? #[program, methodIdx]
          let some #[_, body] := argumentsOf? (← whnf lookup) ``Option.some 2 | pure m!""
          let code ← mkAppM ``CIL.Method.code #[body]
          let instr ← mkAppM ``GetElem?.getElem? #[code, pcExpr]
          let some #[_, op] := argumentsOf? (← whnf instr) ``Option.some 2 | pure m!""
          let opName := op.getAppFn.constName?.getD .anonymous
          let hint := if callsCallee opName then
              m!"; verify the callee's link, contract, and precondition facts are in scope"
            else m!""
          pure m!" ({op}){hint}"
        catch _ => pure m!""
      return m!"cil_contract_steps composed no call to name; stopped at pc {pcMsg}{opMsg}"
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
    withMainContext <| evalTactic (← `(tactic| (
      cil_normal_run
        cil_steps_from "cil_contract_steps took no step: the method or instruction lookup, or \
          the first step, did not close; pass the lookup hypothesis, feature facts or step facts"
          cil_contract_step_normalized [$[$prepared:term],*])))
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
      let (formedAt, _, _) ← collectMemoryContext
      let hasDirectFormed := (← getLCtx).any fun d =>
        !d.isImplementationDetail && d.type.consumeMData.isAppOfArity ``Memory.WellFormed 1
      if !hasDirectFormed then
        for (fMem, fProof) in formedAt do
          if ← withNewMCtxDepth (isDefEq fMem memory) then
            extraFacts := extraFacts.push (← Term.exprToSyntax fProof)
            break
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
          let some #[_, body] := argumentsOf? (← whnf lookup) ``Option.some 2 | pure none
          let code ← mkAppM ``CIL.Method.code #[body]
          let instr ← mkAppM ``GetElem?.getElem? #[code, pcExpr]
          let some #[_, op] := argumentsOf? (← whnf instr) ``Option.some 2 | pure none
          pure (some op)
        catch _ => pure none
      let mut hints : Array MessageData := #[]
      if let some op := op? then
        let opName := op.getAppFn.constName?.getD .anonymous
        unless callsCallee opName do
          throwError "cil_contract_call: pc {pcMsg} is `{op}`, not a call instruction"
      let (formedAt, _, _) ← collectMemoryContext
      let hasFormed ← formedAt.anyM fun (m, _) => withNewMCtxDepth (isDefEq m memory)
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
