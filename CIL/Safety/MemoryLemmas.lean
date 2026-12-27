import CIL.Safety.ViewReuse

/-!
# Memory lemmas

Basic facts about the checked memory operations of `CIL/Safety/Memory.lean`: formation and
pointer arithmetic keep the allocation identity, successful accesses stay within a live
allocation, allocation hands out a fresh identity, writes initialize their bytes and grant
read-back authority, reads require initialized bytes, and well-formedness is preserved.
-/

namespace CIL.Safety

theorem allocation_valid_iff (a : Allocation) : a.valid = true ↔ a.WellFormed := by
  simp [Allocation.valid, Allocation.WellFormed, and_assoc]

theorem liveAllocation_ok (m : Memory) (id : AllocationId) (a : Allocation)
    (h : liveAllocation m id = .ok a) : m.allocations id = some a ∧ a.live = true := by
  unfold liveAllocation at h
  cases ha : m.allocations id <;> simp only [ha] at h
  · cases h
  · split at h
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
      cases h
      exact ⟨rfl, by assumption⟩
    · cases h

theorem form_preserves_provenance (m : Memory) (r result : Reference)
    (h : form m r = .ok result) : result = r := by
  simp only [form] at h
  cases ha : liveAllocation m r.allocation <;> simp [ha, Bind.bind, Except.bind, Pure.pure] at h
  split at h <;> simp_all [Except.pure]

theorem add_preserves_provenance (m : Memory) (r result : Reference) (size : Nat)
    (offset : BitVec 64)
    (h : add m r size offset = .ok result) : result.allocation = r.allocation := by
  simp only [add] at h
  cases ha : form m r <;> simp only [ha, Bind.bind, Except.bind] at h
  · cases h
  have he := form_preserves_provenance _ _ _ h
  subst result
  rfl

theorem formed_reference_live (m : Memory) (r result : Reference)
    (h : form m r = .ok result) :
    ∃ a, m.allocations r.allocation = some a ∧ a.live = true ∧
      validPosition a r.offset = true := by
  unfold form at h
  cases ha : liveAllocation m r.allocation <;>
    simp only [ha, Bind.bind, Except.bind] at h
  · cases h
  · split at h
    · exact ⟨_, (liveAllocation_ok _ _ _ ha).1, (liveAllocation_ok _ _ _ ha).2,
        by assumption⟩
    · cases h

theorem access_within_allocation (m : Memory) (r : Reference) (width alignment : Nat)
    (writing : Bool) (h : access m r width alignment writing = .ok ()) :
    ∃ a, m.allocations r.allocation = some a ∧ a.live = true ∧
      r.offset + width ≤ a.layout.size := by
  unfold access at h
  cases hf : form m r <;> simp only [hf, Bind.bind, Except.bind] at h
  · cases h
  · cases ha : liveAllocation m r.allocation <;> simp only [ha] at h
    · cases h
    · split at h
      · simp at h
      · simp only [Pure.pure, Except.pure] at h
        split at h
        · exact ⟨_, (liveAllocation_ok _ _ _ ha).1, (liveAllocation_ok _ _ _ ha).2,
            by assumption⟩
        · simp at h

/-- Allocation returns the next identity and advances the counter, so identities are
    never reused. -/
theorem allocation_identity_fresh (m : Memory) (a : Allocation) (id : AllocationId)
    (result : Memory) (h : allocate m a = .ok (id, result)) :
    id = m.nextIdentity ∧ result.nextIdentity = m.nextIdentity + 1 := by
  simp only [allocate] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl⟩

theorem allocation_lookup (m : Memory) (a : Allocation) (id : AllocationId) (result : Memory)
    (h : allocate m a = .ok (id, result)) : result.allocations id = some a := by
  simp only [allocate] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      simp

theorem write_initializes (m result : Memory) (r : Reference) (bytes : List (BitVec 8))
    (alignment i : Nat) (h : write m r bytes alignment = .ok result)
    (hi : i < bytes.length) :
    result.cells r.allocation (r.offset + i) = { bits := bytes[i], initialized := true } := by
  simp only [write] at h
  cases ha : access m r bytes.length alignment true <;>
    simp only [ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h
    simp [initializedCellAt_eq, hi]

theorem write_preserves_write_permission (m result : Memory) (r q : Reference)
    (bytes : List (BitVec 8)) (alignment : Nat)
    (h : write m r bytes alignment = .ok result) :
    permitted result true q = permitted m true q := by
  simp only [write] at h
  cases ha : access m r bytes.length alignment true <;>
    simp only [ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h
    change permitted { m with views := writeViews m r bytes.length } true q = _
    rw [writeViews_permitted]
    simp [permitted]

/-- After a write, a byte is readable exactly when it was written or was readable before. -/
theorem write_read_permission (m result : Memory) (r q : Reference)
    (bytes : List (BitVec 8)) (alignment : Nat)
    (h : write m r bytes alignment = .ok result) :
    permitted result false q =
      (decide (q.allocation = r.allocation ∧ r.offset ≤ q.offset ∧
        q.offset < r.offset + bytes.length) || permitted m false q) := by
  simp only [write] at h
  cases ha : access m r bytes.length alignment true <;>
    simp only [ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h
    change permitted { m with views := writeViews m r bytes.length } false q = _
    rw [writeViews_permitted]
    simp [permitted, viewContains, eq_comm]

theorem write_preserves_wellFormed (m result : Memory) (r : Reference)
    (bytes : List (BitVec 8)) (alignment : Nat) (hm : m.WellFormed)
    (h : write m r bytes alignment = .ok result) : result.WellFormed := by
  simp only [write] at h
  cases ha : access m r bytes.length alignment true <;>
    simp only [ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h
    refine { allocations := hm.allocations, views := ?_, slots := hm.slots, pools := hm.pools
             collections := hm.collections, frameLabels := hm.frameLabels }
    intro view hv
    have included :
        view ∈ ⟨r.allocation, r.offset, bytes.length, true, false⟩ :: m.views := by
      change view ∈ writeViews m r bytes.length at hv
      unfold writeViews at hv
      split at hv
      · exact List.mem_cons_of_mem _ hv
      · exact hv
    simp only [List.mem_cons] at included
    rcases included with rfl | hv
    · obtain ⟨a, allocation, _, bounds⟩ := access_within_allocation _ _ _ _ _ ha
      exact ⟨a, allocation, bounds⟩
    · exact hm.views view hv

/-- Storing null or a reference to an issued identity into a field keeps memory well formed. -/
theorem setSlot_preserves_wellFormed {m : Memory} {field : Reference} {value : ManagedReference}
    (hm : m.WellFormed)
    (issued : ∀ reference, value = .address reference →
      reference.allocation < m.nextIdentity) :
    (setSlot m field value).WellFormed where
  allocations := hm.allocations
  views := hm.views
  pools := hm.pools
  collections := hm.collections
  frameLabels := hm.frameLabels
  slots id offset reference held := by
    simp only [setSlot] at held
    split at held
    · split at held
      · exact issued _ held
      · exact hm.slots _ _ _ held
    · exact hm.slots _ _ _ held
#print axioms setSlot_preserves_wellFormed

/-- An allocation has a frame label exactly when it is a frame allocation with that label. -/
theorem Memory.frameLabel_eq_some {memory : Memory} {identity label : Nat} :
    memory.frameLabel identity = some label ↔
      ∃ allocation, memory.allocations identity = some allocation ∧
        allocation.kind = .frame label := by
  unfold Memory.frameLabel
  cases memory.allocations identity with
  | none => simp
  | some allocation => cases kind : allocation.kind <;> simp [kind]
#print axioms Memory.frameLabel_eq_some

/-- Memory holding no frame allocation bounds its frame labels vacuously. -/
theorem Memory.FrameLabelsBounded.of_unlabeled {memory : Memory}
    (unlabeled : ∀ identity allocation, memory.allocations identity = some allocation →
      ∀ label, allocation.kind ≠ .frame label) : memory.FrameLabelsBounded := by
  intro identity label found
  obtain ⟨allocation, present, kind⟩ := Memory.frameLabel_eq_some.mp found
  exact absurd kind (unlabeled identity allocation present label)
#print axioms Memory.FrameLabelsBounded.of_unlabeled

/-- Expiring an allocation keeps every frame label. -/
@[simp] theorem Memory.frameLabel_expire (memory : Memory) (identity other : AllocationId) :
    (expire memory identity).frameLabel other = memory.frameLabel other := by
  unfold Memory.frameLabel expire
  dsimp only
  by_cases same : other = identity
  · simp only [same, ite_true]
    cases memory.allocations identity <;> rfl
  · simp only [same, ite_false]
#print axioms Memory.frameLabel_expire

/-- Allocation keeps frame labels issued when a new frame allocation names an activation at
    most the identity it receives. -/
theorem allocate_frameLabelsBounded {memory result : Memory} {allocation : Allocation}
    {identity : AllocationId} (bounded : memory.FrameLabelsBounded)
    (issued : ∀ label, allocation.kind = .frame label → label ≤ memory.nextIdentity)
    (allocated : allocate memory allocation = .ok (identity, result)) :
    result.FrameLabelsBounded := by
  simp only [allocate] at allocated
  split at allocated
  · cases allocated
  · split at allocated
    · cases allocated
    · cases allocated
      intro other label found
      obtain ⟨found, present, kind⟩ := Memory.frameLabel_eq_some.mp found
      by_cases fresh : other = memory.nextIdentity
      · simp only [fresh, ite_true, Option.some.injEq] at present
        subst present
        exact Nat.lt_succ_of_le (issued label kind)
      · simp only [fresh, ite_false] at present
        exact Nat.lt_succ_of_lt
          (bounded other label (Memory.frameLabel_eq_some.mpr ⟨_, present, kind⟩))
#print axioms allocate_frameLabelsBounded

/-- A change that keeps every allocation's frame label and does not lower the counter keeps
    frame labels issued. -/
theorem Memory.FrameLabelsBounded.mono {source target : Memory}
    (bounded : source.FrameLabelsBounded)
    (labels : ∀ identity, target.frameLabel identity = source.frameLabel identity)
    (grown : source.nextIdentity ≤ target.nextIdentity) : target.FrameLabelsBounded :=
  fun identity label found =>
    Nat.lt_of_lt_of_le (bounded identity label ((labels identity).symm.trans found)) grown
#print axioms Memory.FrameLabelsBounded.mono

theorem expire_preserves_wellFormed (m : Memory) (id : AllocationId)
    (hm : m.WellFormed) : (expire m id).WellFormed := by
  constructor
  case allocations =>
    intro other a ha
    by_cases he : other = id
    · have mapped : (m.allocations other).map (fun a => { a with live := false }) = some a := by
        simpa only [expire, ite_eq_left he] using ha
      cases ho : m.allocations other
      · simp [ho] at mapped
      · rename_i old
        have original := hm.allocations other old ho
        simp only [ho, Option.map_some, Option.some.injEq] at mapped
        cases mapped
        exact original
    · simp only [expire, he, ite_false] at ha
      exact hm.allocations _ _ ha
  case views =>
    intro view hv
    obtain ⟨a, ha, bounds⟩ := hm.views view hv
    by_cases he : view.allocation = id
    · refine ⟨{ a with live := false }, ?_, bounds⟩
      change (if view.allocation = id then _ else _) = _
      simp only [ite_eq_left he, ha, Option.map_some]
    · exact ⟨a, by simp [expire, he, ha], bounds⟩
  case slots => exact hm.slots
  case pools => exact hm.pools
  case collections => exact hm.collections
  case frameLabels => exact hm.frameLabels.mono (Memory.frameLabel_expire m id) (Nat.le_refl _)

/-- Allocation keeps memory well formed; a frame allocation needs an issued activation label,
    which the default closes for every other kind. -/
theorem allocate_preserves_wellFormed (m result : Memory) (a : Allocation)
    (id : AllocationId) (hm : m.WellFormed) (h : allocate m a = .ok (id, result))
    (issued : ∀ label, a.kind = .frame label → label ≤ m.nextIdentity := by
      intro _ kind; cases kind) :
    result.WellFormed := by
  have labels := allocate_frameLabelsBounded hm.frameLabels issued h
  simp only [allocate] at h
  split at h
  · cases h
  · rename_i valid
    have hav : a.WellFormed := allocation_valid_iff a |>.mp (by simpa using valid)
    split at h
    · cases h
    · cases h
      constructor
      case allocations =>
        intro other allocation ha
        by_cases he : other = m.nextIdentity
        · simp only [he, ite_true, Option.some.injEq] at ha
          cases ha
          exact ⟨he ▸ Nat.lt_succ_self _, hav⟩
        · simp only [he, ite_false] at ha
          obtain ⟨bound, wf⟩ := hm.allocations other allocation ha
          exact ⟨Nat.lt_trans bound (Nat.lt_succ_self _), wf⟩
      case views =>
        intro view hv
        obtain ⟨allocation, ha, bounds⟩ := hm.views view hv
        have ne : view.allocation ≠ m.nextIdentity := by
          have bound := (hm.allocations view.allocation allocation ha).1
          exact Nat.ne_of_lt bound
        exact ⟨allocation, by simpa only [ne, ite_false] using ha, bounds⟩
      case slots =>
        intro other offset reference held
        by_cases he : other = m.nextIdentity
        · simp only [he, ite_true] at held
          cases held
        · simp only [he, ite_false] at held
          exact Nat.lt_succ_of_lt (hm.slots other offset reference held)
      case pools => exact hm.pools.mono (Nat.le_succ _)
      case collections =>
        exact fun id state held => Nat.lt_succ_of_lt (hm.collections id state held)
      case frameLabels => exact labels

/-- Allocation leaves the references held by existing allocations unchanged. -/
theorem allocate_preserves_slots (m result : Memory) (a : Allocation) (id : AllocationId)
    (h : allocate m a = .ok (id, result)) (identity : AllocationId)
    (old : identity < m.nextIdentity) (offset : Nat) :
    result.slots identity offset = m.slots identity offset := by
  simp only [allocate] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      simp [Nat.ne_of_lt old]
#print axioms allocate_preserves_slots

theorem read_requires_initialization (m : Memory) (r : Reference) (width alignment : Nat)
    (bytes : List (BitVec 8)) (h : read m r width alignment = .ok bytes) :
    ∀ i ∈ List.range width, (m.cells r.allocation (r.offset + i)).initialized = true := by
  simp only [read] at h
  cases ha : access m r width alignment false <;>
    simp only [ha, Bind.bind, Except.bind] at h
  · cases h
  · split at h
    · rename_i hall
      simpa using hall
    · cases h

end CIL.Safety
