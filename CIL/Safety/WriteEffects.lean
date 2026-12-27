import CIL.Safety.AccessSlices

/-!
# Write effects

What a successful checked `write` does and does not change: allocations are untouched,
cells outside the written interval keep their contents, initialized bytes stay
initialized, existing readable snapshots stay readable (and unchanged when disjoint), and
the written bytes read back exactly. These are the frame facts every store lemma uses.
-/

namespace CIL.Safety

/-- Write access to the whole interval is enough for a write to succeed. -/
theorem write_succeeds {m : Memory} {r : Reference} {bytes : List (BitVec 8)} {alignment : Nat}
    (ready : access m r bytes.length alignment true = .ok ()) :
    ∃ result, write m r bytes alignment = .ok result := by
  simp only [write, ready, Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact ⟨_, rfl⟩

/-- A checked write changes bytes only, never the references fields hold. -/
theorem write_slots {m result : Memory} {r : Reference} {bytes : List (BitVec 8)}
    {alignment : Nat} (h : write m r bytes alignment = .ok result) : result.slots = m.slots := by
  unfold write at h
  cases ha : access m r bytes.length alignment true <;>
    simp only [ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h; rfl
#print axioms write_slots

/-- A byte write leaves the collection table unchanged. -/
theorem write_collections {m result : Memory} {r : Reference} {bytes : List (BitVec 8)}
    {alignment : Nat} (h : write m r bytes alignment = .ok result) :
    result.collections = m.collections := by
  unfold write at h
  cases ha : access m r bytes.length alignment true <;>
    simp only [ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h
    rfl
#print axioms write_collections

/-- A checked write records exactly its write view and allocates nothing. -/
theorem write_views_nextIdentity {memory result : Memory} {reference : Reference}
    {bytes : List (BitVec 8)} {alignment : Nat}
    (written : write memory reference bytes alignment = .ok result) :
    result.views = writeViews memory reference bytes.length ∧
      result.nextIdentity = memory.nextIdentity := by
  unfold write at written
  cases ready : access memory reference bytes.length alignment true <;>
    simp only [ready, Bind.bind, Except.bind, Pure.pure, Except.pure] at written
  · cases written
  · cases written; exact ⟨rfl, rfl⟩

/-- A checked write allocates nothing, so the identity watermark is unchanged. -/
theorem write_nextIdentity {memory result : Memory} {reference : Reference}
    {bytes : List (BitVec 8)} {alignment : Nat}
    (written : write memory reference bytes alignment = .ok result) :
    result.nextIdentity = memory.nextIdentity :=
  (write_views_nextIdentity written).2

/-- A successful write sets each covered cell to its input byte and preserves every other cell. -/
theorem write_cells_eq {memory result : Memory} {reference : Reference}
    {bytes : List (BitVec 8)} {alignment : Nat}
    (written : write memory reference bytes alignment = .ok result) (id offset : Nat) :
    result.cells id offset =
      (if id = reference.allocation ∧ reference.offset ≤ offset then
        match bytes[offset - reference.offset]? with
        | some bits => ⟨bits, true⟩
        | none => memory.cells id offset
      else memory.cells id offset) := by
  unfold write at written
  cases allowed : access memory reference bytes.length alignment true <;>
    simp only [allowed, Bind.bind, Except.bind, Pure.pure, Except.pure] at written
  next => cases written
  next =>
    cases written
    by_cases inside : id = reference.allocation ∧ reference.offset ≤ offset
    · cases found : bytes[offset - reference.offset]? <;> simp [inside, initializedCellAt_eq, found]
    · simp [inside]
#print axioms write_cells_eq

/-- A write leaves every cell outside its interval unchanged. -/
theorem write_outside (m result : Memory) (r : Reference) (bytes : List (BitVec 8))
    (alignment id offset : Nat) (h : write m r bytes alignment = .ok result)
    (outside : id ≠ r.allocation ∨ offset < r.offset ∨ r.offset + bytes.length ≤ offset) :
    result.cells id offset = m.cells id offset := by
  rw [write_cells_eq h]
  rcases outside with different | before | after
  · simp [different]
  · simp [show ¬ r.offset ≤ offset by omega]
  · have bound : bytes.length ≤ offset - r.offset := by omega
    simp [List.getElem?_eq_none_iff.mpr bound]

theorem write_preserves_initialization (m result : Memory) (r : Reference)
    (bytes : List (BitVec 8))
    (alignment id offset : Nat) (h : write m r bytes alignment = .ok result)
    (initialized : (m.cells id offset).initialized = true) :
    (result.cells id offset).initialized = true := by
  by_cases inside : id = r.allocation ∧ r.offset ≤ offset ∧ offset < r.offset + bytes.length
  · obtain ⟨rfl, start, finish⟩ := inside
    have index : offset - r.offset < bytes.length := by omega
    have written := write_initializes _ _ _ _ _ _ h index
    have same : r.offset + (offset - r.offset) = offset := by omega
    rw [same] at written
    rw [written]
  · have outside : id ≠ r.allocation ∨ offset < r.offset ∨ r.offset + bytes.length ≤ offset := by
      omega
    rw [write_outside _ _ _ _ _ _ _ h outside]
    exact initialized

/-- A write keeps the requirements of any access satisfied, overlapping it or not. -/
theorem AccessRequirements.after_write {m result : Memory} {r q : Reference}
    {bytes : List (BitVec 8)} {writeAlignment width alignment : Nat} {writing : Bool}
    {allocation : Allocation}
    (ready : AccessRequirements m q width alignment writing allocation)
    (h : write m r bytes writeAlignment = .ok result) :
    AccessRequirements result q width alignment writing allocation := by
  refine ⟨?_, ready.live, ready.position, ready.layout, ready.extent, ready.aligned, ready.mutable,
    ?_⟩
  · rw [write_allocations _ _ _ _ _ h]
    exact ready.present
  · intro i bound
    cases writing
    · rw [write_read_permission _ _ _ _ _ _ h, ready.permission i bound]
      simp
    · rw [write_preserves_write_permission _ _ _ _ _ _ h]
      exact ready.permission i bound

/-- A range readable before a write is still readable after it. -/
theorem write_preserves_readability {m result : Memory} {r q : Reference}
    {bytes old : List (BitVec 8)} {writeAlignment width alignment : Nat}
    (h : write m r bytes writeAlignment = .ok result)
    (readable : read m q width alignment = .ok old) :
    ∃ current, read result q width alignment = .ok current := by
  have accessOK : access m q width alignment false = .ok () := by
    unfold read at readable
    cases ha : access m q width alignment false with
    | error fault => simp [ha, Bind.bind, Except.bind] at readable
    | ok value => cases value; rfl
  obtain ⟨allocation, ready⟩ := access_requirements accessOK
  refine ⟨_, read_snapshot (ready.after_write h) ?_⟩
  intro i bound
  exact write_preserves_initialization _ _ _ _ _ _ _ h
    (read_requires_initialization _ _ _ _ _ readable i (List.mem_range.mpr bound))

/-- A disjoint write retains the exact readable snapshot, including when both
    intervals belong to the same allocation. -/
theorem write_preserves_disjoint_read {m result : Memory} {r q : Reference}
    {bytes old : List (BitVec 8)} {writeAlignment width alignment : Nat}
    (h : write m r bytes writeAlignment = .ok result)
    (readable : read m q width alignment = .ok old)
    (disjoint : q.allocation ≠ r.allocation ∨
      q.offset + width ≤ r.offset ∨ r.offset + bytes.length ≤ q.offset) :
    read result q width alignment = .ok old := by
  obtain ⟨current, reading⟩ := write_preserves_readability h readable
  have same : current = old := by
    rw [read_result_snapshot reading, read_result_snapshot readable]
    apply List.map_congr_left
    intro i member
    have bound := List.mem_range.mp member
    have outside : q.allocation ≠ r.allocation ∨ q.offset + i < r.offset ∨
        r.offset + bytes.length ≤ q.offset + i := by
      rcases disjoint with different | before | after
      · exact Or.inl different
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    rw [write_outside _ _ _ _ _ q.allocation (q.offset + i) h outside]
  simpa only [same] using reading

/-- The written bytes read back exactly. -/
theorem write_readback (m result : Memory) (r : Reference) (bytes : List (BitVec 8))
    (alignment : Nat) (h : write m r bytes alignment = .ok result) :
    read result r bytes.length alignment = .ok bytes := by
  have accessOK : access m r bytes.length alignment true = .ok () := by
    unfold write at h
    cases ha : access m r bytes.length alignment true with
    | error fault => simp [ha, Bind.bind, Except.bind] at h
    | ok value => cases value; rfl
  obtain ⟨allocation, ready⟩ := access_requirements accessOK
  have canRead : AccessRequirements result r bytes.length alignment false allocation := by
    refine ⟨?_, ready.live, ready.position, ready.layout, ready.extent, ready.aligned, by simp, ?_⟩
    · rw [write_allocations _ _ _ _ _ h]
      exact ready.present
    · intro i bound
      rw [write_read_permission _ _ _ _ _ _ h]
      simp [show r.offset ≤ r.offset + i by omega,
        show r.offset + i < r.offset + bytes.length by omega]
  have snapshot := read_snapshot canRead (fun i bound => by
    rw [write_initializes _ _ _ _ _ _ h bound])
  have same :
      (List.range bytes.length).map (fun i => (result.cells r.allocation (r.offset + i)).bits) =
        bytes := by
    apply List.ext_getElem
    · simp
    · intro i left right
      simp only [List.getElem_map, List.getElem_range]
      rw [write_initializes _ _ _ _ _ _ h right]
  rw [same] at snapshot
  exact snapshot

/-- The written bytes read back at an explicit width equal to `bytes.length`. -/
theorem write_readback_of_len {m result : Memory} {r : Reference} {bytes : List (BitVec 8)}
    {width alignment : Nat} (h : write m r bytes alignment = .ok result)
    (sized : bytes.length = width) :
    read result r width alignment = .ok bytes := by
  simpa only [sized] using write_readback m result r bytes alignment h

#print axioms write_readback_of_len

/-- A successful checked read of `width` bytes returns a list of length `width`. -/
theorem read_length {m : Memory} {r : Reference} {width alignment : Nat} {bytes : List (BitVec 8)}
    (h : read m r width alignment = .ok bytes) : bytes.length = width := by
  simpa using congrArg List.length (read_result_snapshot h)

#print axioms read_length

/-- A successful checked write preserves access to any previously accessible interval. -/
theorem write_preserves_access {m result : Memory} {r q : Reference}
    {bytes : List (BitVec 8)} {writeAlignment width alignment : Nat} {writing : Bool}
    (h : write m r bytes writeAlignment = .ok result)
    (ready : access m q width alignment writing = .ok ()) :
    access result q width alignment writing = .ok () := by
  obtain ⟨_, req⟩ := access_requirements ready
  exact (req.after_write h).access

/-- A successful checked write preserves reference formation for every formed reference. -/
theorem write_preserves_form {m result : Memory} {r q : Reference}
    {bytes : List (BitVec 8)} {writeAlignment : Nat}
    (h : write m r bytes writeAlignment = .ok result)
    (valid : form m q = .ok q) :
    form result q = .ok q := by
  unfold CIL.Safety.form liveAllocation at valid ⊢
  rw [write_allocations _ _ _ _ _ h]
  exact valid

#print axioms write_preserves_form

/-- Writing the upper slice at `base.offset + left` preserves the lower `left` bytes and
    composes into a full `left + right` read at `base` in well-formed memory. -/
theorem read_after_high_write {mBefore mAfter : Memory} {base : Reference}
    {left right : Nat} {first second : List (BitVec 8)}
    (wellFormed : mAfter.WellFormed)
    (low : read mBefore base left 1 = .ok first)
    (wHigh : write mBefore { base with offset := base.offset + left } second 1 = .ok mAfter)
    (highLen : second.length = right) :
    read mAfter base left 1 = .ok first ∧
      read mAfter base (left + right) 1 = .ok (first ++ second) := by
  have lowKept : read mAfter base left 1 = .ok first :=
    write_preserves_disjoint_read wHigh low (Or.inr (Or.inl (Nat.le_refl _)))
  have highRead : read mAfter { base with offset := base.offset + left } right 1 = .ok second := by
    simpa only [highLen] using write_readback _ _ _ _ _ wHigh
  exact ⟨lowKept, read_append_of_wellFormed wellFormed lowKept highRead⟩

/-- Writing the lower `left` bytes at `base` followed by the upper `right` bytes at
    `base.offset + left` yields both the lower read and the combined `left + right` read. -/
theorem read_after_two_writes {m0 m1 m2 : Memory} {base : Reference}
    {left right : Nat} {first second : List (BitVec 8)}
    (wellFormed : m2.WellFormed)
    (wLow : write m0 base first 1 = .ok m1) (lowLen : first.length = left)
    (wHigh : write m1 { base with offset := base.offset + left } second 1 = .ok m2)
    (highLen : second.length = right) :
    read m2 base left 1 = .ok first ∧
      read m2 base (left + right) 1 = .ok (first ++ second) := by
  have lowRead : read m1 base left 1 = .ok first := by
    simpa only [lowLen] using write_readback _ _ _ _ _ wLow
  exact read_after_high_write wellFormed lowRead wHigh highLen

#print axioms write_views_nextIdentity
#print axioms write_nextIdentity
#print axioms write_outside
#print axioms write_preserves_initialization
#print axioms AccessRequirements.after_write
#print axioms write_preserves_access
#print axioms write_preserves_readability
#print axioms write_readback
#print axioms write_preserves_disjoint_read
#print axioms read_after_high_write
#print axioms read_after_two_writes

end CIL.Safety
