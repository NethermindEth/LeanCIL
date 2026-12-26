import CIL.Safety.FrameProgress
import CIL.Safety.FrameMemoryBelow
import CIL.Safety.AccessBelow

/-!
# Frames with unmodeled locals

Entering a method whose locals are all numeric and `.unmodeled` (no known initial bytes)
succeeds and gives each local a fresh, writable private home, allocated in increasing
order above the caller's memory. `CompleteWritableHomes` records every declared home's storage
without claiming initialized bytes. Its `writable` projection supports snapshot preservation
through the general `WritableHomes` interface, which also permits skipped non-byte slots.
-/

namespace CIL.Safety

/-- Typed writable storage, with no assertion that its bytes are initialized: each byte home of
    `slots` lies at or above `lower` and above every earlier home, and is writable at its kind's
    width. A slot without a byte home holds no storage and is skipped. -/
inductive WritableHomes (memory : Memory) :
    Nat → List CIL.LocalKind → List LocalSlot → Prop where
  | nil (lower : Nat) : WritableHomes memory lower [] []
  | cons {lower kinds slots} (reference : Reference) (kind : CIL.LocalKind)
      (fresh : lower ≤ reference.allocation)
      (writable : access memory reference (localWidth kind) 1 true = .ok ())
      (tail : WritableHomes memory (reference.allocation + 1) kinds slots) :
      WritableHomes memory lower (kind :: kinds) (.bytes kind reference :: slots)
  | skip {lower kinds slots} {kind : CIL.LocalKind} {slot : LocalSlot}
      (notHome : ∀ stored reference, slot ≠ .bytes stored reference)
      (tail : WritableHomes memory lower kinds slots) :
      WritableHomes memory lower (kind :: kinds) (slot :: slots)

/-- Every declared local has a typed writable byte home. Unlike `WritableHomes`, this
    excludes skipped root, span and opaque slots, without assuming initialized contents. -/
structure CompleteWritableHomes (memory : Memory) (lower : Nat)
    (kinds : List CIL.LocalKind) (slots : List LocalSlot) : Prop where
  writable : WritableHomes memory lower kinds slots
  complete : ∀ (index : Nat) (kind : CIL.LocalKind), kinds[index]? = some kind →
    ∃ reference : Reference, slots[index]? = some (LocalSlot.bytes kind reference)

/-- An empty local layout has no missing byte homes. -/
theorem CompleteWritableHomes.nil (memory : Memory) (lower : Nat) :
    CompleteWritableHomes memory lower [] [] :=
  ⟨.nil lower, by simp⟩

/-- Prepending a fresh writable byte home preserves complete local storage. -/
theorem CompleteWritableHomes.cons {memory : Memory} {lower kinds slots}
    (reference : Reference) (kind : CIL.LocalKind) (fresh : lower ≤ reference.allocation)
    (writable : access memory reference (localWidth kind) 1 true = .ok ())
    (tail : CompleteWritableHomes memory (reference.allocation + 1) kinds slots) :
    CompleteWritableHomes memory lower (kind :: kinds) (.bytes kind reference :: slots) := by
  refine ⟨.cons reference kind fresh writable tail.writable, ?_⟩
  intro index selected specified
  cases index with
  | zero =>
    have same : kind = selected := by simpa using specified
    subst selected
    exact ⟨reference, rfl⟩
  | succ index =>
    exact tail.complete index selected (by simpa using specified)

/-- Homes above a bound lie above any lower one. -/
theorem WritableHomes.weaken {memory : Memory} {lower upper : Nat} {kinds slots}
    (homes : WritableHomes memory upper kinds slots) (bound : lower ≤ upper) :
    WritableHomes memory lower kinds slots := by
  induction homes generalizing lower with
  | nil => exact .nil lower
  | cons reference kind fresh writable tail =>
    exact .cons reference kind (Nat.le_trans bound fresh) writable tail
  | skip notHome _ ih => exact .skip notHome (ih bound)

/-- Complete local storage remains complete when its freshness bound is lowered. -/
theorem CompleteWritableHomes.weaken {memory : Memory} {lower upper : Nat} {kinds slots}
    (homes : CompleteWritableHomes memory upper kinds slots) (bound : lower ≤ upper) :
    CompleteWritableHomes memory lower kinds slots :=
  ⟨homes.writable.weaken bound, homes.complete⟩

/-- Making one numeric `.unmodeled` local allocates a single writable home. -/
theorem make_unknown_local (memory : Memory) (activation : Nat) (kind : CIL.LocalKind)
    (wellFormed : memory.WellFormed) (numeric : kind ≠ .reference)
    (notSpan : ∀ width writable, kind ≠ .span width writable)
    (notArray : ∀ element, kind ≠ .array element)
    (notPointer : ∀ signature, kind ≠ .methodPointer signature)
    (notTable : ∀ signature, kind ≠ .methodTable signature) (notObject : kind ≠ .object)
    (notStruct : ∀ size spans, kind ≠ .structWithSpans size spans) :
    ∃ reference result,
      makeLocal activation kind .unmodeled memory =
        .ok (.bytes kind reference, [reference.allocation], result) ∧
      access result reference (localWidth kind) 1 true = .ok () := by
  obtain ⟨reference, result, home⟩ :=
    allocateHome_succeeds memory activation (localWidth kind) wellFormed
      (localWidth_bounded kind) (localAlignment_pos kind)
  refine ⟨reference, result, ?_, (allocateHome_write_access _ _ _ _ _ home).access⟩
  cases kind <;> simp_all [makeLocal, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem make_unknown_locals (memory : Memory) (activation : Nat) (kinds : List CIL.LocalKind)
    (wellFormed : memory.WellFormed) (numeric : ∀ kind ∈ kinds, kind ≠ .reference)
    (notSpan : ∀ kind ∈ kinds, ∀ width writable, kind ≠ .span width writable)
    (notArray : ∀ kind ∈ kinds, ∀ element, kind ≠ .array element)
    (notPointer : ∀ kind ∈ kinds, ∀ signature, kind ≠ .methodPointer signature)
    (notTable : ∀ kind ∈ kinds, ∀ signature, kind ≠ .methodTable signature)
    (notObject : ∀ kind ∈ kinds, kind ≠ .object)
    (notStruct : ∀ kind ∈ kinds, ∀ size spans, kind ≠ .structWithSpans size spans)
    (issued : activation ≤ memory.nextIdentity := by cil_activation_issued) :
    ∃ slots owned result,
      makeLocals activation kinds (kinds.map fun _ => .unmodeled) memory =
        .ok (slots, owned, result) ∧
      CompleteWritableHomes result memory.nextIdentity kinds slots := by
  induction kinds generalizing memory with
  | nil => exact ⟨[], [], memory, rfl, .nil _ _⟩
  | cons kind kinds ih =>
    obtain ⟨reference, middle, made, writable⟩ :=
      make_unknown_local memory activation kind wellFormed (numeric kind (by simp))
        (notSpan kind (by simp)) (notArray kind (by simp))
        (notPointer kind (by simp)) (notTable kind (by simp)) (notObject kind (by simp))
        (notStruct kind (by simp))
    have middleWF := makeLocal_preserves_wellFormed _ _ _ _ _ _ _ wellFormed made issued
    obtain ⟨slots, owned, result, rest, homes⟩ :=
      ih middle middleWF (fun k member => numeric k (by simp [member]))
        (fun k member => notSpan k (by simp [member]))
        (fun k member => notArray k (by simp [member]))
        (fun k member => notPointer k (by simp [member]))
        (fun k member => notTable k (by simp [member]))
        (fun k member => notObject k (by simp [member]))
        (fun k member => notStruct k (by simp [member]))
        (Nat.le_trans issued (makeLocal_fresh _ _ _ _ _ _ _ made).1.next)
    have fresh := (makeLocal_fresh _ _ _ _ _ _ _ made).2 reference.allocation (by simp)
    have retained := makeLocals_preserves_caller_memory _ _ _ _ _ _ _ rest
    refine ⟨.bytes kind reference :: slots, reference.allocation :: owned, result, ?_, ?_⟩
    · simp only [List.map_cons, makeLocals, made, Bind.bind, Except.bind, rest,
        Pure.pure, Except.pure, List.singleton_append]
    · exact .cons reference kind fresh.1
        ((retained.access reference fresh.2 (localWidth kind) 1 true).trans writable)
        (homes.weaken (Nat.succ_le_of_lt fresh.2))

/-- The slot of each local with a byte home is a writable home of its declared kind above
    `lower`. -/
theorem WritableHomes.home_at {memory : Memory} {lower : Nat} {kinds slots}
    (homes : WritableHomes memory lower kinds slots) (index : Nat) (kind : CIL.LocalKind)
    (specified : kinds[index]? = some kind)
    (hasHome : ∃ stored reference, slots[index]? = some (.bytes stored reference)) :
    ∃ reference, slots[index]? = some (.bytes kind reference) ∧ lower ≤ reference.allocation ∧
      access memory reference (localWidth kind) 1 true = .ok () := by
  induction homes generalizing index kind with
  | nil => simp at specified
  | cons reference initial fresh writable tail ih =>
    cases index with
    | zero =>
      have same : initial = kind := by simpa using specified
      subst kind
      exact ⟨reference, rfl, fresh, writable⟩
    | succ index =>
      obtain ⟨r, slot, bound, accessOK⟩ :=
        ih index kind (by simpa using specified) (by simpa using hasHome)
      exact ⟨r, by simpa using slot,
        Nat.le_trans fresh (Nat.le_trans (Nat.le_succ _) bound), accessOK⟩
  | skip notHome tail ih =>
    cases index with
    | zero =>
      obtain ⟨stored, reference, slot⟩ := hasHome
      exact absurd (by simpa using slot) (notHome stored reference)
    | succ index => simpa using ih index kind (by simpa using specified) (by simpa using hasHome)

/-- Every declared local in complete storage has a writable byte home of its own kind. -/
theorem CompleteWritableHomes.home_at {memory : Memory} {lower : Nat} {kinds slots}
    (homes : CompleteWritableHomes memory lower kinds slots) (index : Nat)
    (kind : CIL.LocalKind) (specified : kinds[index]? = some kind) :
    ∃ reference, slots[index]? = some (.bytes kind reference) ∧ lower ≤ reference.allocation ∧
      access memory reference (localWidth kind) 1 true = .ok () := by
  obtain ⟨reference, slot⟩ := homes.complete index kind specified
  exact homes.writable.home_at index kind specified ⟨kind, reference, slot⟩

/-- Entering a method with only numeric `.unmodeled` locals and no
    parameter homes or opaque vector locals succeeds, keeps the caller's memory below
    `nextIdentity` and gives writable homes for every local. -/
theorem unknown_frame_setup (body : CIL.Method)
    (initializers : body.locals = body.localKinds.map fun _ => .unmodeled)
    (numeric : ∀ kind ∈ body.localKinds, kind ≠ .reference)
    (notSpan : ∀ kind ∈ body.localKinds, ∀ width writable, kind ≠ .span width writable)
    (notArray : ∀ kind ∈ body.localKinds, ∀ element, kind ≠ .array element)
    (notPointer : ∀ kind ∈ body.localKinds, ∀ signature, kind ≠ .methodPointer signature)
    (notTable : ∀ kind ∈ body.localKinds, ∀ signature, kind ≠ .methodTable signature)
    (notObject : ∀ kind ∈ body.localKinds, kind ≠ .object)
    (notStruct : ∀ kind ∈ body.localKinds, ∀ size spans, kind ≠ .structWithSpans size spans)
    (parameters : body.parameterHomes = [])
    (opaqueLocals : body.opaqueVectorLocals = []) (memory : Memory) (args : List Value)
    (wellFormed : memory.WellFormed) :
    ∃ frame result,
      enterFrame body args memory = .ok (frame, result) ∧
      CompleteWritableHomes result memory.nextIdentity body.localKinds frame.locals ∧
      MemoryBelow memory.nextIdentity memory result ∧ result.WellFormed := by
  obtain ⟨slots, owned, result, made, homes⟩ :=
    make_unknown_locals memory.enterActivation memory.nextIdentity body.localKinds
      (memory.enterActivation_setup.wellFormed wellFormed) numeric notSpan notArray
      notPointer notTable notObject notStruct
  let frame : Frame := ⟨memory.nextIdentity, slots, owned, 0, []⟩
  have setup : enterFrame body args memory = .ok (frame, result) := by
    simp only [enterFrame, opaqueLocals, makeSelectedLocals, List.isEmpty_nil, ite_true,
      initializers, made, parameters, makeParameterHomes,
      List.map_nil,
      Bind.bind, Except.bind, Pure.pure, Except.pure, List.append_nil]
    rfl
  exact ⟨frame, result, setup, homes.weaken memory.enterActivation_setup.fresh.1.next,
    enterFrame_preserves_caller_memory _ _ _ _ _ setup,
    enterFrame_preserves_wellFormed _ _ _ _ _ wellFormed setup⟩

theorem WritableHomes.home_bound {memory : Memory} {lower : Nat} {kinds slots}
    (homes : WritableHomes memory lower kinds slots) (index : Nat) (kind : CIL.LocalKind)
    (reference : Reference) (found : slots[index]? = some (.bytes kind reference)) :
    lower ≤ reference.allocation := by
  induction homes generalizing index with
  | nil => simp at found
  | cons r initial fresh writable tail ih =>
    cases index with
    | zero =>
      have same : r = reference := (by simpa using found : initial = kind ∧ r = reference).2
      simpa only [same] using fresh
    | succ index =>
      exact Nat.le_trans fresh (Nat.le_trans (Nat.le_succ _) (ih index (by simpa using found)))
  | skip notHome tail ih =>
    cases index with
    | zero => exact absurd (by simpa using found) (notHome kind reference)
    | succ index => exact ih index (by simpa using found)

/-- Separate private homes cannot overwrite each other's initialized bytes. -/
theorem WritableHomes.ordered {memory : Memory} {lower : Nat} {kinds slots}
    (homes : WritableHomes memory lower kinds slots) (i j : Nat)
    (leftKind rightKind : CIL.LocalKind) (left right : Reference)
    (order : i < j) (first : slots[i]? = some (.bytes leftKind left))
    (second : slots[j]? = some (.bytes rightKind right)) :
    left.allocation < right.allocation := by
  induction homes generalizing i j with
  | nil => simp at first
  | cons r kind fresh writable tail ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have same : r = left := (by simpa using first : kind = leftKind ∧ r = left).2
        have bound := tail.home_bound j rightKind right (by simpa using second)
        rw [same] at bound
        exact bound
      | succ i => exact ih i j (by omega) (by simpa using first) (by simpa using second)
  | skip notHome tail ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact absurd (by simpa using first) (notHome leftKind left)
      | succ i => exact ih i j (by omega) (by simpa using first) (by simpa using second)

/-- Different slots of `WritableHomes` live in different allocations. -/
theorem WritableHomes.distinct {memory : Memory} {lower : Nat} {kinds slots}
    (homes : WritableHomes memory lower kinds slots) (i j : Nat)
    (leftKind rightKind : CIL.LocalKind) (left right : Reference)
    (different : i ≠ j) (first : slots[i]? = some (.bytes leftKind left))
    (second : slots[j]? = some (.bytes rightKind right)) :
    left.allocation ≠ right.allocation := by
  rcases Nat.lt_or_gt_of_ne different with before | after
  · exact Nat.ne_of_lt (homes.ordered i j leftKind rightKind left right before first second)
  · exact Nat.ne_of_gt (homes.ordered j i rightKind leftKind right left after second first)

#print axioms WritableHomes.weaken
#print axioms CompleteWritableHomes.nil
#print axioms CompleteWritableHomes.cons
#print axioms CompleteWritableHomes.weaken
#print axioms CompleteWritableHomes.home_at

/-- Any byte home in `WritableHomes` bounds `lower` by `memory.nextIdentity` when `memory` is
    well formed. -/
theorem WritableHomes.lower_le_nextIdentity {memory : Memory} {lower : Nat} {kinds slots}
    (homes : WritableHomes memory lower kinds slots) (formed : memory.WellFormed)
    (index : Nat) (kind : CIL.LocalKind) (reference : Reference)
    (specified : kinds[index]? = some kind)
    (found : slots[index]? = some (.bytes kind reference)) :
    lower ≤ memory.nextIdentity := by
  obtain ⟨_, _, fresh, writable⟩ := homes.home_at index kind specified ⟨kind, reference, found⟩
  exact Nat.le_trans fresh (Nat.le_of_lt (formed.access_bound writable))

#print axioms WritableHomes.lower_le_nextIdentity

/-- Non-empty `CompleteWritableHomes` bounds `lower` by `memory.nextIdentity` when `memory` is
    well formed. -/
theorem CompleteWritableHomes.lower_le_nextIdentity {memory : Memory} {lower : Nat}
    {kind : CIL.LocalKind} {kinds : List CIL.LocalKind} {slots : List LocalSlot}
    (homes : CompleteWritableHomes memory lower (kind :: kinds) slots)
    (formed : memory.WellFormed) :
    lower ≤ memory.nextIdentity := by
  obtain ⟨_, _, fresh, writable⟩ := homes.home_at 0 kind rfl
  exact Nat.le_trans fresh (Nat.le_of_lt (formed.access_bound writable))

#print axioms CompleteWritableHomes.lower_le_nextIdentity
#print axioms WritableHomes.home_bound
#print axioms make_unknown_local
#print axioms make_unknown_locals
#print axioms WritableHomes.home_at
#print axioms unknown_frame_setup
#print axioms WritableHomes.ordered
#print axioms WritableHomes.distinct

/-- Storing a scalar into a byte local keeps the slot unchanged and preserves write access
    and `nextIdentity`. -/
private theorem storeLocal_bytes_scalar {allocated stored : Memory} {kind : CIL.LocalKind}
    {reference : Reference} {initial : CIL.Value} {slot2 : LocalSlot} {entry : Allocation}
    (ready : AccessRequirements allocated reference (localWidth kind) 1 true entry)
    (bound : reference.allocation < allocated.nextIdentity)
    (notSnapshot : ∀ shape bytes, initial ≠ .snapshot shape bytes)
    (hStore : storeLocal allocated (.bytes kind reference) (.scalar initial) =
      .ok (slot2, stored)) :
    slot2 = .bytes kind reference ∧
      access stored reference (localWidth kind) 1 true = .ok () ∧
      stored.nextIdentity = allocated.nextIdentity := by
  cases initial with
  | snapshot shape bytes => exact (notSnapshot shape bytes rfl).elim
  | _ =>
    simp only [storeLocal, Bind.bind, Except.bind, Pure.pure, Except.pure] at hStore
    split at hStore
    · cases hStore
    · split at hStore
      · cases hStore
      · rename_i number hNum
        cases hWrite : write allocated reference (numberBytes number (localWidth kind)) 1 with
        | error _ => simp [hWrite, checkedAt, Except.mapError] at hStore
        | ok m2 =>
          simp only [hWrite, checkedAt, Except.mapError] at hStore
          cases hStore
          exact ⟨rfl,
            (write_preserves_access_below hWrite allocated.nextIdentity).access ready.access bound,
            write_nextIdentity hWrite⟩

/-- Creating one fitting local of any kind either allocates a fresh writable byte home
    or creates a non-byte slot without allocating memory. -/
theorem make_fitting_any_local (memory : Memory) (activation : Nat) (kind : CIL.LocalKind)
    (initial : CIL.Value) (wellFormed : memory.WellFormed)
    (fits : InitializerFits kind initial)
    (issued : activation ≤ memory.nextIdentity := by cil_activation_issued) :
    ∃ slot owned result,
      makeLocal activation kind initial memory = .ok (slot, owned, result) ∧
      ((∃ reference, slot = .bytes kind reference ∧
          memory.nextIdentity ≤ reference.allocation ∧
          access result reference (localWidth kind) 1 true = .ok () ∧
          reference.allocation + 1 ≤ result.nextIdentity) ∨
        (∀ stored reference, slot ≠ .bytes stored reference)) ∧
      MemoryBelow memory.nextIdentity memory result ∧ result.WellFormed := by
  cases kind with
  | reference =>
    cases initial <;> simp [InitializerFits] at fits
    · exact ⟨.root (some .null), [], memory, rfl, Or.inr (by intro _ _ h; cases h),
        MemoryBelow.refl _ _, wellFormed⟩
    · exact ⟨.root none, [], memory, rfl, Or.inr (by intro _ _ h; cases h),
        MemoryBelow.refl _ _, wellFormed⟩
  | object =>
    rcases fits with rfl | rfl
    · exact ⟨.object none, [], memory, rfl, Or.inr (by intro _ _ h; cases h),
        MemoryBelow.refl _ _, wellFormed⟩
    · exact ⟨.object (some .null), [], memory, rfl, Or.inr (by intro _ _ h; cases h),
        MemoryBelow.refl _ _, wellFormed⟩
  | methodPointer sig =>
    rcases fits with rfl | rfl
    · exact ⟨.methodPointer sig none, [], memory, rfl, Or.inr (by intro _ _ h; cases h),
        MemoryBelow.refl _ _, wellFormed⟩
    · exact ⟨.methodPointer sig (some ⟨sig, none⟩), [], memory, rfl,
        Or.inr (by intro _ _ h; cases h), MemoryBelow.refl _ _, wellFormed⟩
  | methodTable sig =>
    rcases fits with rfl | rfl
    · exact ⟨.methodTable sig none, [], memory, rfl, Or.inr (by intro _ _ h; cases h),
        MemoryBelow.refl _ _, wellFormed⟩
    · exact ⟨.methodTable sig (some { signature := sig, targets := none, entryCount := 0 }), [],
        memory, rfl, Or.inr (by intro _ _ h; cases h), MemoryBelow.refl _ _, wellFormed⟩
  | array elem =>
    rcases fits with rfl | ⟨⟨pos, bound⟩, rfl⟩
    · exact ⟨.array elem none, [], memory, rfl, Or.inr (by intro _ _ h; cases h),
        MemoryBelow.refl _ _, wellFormed⟩
    · refine ⟨.array elem (some ⟨.null, 0, elem⟩), [], memory, ?_,
        Or.inr (by intro _ _ h; cases h), MemoryBelow.refl _ _, wellFormed⟩
      simp [makeLocal, pos, bound]
  | span width writable =>
    rcases fits with ⟨⟨pos, bound⟩, rfl | rfl⟩
    · refine ⟨.span width writable none, [], memory, ?_, Or.inr (by intro _ _ h; cases h),
        MemoryBelow.refl _ _, wellFormed⟩
      simp [makeLocal, pos, bound]
    · refine ⟨.span width writable (some ⟨.null, 0, width, writable⟩), [], memory, ?_,
        Or.inr (by intro _ _ h; cases h), MemoryBelow.refl _ _, wellFormed⟩
      simp [makeLocal, pos, bound]
  | structWithSpans size spans =>
    obtain ⟨slot, owned, result, made⟩ := makeLocal_succeeds memory activation _ initial
      wellFormed fits
    refine ⟨slot, owned, result, made, Or.inr ?_,
      makeLocal_preserves_caller_memory _ _ _ _ _ _ _ made,
      makeLocal_preserves_wellFormed _ _ _ _ _ _ _ wellFormed made issued⟩
    intro stored reference same
    subst same
    simp only [makeLocal, Bind.bind, Except.bind, Pure.pure, Except.pure] at made
    repeat' first | contradiction | cases made | split at made
  | narrow _ | aggregate _ | byte | word32 | word64 | vector128 | vector256 | vector512 =>
    obtain ⟨slot, owned, result, made⟩ := makeLocal_succeeds memory activation _ initial
      wellFormed fits
    have formed := makeLocal_preserves_wellFormed _ _ _ _ _ _ _ wellFormed made issued
    have below := makeLocal_preserves_caller_memory _ _ _ _ _ _ _ made
    -- Extract the `.bytes` reference and write access from `makeLocal`.
    have madeRaw := made
    dsimp only [makeLocal, Bind.bind, Except.bind, Pure.pure, Except.pure] at madeRaw
    cases hAlloc : allocateHome memory activation (localWidth _) (localAlignment _) with
    | error err => rw [hAlloc] at madeRaw; cases madeRaw
    | ok pair =>
      obtain ⟨reference, allocated⟩ := pair
      have allocFresh := (allocateHome_fresh _ _ _ _ _ hAlloc).2
      have ready := allocateHome_write_access _ _ _ _ _ hAlloc
      rw [hAlloc] at madeRaw
      dsimp only at madeRaw
      split at madeRaw
      · cases madeRaw
        exact ⟨.bytes _ reference, [reference.allocation], result, made,
          Or.inl ⟨reference, rfl, Nat.le_of_eq allocFresh.1.symm, ready.access, allocFresh.2⟩,
          below, formed⟩
      · cases hStore : storeLocal allocated (.bytes _ reference) (.scalar initial) with
        | error err => rw [hStore] at madeRaw; cases madeRaw
        | ok pair2 =>
          obtain ⟨slot2, stored⟩ := pair2
          rw [hStore] at madeRaw
          cases madeRaw
          obtain ⟨eqSlot, writeAccess, sameNext⟩ := storeLocal_bytes_scalar ready allocFresh.2
            (fun _ _ h => by subst h; simp [InitializerFits] at fits) hStore
          subst eqSlot
          exact ⟨.bytes _ reference, [reference.allocation], stored, made,
            Or.inl ⟨reference, rfl, Nat.le_of_eq allocFresh.1.symm, writeAccess,
              by rw [sameNext]; exact allocFresh.2⟩, below, formed⟩

/-- Creating any interleaving of byte-backed and non-byte locals produces `WritableHomes` over
    the frame's slots and preserves caller memory below `memory.nextIdentity`. -/
theorem make_mixed_locals (memory : Memory) (activation : Nat)
    (kinds : List CIL.LocalKind) (initializers : List CIL.Value)
    (wellFormed : memory.WellFormed)
    (sameLength : kinds.length = initializers.length)
    (fits : ∀ pair ∈ kinds.zip initializers, InitializerFits pair.1 pair.2)
    (issued : activation ≤ memory.nextIdentity := by cil_activation_issued) :
    ∃ slots owned result,
      makeLocals activation kinds initializers memory = .ok (slots, owned, result) ∧
      WritableHomes result memory.nextIdentity kinds slots ∧
      MemoryBelow memory.nextIdentity memory result ∧ result.WellFormed := by
  induction kinds generalizing initializers memory with
  | nil =>
    cases initializers with
    | nil => exact ⟨[], [], memory, rfl, .nil _, MemoryBelow.refl _ _, wellFormed⟩
    | cons _ _ => cases sameLength
  | cons kind rest ih =>
    cases initializers with
    | nil => cases sameLength
    | cons initial restInit =>
      have fitHead : InitializerFits kind initial := fits (kind, initial) (by simp)
      obtain ⟨slot, owned1, mid, made1, shape1, below1, formed1⟩ :=
        make_fitting_any_local memory activation kind initial wellFormed fitHead issued
      obtain ⟨slots2, owned2, result, made2, homes2, below2, formed2⟩ :=
        ih mid restInit formed1 (Nat.succ.inj sameLength)
          (fun pair member => fits pair (by simp [member]))
          (Nat.le_trans issued (makeLocal_fresh _ _ _ _ _ _ _ made1).1.next)
      have made : makeLocals activation (kind :: rest) (initial :: restInit) memory =
          .ok (slot :: slots2, owned1 ++ owned2, result) := by
        simp only [makeLocals, made1, made2, Bind.bind, Except.bind, Pure.pure, Except.pure]
      have grows1 := (makeLocal_fresh _ _ _ _ _ _ _ made1).1.next
      have totalBelow := below1.trans (below2.weaken grows1)
      refine ⟨slot :: slots2, owned1 ++ owned2, result, made, ?_, totalBelow, formed2⟩
      rcases shape1 with ⟨reference, rfl, fresh, writable, nextBound⟩ | notHome
      · have refBound : reference.allocation < mid.nextIdentity :=
          Nat.lt_of_lt_of_le (Nat.lt_of_succ_le nextBound) (Nat.le_refl _)
        have writableAfter : access result reference (localWidth kind) 1 true = .ok () :=
          (below2.access reference refBound (localWidth kind) 1 true).trans writable
        exact .cons reference kind fresh writableAfter (homes2.weaken nextBound)
      · exact .skip notHome (homes2.weaken grows1)

/-- Entering a method with any interleaving of fitting byte-backed and reference/object/span
    locals (and no parameter homes or opaque vector locals) succeeds, gives `WritableHomes`,
    keeps caller memory below `memory.nextIdentity`, and remains well formed. -/
theorem mixed_frame_setup (body : CIL.Method)
    (sameLength : body.localKinds.length = body.locals.length)
    (fits : ∀ pair ∈ body.localKinds.zip body.locals, InitializerFits pair.1 pair.2)
    (parameters : body.parameterHomes = [])
    (opaqueLocals : body.opaqueVectorLocals = []) (memory : Memory) (args : List Value)
    (wellFormed : memory.WellFormed) :
    ∃ frame result,
      enterFrame body args memory = .ok (frame, result) ∧
      WritableHomes result memory.nextIdentity body.localKinds frame.locals ∧
      MemoryBelow memory.nextIdentity memory result ∧ result.WellFormed := by
  obtain ⟨slots, owned, result, made, homes, below, formed⟩ :=
    make_mixed_locals memory.enterActivation memory.nextIdentity body.localKinds body.locals
      (memory.enterActivation_setup.wellFormed wellFormed)
      sameLength fits
  let frame : Frame := ⟨memory.nextIdentity, slots, owned, 0, []⟩
  have setup : enterFrame body args memory = .ok (frame, result) := by
    simp only [enterFrame, opaqueLocals, makeSelectedLocals, List.isEmpty_nil, ite_true,
      made, parameters, makeParameterHomes, List.map_nil, Bind.bind, Except.bind,
      Pure.pure, Except.pure, List.append_nil]
    rfl
  exact ⟨frame, result, setup, homes.weaken memory.enterActivation_setup.fresh.1.next,
    memory.enterActivation_setup.below.trans
      (below.weaken memory.enterActivation_setup.fresh.1.next),
    formed⟩

/-- An empty kind and slot list trivially has every kind backed by a byte slot. -/
theorem CompleteWritableHomes.allByteSlots_nil :
    ∀ (index : Nat) (kind : CIL.LocalKind), ([] : List CIL.LocalKind)[index]? = some kind →
      ∃ reference : Reference, ([] : List LocalSlot)[index]? = some (.bytes kind reference) := by
  intro _ _ h; cases h

/-- Prepending a matching byte slot preserves that every kind is backed by a byte slot. -/
theorem CompleteWritableHomes.allByteSlots_cons (kind : CIL.LocalKind) (reference : Reference)
    {kinds : List CIL.LocalKind} {slots : List LocalSlot}
    (tail : ∀ (index : Nat) (k : CIL.LocalKind), kinds[index]? = some k →
      ∃ r : Reference, slots[index]? = some (.bytes k r)) :
    ∀ (index : Nat) (k : CIL.LocalKind), (kind :: kinds)[index]? = some k →
      ∃ r : Reference, (LocalSlot.bytes kind reference :: slots)[index]? = some (.bytes k r) := by
  intro index k h
  cases index with
  | zero => cases h; exact ⟨reference, rfl⟩
  | succ index => exact tail index k h

#print axioms CompleteWritableHomes.allByteSlots_nil
#print axioms CompleteWritableHomes.allByteSlots_cons
#print axioms make_fitting_any_local
#print axioms make_mixed_locals
#print axioms mixed_frame_setup

end CIL.Safety
