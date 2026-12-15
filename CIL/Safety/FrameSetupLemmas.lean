import CIL.Safety.FrameLemmas
import CIL.Safety.MemoryBelow
import CIL.Safety.SpanViewLemmas
import CIL.Safety.ArrayViewLemmas
import CIL.Safety.InstructionMemoryLemmas
import CIL.Safety.ObjectsKept

/-!
# Frame setup effects

What `enterFrame` (in `CIL/Safety/Frames.lean`) does to memory, collected in one
`FrameSetup` record: the frame owns only fresh allocations of its own activation, caller
memory below the entry watermark is untouched, the static registry is unchanged, and every
slot refers to live storage. Each builder (`makeLocal`, `makeParameterHomes`, ...) proves a
`FrameSetup`, and `FrameSetup.append` composes them; the other `Frame*` files project it.
-/

namespace CIL.Safety

theorem allocateHome_fresh {alignment : Nat} (m result : Memory) (activation width : Nat)
    (r : Reference)
    (h : allocateHome m activation width alignment = .ok (r, result)) :
    AllocationExtension m result ∧ r.allocation = m.nextIdentity ∧
      r.allocation < result.nextIdentity := by
  unfold allocateHome at h
  cases ha : allocate m ⟨.frame activation, ⟨width, alignment, []⟩, true, [width]⟩ <;>
    simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at h
  · cases h
  · rename_i home
    obtain ⟨id, memory⟩ := home
    cases h
    have ext := allocate_extends_allocations _ _ _ _ ha
    have ids := allocation_identity_fresh _ _ _ _ ha
    exact ⟨⟨ext.next, ext.lookup⟩, ids.1, by rw [ids.1, ids.2]; exact Nat.lt_succ_self _⟩

theorem storeLocal_extends_allocations (m result : Memory) (slot final : LocalSlot)
    (value : Value) (h : storeLocal m slot value = .ok (final, result)) :
    AllocationExtension m result := by
  unfold storeLocal at h
  split at h <;> try simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  all_goals repeat' first
    | exact .refl m
    | solve | exact write_extends_allocations _ _ _ _ _ (checkedAt_ok (by assumption))
    | solve | exact writeSnapshot_extends_allocations _ _ _ _ _ (checkedAt_ok (by assumption))
    | solve | exact (storeHolder_effect (by assumption)).allocations
    | cases h
    | split at h

/-- `after` extends `before`, and every id in `owned` was allocated between them. -/
def FreshOwned (before after : Memory) (owned : List AllocationId) : Prop :=
  AllocationExtension before after ∧
    ∀ id ∈ owned, before.nextIdentity ≤ id ∧ id < after.nextIdentity

theorem FreshOwned.trans {first middle last : Memory} {left right : List AllocationId}
    (hl : FreshOwned first middle left) (hr : FreshOwned middle last right) :
    FreshOwned first last (left ++ right) := by
  refine ⟨hl.1.trans hr.1, ?_⟩
  intro id member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨lo, hi⟩ := hl.2 id member
    exact ⟨lo, Nat.lt_of_lt_of_le hi hr.1.next⟩
  · obtain ⟨lo, hi⟩ := hr.2 id member
    exact ⟨Nat.le_trans hl.1.next lo, hi⟩

/-- Every id in `owned` is a live allocation belonging to frame `activation`. -/
def FrameAllocations (m : Memory) (activation : Nat) (owned : List AllocationId) : Prop :=
  ∀ id ∈ owned, ∃ a, m.allocations id = some a ∧ a.kind = .frame activation ∧ a.live = true

theorem FrameAllocations.preserve {before after : Memory} {activation : Nat}
    {owned : List AllocationId}
    (ext : AllocationExtension before after) (bounds : ∀ id ∈ owned, id < before.nextIdentity)
    (owns : FrameAllocations before activation owned) :
    FrameAllocations after activation owned := by
  intro id member
  obtain ⟨a, present, kind, live⟩ := owns id member
  exact ⟨a, (ext.lookup id (bounds id member)).trans present, kind, live⟩

theorem FrameAllocations.append {m : Memory} {activation : Nat} {left right : List AllocationId}
    (hl : FrameAllocations m activation left) (hr : FrameAllocations m activation right) :
    FrameAllocations m activation (left ++ right) := by
  intro id member
  rcases List.mem_append.mp member with member | member
  · exact hl id member
  · exact hr id member

theorem allocateHome_owned {alignment : Nat} (m result : Memory) (activation width : Nat)
    (r : Reference)
    (h : allocateHome m activation width alignment = .ok (r, result)) :
    FrameAllocations result activation [r.allocation] := by
  unfold allocateHome at h
  cases ha : allocate m ⟨.frame activation, ⟨width, alignment, []⟩, true, [width]⟩ <;>
    simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at h
  · cases h
  · rename_i home
    obtain ⟨id, memory⟩ := home
    cases h
    intro other member
    simp only [List.mem_singleton] at member
    subst other
    have lookup := allocation_lookup m _ id memory ha
    exact ⟨_, lookup, rfl, rfl⟩

theorem allocateHome_preserves_caller_memory {alignment : Nat} (m result : Memory)
    (activation width : Nat) (r : Reference)
    (h : allocateHome m activation width alignment = .ok (r, result)) :
    MemoryBelow m.nextIdentity m result := by
  unfold allocateHome at h
  cases ha : allocate m ⟨.frame activation, ⟨width, alignment, []⟩, true, [width]⟩ <;>
    simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at h
  · cases h
  · rename_i home
    obtain ⟨id, memory⟩ := home
    cases h
    apply (allocate_preserves_memory_below _ _ _ _ ha).trans
    apply prepend_view_preserves_memory_below
    change m.nextIdentity ≤ id
    rw [(allocation_identity_fresh _ _ _ _ ha).1]
    exact Nat.le_refl _

/-- Roots and spans retain checked references and extents; byte slots name live storage. -/
def LocalSlot.ReferencesValid (m : Memory) : LocalSlot → Prop
  | .methodPointer .. | .methodTable .. => True
  | .root none | .root (some .null) | .readOnlyRoot .null | .opaque128 _ => True
  | .object none | .object (some .null) => True
  | .object (some (.address r)) => formObject m (.address r) = .ok (.object (.address r))
  | .root (some (.address r)) | .readOnlyRoot (.address r) | .bytes _ r => form m r = .ok r
  | .span _ _ none => True
  | .span _ _ (some view) => view.validate m = .ok ()
  | .array _ none => True
  | .array _ (some view) => view.validate m = .ok ()

/-- Every slot in `slots` satisfies `LocalSlot.ReferencesValid`. -/
def SlotsReferencesValid (m : Memory) (slots : List LocalSlot) : Prop :=
  ∀ slot ∈ slots, slot.ReferencesValid m

theorem LocalSlot.ReferencesValid.preserve {m result : Memory} {slot : LocalSlot}
    (valid : slot.ReferencesValid m) (hm : m.WellFormed) (ext : AllocationExtension m result) :
    slot.ReferencesValid result := by
  cases slot with
  | bytes kind r => exact ext.preserves_reference hm r r valid
  | opaque128 _ | methodPointer _ _ | methodTable _ _ => trivial
  | readOnlyRoot reference =>
    cases reference with
    | null => trivial
    | address reference => exact ext.preserves_reference hm reference reference valid
  | span width writable value =>
    cases value with
    | none => trivial
    | some view => exact view.validate_preserved valid hm ext
  | array element value =>
    cases value with
    | none => trivial
    | some view => exact view.validate_preserved valid hm ext
  | root value =>
    cases value with
    | none => exact True.intro
    | some r =>
      cases r with
      | null => exact True.intro
      | address r => exact ext.preserves_reference hm r r valid
  | object value =>
    cases value with
    | none => exact True.intro
    | some r =>
      cases r with
      | null => exact True.intro
      | address r => exact formObject_preserved valid hm ext

theorem allocateHome_reference_valid {alignment : Nat} (m result : Memory)
    (activation width : Nat) (r : Reference)
    (h : allocateHome m activation width alignment = .ok (r, result)) :
    form result r = .ok r := by
  unfold allocateHome at h
  cases ha : allocate m ⟨.frame activation, ⟨width, alignment, []⟩, true, [width]⟩ <;>
    simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at h
  · cases h
  · rename_i home
    obtain ⟨id, memory⟩ := home
    cases h
    have lookup := allocation_lookup m _ id memory ha
    have position : 0 < width ∨ 0 = width := by omega
    simp [form, liveAllocation, lookup, validPosition, nativeLimit, position,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Byte homes are allocated after the entry watermark; roots do not own bytes. -/
def LocalSlot.Above (watermark : Nat) : LocalSlot → Prop
  | .root _ | .readOnlyRoot _ | .opaque128 _ | .span .. | .array ..
  | .methodPointer .. | .methodTable .. | .object _ => True
  | .bytes _ r => watermark ≤ r.allocation

theorem write_staticBindings {m result : Memory} {r : Reference} {bytes : List (BitVec 8)}
    {alignment : Nat} (h : write m r bytes alignment = .ok result) :
    result.staticBindings = m.staticBindings := by
  unfold write at h
  cases ha : access m r bytes.length alignment true <;>
    simp only [ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h; rfl

theorem writeSnapshot_staticBindings {m result : Memory} {r : Reference}
    {bytes : List (BitVec 8 × Bool)} {alignment : Nat}
    (h : writeSnapshot m r bytes alignment = .ok result) :
    result.staticBindings = m.staticBindings := by
  unfold writeSnapshot at h
  cases hw : write m r (bytes.map Prod.fst) alignment <;>
    simp only [hw, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h
    have registry := write_staticBindings hw
    exact registry

/-- A span holder store changes bytes and a field slot, never the static registry. -/
theorem storeHolder_staticBindings {m result : Memory} {home : Reference}
    {shape : CIL.SpanHolder} {bytes : List (BitVec 8)} {view : SpanView}
    (h : storeHolder m home shape bytes view = .ok result) :
    result.staticBindings = m.staticBindings := by
  obtain ⟨_, _, _, _, written, lengthWritten, -, -, -, rfl⟩ := storeHolder_cases h
  exact (write_staticBindings lengthWritten).trans (write_staticBindings written)

theorem storeLocal_staticBindings {m result : Memory} {slot final : LocalSlot} {value : Value}
    (h : storeLocal m slot value = .ok (final, result)) :
    result.staticBindings = m.staticBindings := by
  unfold storeLocal at h
  repeat' first
    | rfl
    | solve | exact write_staticBindings (checkedAt_ok (by assumption))
    | solve | exact writeSnapshot_staticBindings (checkedAt_ok (by assumption))
    | solve | exact storeHolder_staticBindings (by assumption)
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

/-- A byte write leaves the stack allocation quota unchanged. -/
theorem write_stackLimit {m result : Memory} {r : Reference} {bytes : List (BitVec 8)}
    {alignment : Nat} (h : write m r bytes alignment = .ok result) :
    result.stackLimit = m.stackLimit := by
  unfold write at h
  cases ha : access m r bytes.length alignment true <;>
    simp only [ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h; rfl

/-- A snapshot write leaves the stack allocation quota unchanged. -/
theorem writeSnapshot_stackLimit {m result : Memory} {r : Reference}
    {bytes : List (BitVec 8 × Bool)} {alignment : Nat}
    (h : writeSnapshot m r bytes alignment = .ok result) :
    result.stackLimit = m.stackLimit := by
  unfold writeSnapshot at h
  cases hw : write m r (bytes.map Prod.fst) alignment <;>
    simp only [hw, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h
    have kept := write_stackLimit hw
    exact kept

/-- A span holder store leaves the stack allocation quota unchanged. -/
theorem storeHolder_stackLimit {m result : Memory} {home : Reference} {shape : CIL.SpanHolder}
    {bytes : List (BitVec 8)} {view : SpanView}
    (h : storeHolder m home shape bytes view = .ok result) : result.stackLimit = m.stackLimit := by
  obtain ⟨_, _, _, _, written, lengthWritten, -, -, -, rfl⟩ := storeHolder_cases h
  exact (write_stackLimit lengthWritten).trans (write_stackLimit written)

/-- Storing a local leaves the stack allocation quota unchanged. -/
theorem storeLocal_stackLimit {m result : Memory} {slot final : LocalSlot} {value : Value}
    (h : storeLocal m slot value = .ok (final, result)) :
    result.stackLimit = m.stackLimit := by
  unfold storeLocal at h
  repeat' first
    | rfl
    | solve | exact write_stackLimit (checkedAt_ok (by assumption))
    | solve | exact writeSnapshot_stackLimit (checkedAt_ok (by assumption))
    | solve | exact storeHolder_stackLimit (by assumption)
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

/-- An allocation leaves the stack allocation quota unchanged. -/
theorem allocate_stackLimit {source target : Memory} {descriptor : Allocation}
    {identity : AllocationId} (allocated : allocate source descriptor = .ok (identity, target)) :
    target.stackLimit = source.stackLimit := by
  unfold allocate at allocated
  repeat' first | cases allocated | split at allocated
  rfl

/-- Allocating a frame home leaves the stack allocation quota unchanged. -/
theorem allocateHome_stackLimit {source target : Memory} {activation width alignment : Nat}
    {reference : Reference}
    (allocated : allocateHome source activation width alignment = .ok (reference, target)) :
    target.stackLimit = source.stackLimit := by
  unfold allocateHome at allocated
  cases ha : allocate source ⟨.frame activation, ⟨width, alignment, []⟩, true, [width]⟩ <;>
    simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure,
      Except.pure] at allocated
  · cases allocated
  · cases allocated
    have kept := allocate_stackLimit ha
    exact kept

/-- A byte write charges nothing to the object heap budget. -/
theorem write_heapBudget {m result : Memory} {r : Reference} {bytes : List (BitVec 8)}
    {alignment : Nat} (h : write m r bytes alignment = .ok result) :
    result.heapBudget = m.heapBudget := by
  unfold write at h
  cases ha : access m r bytes.length alignment true <;>
    simp only [ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h; rfl

/-- A snapshot write charges nothing to the object heap budget. -/
theorem writeSnapshot_heapBudget {m result : Memory} {r : Reference}
    {bytes : List (BitVec 8 × Bool)} {alignment : Nat}
    (h : writeSnapshot m r bytes alignment = .ok result) :
    result.heapBudget = m.heapBudget := by
  unfold writeSnapshot at h
  cases hw : write m r (bytes.map Prod.fst) alignment <;>
    simp only [hw, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h
    have budget := write_heapBudget hw
    exact budget

/-- A span holder store charges nothing to the object heap budget. -/
theorem storeHolder_heapBudget {m result : Memory} {home : Reference} {shape : CIL.SpanHolder}
    {bytes : List (BitVec 8)} {view : SpanView}
    (h : storeHolder m home shape bytes view = .ok result) : result.heapBudget = m.heapBudget := by
  obtain ⟨_, _, _, _, written, lengthWritten, -, -, -, rfl⟩ := storeHolder_cases h
  exact (write_heapBudget lengthWritten).trans (write_heapBudget written)

/-- Storing a local charges nothing to the object heap budget. -/
theorem storeLocal_heapBudget {m result : Memory} {slot final : LocalSlot} {value : Value}
    (h : storeLocal m slot value = .ok (final, result)) :
    result.heapBudget = m.heapBudget := by
  unfold storeLocal at h
  repeat' first
    | rfl
    | solve | exact write_heapBudget (checkedAt_ok (by assumption))
    | solve | exact writeSnapshot_heapBudget (checkedAt_ok (by assumption))
    | solve | exact storeHolder_heapBudget (by assumption)
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

/-- A checked write changes bytes, never the literal bindings. -/
theorem write_literals {m result : Memory} {r : Reference} {bytes : List (BitVec 8)}
    {alignment : Nat} (h : write m r bytes alignment = .ok result) :
    result.literals = m.literals := by
  unfold write at h
  cases ha : access m r bytes.length alignment true <;>
    simp only [ha, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h; rfl

/-- A snapshot write changes bytes and initialization, never the literal bindings. -/
theorem writeSnapshot_literals {m result : Memory} {r : Reference}
    {bytes : List (BitVec 8 × Bool)} {alignment : Nat}
    (h : writeSnapshot m r bytes alignment = .ok result) :
    result.literals = m.literals := by
  unfold writeSnapshot at h
  cases hw : write m r (bytes.map Prod.fst) alignment <;>
    simp only [hw, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h
    have literals := write_literals hw
    exact literals

/-- A span holder store never rebinds a string literal. -/
theorem storeHolder_literals {m result : Memory} {home : Reference} {shape : CIL.SpanHolder}
    {bytes : List (BitVec 8)} {view : SpanView}
    (h : storeHolder m home shape bytes view = .ok result) : result.literals = m.literals := by
  obtain ⟨_, _, _, _, written, lengthWritten, -, -, -, rfl⟩ := storeHolder_cases h
  exact (write_literals lengthWritten).trans (write_literals written)

/-- Storing a local never rebinds a string literal. -/
theorem storeLocal_literals {m result : Memory} {slot final : LocalSlot} {value : Value}
    (h : storeLocal m slot value = .ok (final, result)) :
    result.literals = m.literals := by
  unfold storeLocal at h
  repeat' first
    | rfl
    | solve | exact write_literals (checkedAt_ok (by assumption))
    | solve | exact writeSnapshot_literals (checkedAt_ok (by assumption))
    | solve | exact storeHolder_literals (by assumption)
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

#print axioms write_literals
#print axioms writeSnapshot_literals
#print axioms storeLocal_literals
#print axioms write_heapBudget
#print axioms writeSnapshot_heapBudget
#print axioms storeLocal_heapBudget
#print axioms write_stackLimit
#print axioms writeSnapshot_stackLimit
#print axioms storeLocal_stackLimit
#print axioms allocate_stackLimit
#print axioms allocateHome_stackLimit

/-- A snapshot write creates no class instance. -/
theorem writeSnapshot_objectsKept {m result : Memory} {r : Reference}
    {bytes : List (BitVec 8 × Bool)} {alignment : Nat}
    (h : writeSnapshot m r bytes alignment = .ok result) : ObjectsKept m result := by
  unfold writeSnapshot at h
  cases hw : write m r (bytes.map Prod.fst) alignment <;>
    simp only [hw, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · cases h
    have kept := write_objectsKept hw
    exact kept

/-- A span holder store creates no class instance. -/
theorem storeHolder_objectsKept {m result : Memory} {home : Reference} {shape : CIL.SpanHolder}
    {bytes : List (BitVec 8)} {view : SpanView}
    (h : storeHolder m home shape bytes view = .ok result) : ObjectsKept m result := by
  obtain ⟨_, _, _, _, written, lengthWritten, -, -, -, rfl⟩ := storeHolder_cases h
  exact (write_objectsKept written).trans
    ((write_objectsKept lengthWritten).trans (.of_allocations rfl))

/-- Storing a local creates no class instance. -/
theorem storeLocal_objectsKept {m result : Memory} {slot final : LocalSlot} {value : Value}
    (h : storeLocal m slot value = .ok (final, result)) : ObjectsKept m result := by
  unfold storeLocal at h
  repeat' first
    | exact .refl _
    | solve | exact write_objectsKept (checkedAt_ok (by assumption))
    | solve | exact writeSnapshot_objectsKept (checkedAt_ok (by assumption))
    | solve | exact storeHolder_objectsKept (by assumption)
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

/-- A frame home is not an object, so allocating one creates no class instance. -/
theorem allocateHome_objectsKept {alignment : Nat} {m result : Memory} {activation width : Nat}
    {r : Reference} (h : allocateHome m activation width alignment = .ok (r, result)) :
    ObjectsKept m result := by
  unfold allocateHome at h
  cases ha : allocate m ⟨.frame activation, ⟨width, alignment, []⟩, true, [width]⟩ <;>
    simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at h
  · cases h
  · cases h
    have kept := allocate_objectsKept (fun _ => StorageKind.noConfusion) ha
    exact kept

#print axioms writeSnapshot_objectsKept
#print axioms storeLocal_objectsKept
#print axioms allocateHome_objectsKept

theorem storeLocal_above {m result : Memory} {slot final : LocalSlot} {value : Value}
    {watermark : Nat}
    (above : slot.Above watermark) (h : storeLocal m slot value = .ok (final, result)) :
    final.Above watermark := by
  unfold storeLocal at h
  repeat' first
    | exact above
    | exact True.intro
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

/-- A span holder store into a home at or above `watermark` keeps all memory below it. -/
theorem storeHolder_memory_below {m result : Memory} {home : Reference} {shape : CIL.SpanHolder}
    {bytes : List (BitVec 8)} {view : SpanView} {watermark : Nat}
    (above : watermark ≤ home.allocation)
    (h : storeHolder m home shape bytes view = .ok result) : MemoryBelow watermark m result := by
  obtain ⟨_, _, field, length, written, lengthWritten, -, fieldHome, lengthField, rfl⟩ :=
    storeHolder_cases h
  refine (write_preserves_memory_below _ _ _ _ _ _ above written).trans
    ((write_preserves_memory_below _ _ _ _ _ _ (by rw [lengthField, fieldHome]; exact above)
      lengthWritten).trans
      ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun identity below offset => ?_⟩)
  simp [CIL.Safety.setSlot, show identity ≠ field.allocation by rw [fieldHome]; omega]

theorem storeLocal_memory_below {m result : Memory} {slot final : LocalSlot} {value : Value}
    {watermark : Nat} (above : slot.Above watermark)
    (h : storeLocal m slot value = .ok (final, result)) : MemoryBelow watermark m result := by
  unfold storeLocal at h
  repeat' first
    | contradiction
    | exact .refl _ _
    | solve | exact write_preserves_memory_below _ _ _ _ _ _ above (checkedAt_ok (by assumption))
    | solve | exact writeSnapshot_preserves_memory_below _ _ _ _ _ _ above
                  (checkedAt_ok (by assumption))
    | solve | exact storeHolder_memory_below above (by assumption)
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

theorem formValue_root_valid {m : Memory} {r : ManagedReference} {value : Value}
    (h : formValue m r = .ok value) : (LocalSlot.root (some r)).ReferencesValid m := by
  cases r with
  | null => trivial
  | address r =>
    cases hf : form m r <;>
      simp only [formValue, hf, checkedAt, Except.mapError, Bind.bind, Except.bind,
        Pure.pure, Except.pure] at h
    · cases h
    · have same := form_preserves_provenance _ _ _ hf
      subst_vars
      exact hf

/-- A restricted root retains the same live reference validated at storage. -/
theorem formValue_readOnlyRoot_valid {m : Memory} {r : ManagedReference} {value : Value}
    (formed : formValue m r = .ok value) : (LocalSlot.readOnlyRoot r).ReferencesValid m := by
  cases r <;> exact formValue_root_valid formed

#print axioms formValue_readOnlyRoot_valid

/-- An object slot retains the reference whose object allocation was checked at storage. -/
theorem formObject_slot_valid {m : Memory} {reference : ManagedReference} {value : Value}
    (formed : formObject m reference = .ok value) :
    (LocalSlot.object (some reference)).ReferencesValid m := by
  have same := formObject_returns_input formed
  subst value
  cases reference with
  | null => trivial
  | address r => exact formed

#print axioms formObject_slot_valid

theorem storeLocal_preserves_reference_validity (m result : Memory) (slot final : LocalSlot)
    (value : Value) (hm : m.WellFormed) (valid : slot.ReferencesValid m)
    (h : storeLocal m slot value = .ok (final, result)) : final.ReferencesValid result := by
  have retained := valid.preserve hm (storeLocal_extends_allocations _ _ _ _ _ h)
  unfold storeLocal at h
  repeat' first
    | exact retained
    | solve | exact formValue_root_valid (by assumption)
    | solve | exact formValue_readOnlyRoot_valid (by assumption)
    | solve | exact formObject_slot_valid (by assumption)
    | solve | exact checkedAt_ok (by assumption)
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

/-- The effects of setup, independent of the traversal that produced the homes.
    Conditional fields preserve the original contracts on malformed input memory. -/
structure FrameSetup (activation : Nat) (before after : Memory)
    (slots : List LocalSlot) (owned : List AllocationId) : Prop where
  fresh : FreshOwned before after owned
  allocations : FrameAllocations after activation owned
  below : MemoryBelow before.nextIdentity before after
  registry : after.staticBindings = before.staticBindings
  /-- Frame setup never rebinds a string literal. -/
  literals : after.literals = before.literals
  wellFormed : before.WellFormed → after.WellFormed
  references : before.WellFormed → SlotsReferencesValid after slots
  above : ∀ slot ∈ slots, slot.Above before.nextIdentity
  /-- Frame homes are not objects, so setup leaves the object heap budget untouched. -/
  budget : after.heapBudget = before.heapBudget
  /-- Frame homes are not objects, so setup creates no class instance. -/
  objects : ObjectsKept before after
  /-- Frame setup never changes the stack allocation quota. -/
  stackLimit : after.stackLimit = before.stackLimit

theorem FrameSetup.empty (activation : Nat) (m : Memory) : FrameSetup activation m m [] [] :=
  ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, id,
    by simp [SlotsReferencesValid], by simp, rfl, .refl _, rfl⟩

/-- Compose effects once; clients project their required invariant. -/
theorem FrameSetup.append {activation : Nat} {first middle last : Memory}
    {left right : List LocalSlot} {leftIds rightIds : List AllocationId}
    (a : FrameSetup activation first middle left leftIds)
    (b : FrameSetup activation middle last right rightIds) :
    FrameSetup activation first last (left ++ right) (leftIds ++ rightIds) := by
  refine ⟨a.fresh.trans b.fresh,
    (a.allocations.preserve b.fresh.1 (fun id member => (a.fresh.2 id member).2)).append
      b.allocations,
    a.below.trans (b.below.weaken a.fresh.1.next), b.registry.trans a.registry,
    b.literals.trans a.literals,
    fun hm => b.wellFormed (a.wellFormed hm), ?_, ?_, b.budget.trans a.budget,
    a.objects.trans b.objects, b.stackLimit.trans a.stackLimit⟩
  · intro hm slot member
    rcases List.mem_append.mp member with member | member
    · exact (a.references hm slot member).preserve (a.wellFormed hm) b.fresh.1
    · exact b.references (a.wellFormed hm) slot member
  · intro slot member
    rcases List.mem_append.mp member with member | member
    · exact a.above slot member
    · have bound := b.above slot member
      cases slot with
      | root _ => trivial
      | readOnlyRoot _ => trivial
      | opaque128 _ | methodPointer _ _ | methodTable _ _ => trivial
      | span _ _ _ => trivial
      | array _ _ => trivial
      | object _ => trivial
      | bytes _ _ => exact Nat.le_trans a.fresh.1.next bound

theorem allocateHome_setup {alignment : Nat} (m result : Memory) (activation width : Nat)
    (r : Reference) (kind : CIL.LocalKind)
    (h : allocateHome m activation width alignment = .ok (r, result)) :
    FrameSetup activation m result [.bytes kind r] [r.allocation] := by
  have fresh := allocateHome_fresh _ _ _ _ _ h
  refine ⟨⟨fresh.1, ?_⟩, allocateHome_owned _ _ _ _ _ h,
    allocateHome_preserves_caller_memory _ _ _ _ _ h, ?_, ?_,
    fun hm => allocateHome_preserves_wellFormed _ _ _ _ _ hm h, ?_, ?_, ?_,
    allocateHome_objectsKept h, allocateHome_stackLimit h⟩
  · intro id member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨Nat.le_of_eq fresh.2.1.symm, fresh.2.2⟩
  · unfold allocateHome at h
    cases ha : allocate m ⟨.frame activation, ⟨width, alignment, []⟩, true, [width]⟩ <;>
      simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure,
        Except.pure] at h
    · cases h
    · cases h
      unfold allocate at ha
      repeat' first | rfl | cases ha | split at ha
  · unfold allocateHome at h
    cases ha : allocate m ⟨.frame activation, ⟨width, alignment, []⟩, true, [width]⟩ <;>
      simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure,
        Except.pure] at h
    · cases h
    · cases h
      unfold allocate at ha
      repeat' first | rfl | cases ha | split at ha
  · intro _ slot member
    obtain rfl := List.mem_singleton.mp member
    exact allocateHome_reference_valid _ _ _ _ _ h
  · intro slot member
    obtain rfl := List.mem_singleton.mp member
    exact Nat.le_of_eq fresh.2.1.symm
  · unfold allocateHome at h
    cases ha : allocate m ⟨.frame activation, ⟨width, alignment, []⟩, true, [width]⟩ <;>
      simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure,
        Except.pure] at h
    · cases h
    · cases h
      unfold allocate at ha
      repeat' first | rfl | cases ha | split at ha

theorem FrameSetup.store {activation : Nat} {before home result : Memory}
    {slot final : LocalSlot} {owned : List AllocationId} {value : Value}
    (setup : FrameSetup activation before home [slot] owned)
    (h : storeLocal home slot value = .ok (final, result)) :
    FrameSetup activation before result [final] owned := by
  have ext := storeLocal_extends_allocations _ _ _ _ _ h
  have above := setup.above slot (by simp)
  refine ⟨⟨setup.fresh.1.trans ext, fun id member =>
    ⟨(setup.fresh.2 id member).1, Nat.lt_of_lt_of_le (setup.fresh.2 id member).2 ext.next⟩⟩,
    setup.allocations.preserve ext (fun id member => (setup.fresh.2 id member).2),
    setup.below.trans (storeLocal_memory_below above h),
    (storeLocal_staticBindings h).trans setup.registry,
    (storeLocal_literals h).trans setup.literals,
    fun hm => storeLocal_preserves_wellFormed _ _ _ _ _ (setup.wellFormed hm) h, ?_, ?_,
    (storeLocal_heapBudget h).trans setup.budget,
    setup.objects.trans (storeLocal_objectsKept h), (storeLocal_stackLimit h).trans setup.stackLimit⟩
  · intro hm slot member
    obtain rfl := List.mem_singleton.mp member
    exact storeLocal_preserves_reference_validity _ _ _ _ _ (setup.wellFormed hm)
      (setup.references hm _ (by simp)) h
  · intro slot member
    obtain rfl := List.mem_singleton.mp member
    exact storeLocal_above above h

theorem FrameSetup.root (activation : Nat) (m : Memory) (r : Option ManagedReference)
    (valid : (LocalSlot.root r).ReferencesValid m) : FrameSetup activation m m [.root r] [] :=
  ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, id,
    fun _ slot member => by obtain rfl := List.mem_singleton.mp member; exact valid,
    fun slot member => by obtain rfl := List.mem_singleton.mp member; trivial, rfl, .refl _, rfl⟩

/-- An object local owns no bytes and holds a reference checked against `m`. -/
theorem FrameSetup.object (activation : Nat) (m : Memory) (r : Option ManagedReference)
    (valid : (LocalSlot.object r).ReferencesValid m) :
    FrameSetup activation m m [.object r] [] :=
  ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, id,
    fun _ slot member => by obtain rfl := List.mem_singleton.mp member; exact valid,
    fun slot member => by obtain rfl := List.mem_singleton.mp member; trivial, rfl, .refl _, rfl⟩

theorem makeLocal_setup (m result : Memory) (activation : Nat) (kind : CIL.LocalKind)
    (initial : CIL.Value) (slot : LocalSlot) (owned : List AllocationId)
    (h : makeLocal activation kind initial m = .ok (slot, owned, result)) :
    FrameSetup activation m result [slot] owned := by
  unfold makeLocal at h
  split at h
  · split at h <;> first
      | (solve | cases h)
      | (cases h; exact ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, id,
          by simp [SlotsReferencesValid, LocalSlot.ReferencesValid],
          by simp [LocalSlot.Above], rfl, .refl _, rfl⟩)
  · split at h <;> first
      | (solve | cases h)
      | (cases h; exact ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, id,
          by simp [SlotsReferencesValid, LocalSlot.ReferencesValid],
          by simp [LocalSlot.Above], rfl, .refl _, rfl⟩)
  · rename_i element
    split at h
    · split at h
      · cases h
      rename_i width
      cases h
      refine ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, id, ?_, ?_, rfl,
        .refl _, rfl⟩
      · intro _ entry member
        obtain rfl := List.mem_singleton.mp member
        exact ArrayView.null_valid element m (by simpa using width)
      · intro entry member
        obtain rfl := List.mem_singleton.mp member
        trivial
    · cases h
      exact ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, id,
        by simp [SlotsReferencesValid, LocalSlot.ReferencesValid],
        by simp [LocalSlot.Above], rfl, .refl _, rfl⟩
    · cases h
  · rename_i width writable
    split at h
    · cases h
    · rename_i widthValid
      split at h
      · cases h
        refine ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, id, ?_, ?_,
          rfl, .refl _, rfl⟩
        · intro _ entry member
          obtain rfl := List.mem_singleton.mp member
          simp_all [LocalSlot.ReferencesValid, SpanView.validate, Bind.bind, Except.bind,
            Pure.pure, Except.pure]
        · intro entry member
          obtain rfl := List.mem_singleton.mp member
          trivial
      · cases h
        exact ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, id,
          by simp [SlotsReferencesValid, LocalSlot.ReferencesValid],
          by simp [LocalSlot.Above], rfl, .refl _, rfl⟩
      · cases h
  · split at h
    · cases h; exact .root _ _ _ True.intro
    · cases h; exact .root _ _ _ True.intro
    · cases h
  · split at h
    · cases h; exact .object _ _ _ True.intro
    · cases h; exact .object _ _ _ True.intro
    · cases h
  all_goals
    cases ha : allocateHome m activation (localWidth kind) (localAlignment kind) <;>
      simp only [ha, Bind.bind, Except.bind] at h
    · cases h
    · rename_i home
      obtain ⟨reference, memory⟩ := home
      have setup := allocateHome_setup _ _ _ _ _ kind ha
      split at h
      · simp only [Pure.pure, Except.pure] at h
        cases h; exact setup
      · cases hs : storeLocal memory (.bytes kind reference) (initialHome kind initial) <;>
          simp only [hs, Pure.pure, Except.pure] at h
        · cases h
        · cases h; exact setup.store hs

theorem makeLocals_setup (m result : Memory) (activation : Nat) (kinds : List CIL.LocalKind)
    (initializers : List CIL.Value) (slots : List LocalSlot) (owned : List AllocationId)
    (h : makeLocals activation kinds initializers m = .ok (slots, owned, result)) :
    FrameSetup activation m result slots owned := by
  induction kinds generalizing initializers m slots owned result with
  | nil =>
    cases initializers
    · cases h; exact .empty _ _
    · cases h
  | cons kind kinds ih =>
    cases initializers with
    | nil => cases h
    | cons initial initials =>
      simp only [makeLocals] at h
      cases hl : makeLocal activation kind initial m <;>
        simp only [hl, Bind.bind, Except.bind] at h
      · cases h
      · rename_i home
        obtain ⟨slot, ids, memory⟩ := home
        cases hr : makeLocals activation kinds initials memory <;>
          simp only [hr, Pure.pure, Except.pure] at h
        · cases h
        · rename_i rest
          obtain ⟨rest, other, final⟩ := rest
          cases h
          exact (makeLocal_setup _ _ _ _ _ _ _ hl).append (ih memory final initials rest other hr)

theorem FrameSetup.opaque128 (activation : Nat) (m : Memory) (value : Option Opaque128Value) :
    FrameSetup activation m m [.opaque128 value] [] :=
  ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, id,
    fun _ slot member => by obtain rfl := List.mem_singleton.mp member; trivial,
    fun slot member => by obtain rfl := List.mem_singleton.mp member; trivial, rfl, .refl _, rfl⟩

theorem makeOpaque128_setup (m result : Memory) (activation : Nat) (initial : CIL.Value)
    (slot : LocalSlot) (owned : List AllocationId)
    (h : makeOpaque128 initial m = .ok (slot, owned, result)) :
    FrameSetup activation m result [slot] owned := by
  cases initial with
  | v128 bits =>
    change Except.ok (LocalSlot.opaque128 (some (.known bits)), [], m) =
      .ok (slot, owned, result) at h
    cases h
    exact FrameSetup.opaque128 activation m _
  | unmodeled =>
    change Except.ok (LocalSlot.opaque128 none, [], m) = .ok (slot, owned, result) at h
    cases h
    exact FrameSetup.opaque128 activation m _
  | _ => cases h

theorem makeSelectedLocalsFrom_setup (m result : Memory) (activation : Nat) (indices : List Nat)
    (index : Nat) (kinds : List CIL.LocalKind) (initializers : List CIL.Value)
    (slots : List LocalSlot) (owned : List AllocationId)
    (h : makeSelectedLocalsFrom activation indices index kinds initializers m =
      .ok (slots, owned, result)) :
    FrameSetup activation m result slots owned := by
  induction kinds generalizing index initializers m slots owned result with
  | nil =>
    cases initializers
    · cases h; exact .empty _ _
    · cases h
  | cons kind kinds ih =>
    cases initializers with
    | nil => cases h
    | cons initial initials =>
      simp only [makeSelectedLocalsFrom] at h
      have finish (first : ExecutionResult (LocalSlot × List AllocationId × Memory))
          (setup : ∀ slot ids memory, first = .ok (slot, ids, memory) →
            FrameSetup activation m memory [slot] ids)
          (bound : (do
            let (slot, ids, memory) ← first
            let (rest, other, final) ←
              makeSelectedLocalsFrom activation indices (index + 1) kinds initials memory
            pure (slot :: rest, ids ++ other, final)) = .ok (slots, owned, result)) :
          FrameSetup activation m result slots owned := by
        cases hl : first <;> simp only [hl, Bind.bind, Except.bind] at bound
        · cases bound
        · rename_i home
          obtain ⟨slot, ids, memory⟩ := home
          cases hr : makeSelectedLocalsFrom activation indices (index + 1) kinds initials memory <;>
            simp only [hr, Pure.pure, Except.pure] at bound
          · cases bound
          · rename_i rest
            obtain ⟨rest, other, final⟩ := rest
            cases bound
            exact (setup slot ids memory hl).append
              (ih memory final (index + 1) initials rest other hr)
      split at h
      · split at h
        · exact finish (makeOpaque128 initial m) (fun slot ids memory bound =>
            makeOpaque128_setup _ _ _ _ _ _ bound) h
        · cases h
      · exact finish (makeLocal activation kind initial m) (fun slot ids memory bound =>
          makeLocal_setup _ _ _ _ _ _ _ bound) h

theorem makeSelectedLocals_setup (m result : Memory) (activation : Nat) (indices : List Nat)
    (kinds : List CIL.LocalKind) (initializers : List CIL.Value) (slots : List LocalSlot)
    (owned : List AllocationId)
    (h : makeSelectedLocals activation indices kinds initializers m = .ok (slots, owned, result)) :
    FrameSetup activation m result slots owned := by
  unfold makeSelectedLocals at h
  split at h
  · exact makeLocals_setup _ _ _ _ _ _ _ h
  · exact makeSelectedLocalsFrom_setup _ _ _ _ _ _ _ _ _ h

theorem makeParameterHomes_setup (m result : Memory) (activation : Nat)
    (parameters : List (Nat × CIL.LocalKind)) (args : List Value)
    (homes : List (Nat × LocalSlot)) (owned : List AllocationId)
    (h : makeParameterHomes activation parameters args m = .ok (homes, owned, result)) :
    FrameSetup activation m result (homes.map Prod.snd) owned := by
  induction parameters generalizing m homes owned result with
  | nil => cases h; exact .empty _ _
  | cons parameter parameters ih =>
    obtain ⟨index, kind⟩ := parameter
    simp only [makeParameterHomes] at h
    split at h
    · rename_i value argument
      cases hl : makeLocal activation kind .unmodeled m <;>
        simp only [hl, Bind.bind, Except.bind] at h
      · cases h
      · rename_i made
        obtain ⟨slot, ids, memory⟩ := made
        cases hs : storeLocal memory slot value <;> simp only [hs] at h
        · cases h
        · rename_i stored
          obtain ⟨slot', memory'⟩ := stored
          have first := (makeLocal_setup _ _ _ _ _ _ _ hl).store hs
          cases hr : makeParameterHomes activation parameters args memory' <;>
            simp only [hr, Pure.pure, Except.pure] at h
          · cases h
          · rename_i remaining
            obtain ⟨rest, other, final⟩ := remaining
            cases h
            exact first.append (ih memory' final rest other hr)
    · cases h

/-- Everything `enterFrame` guarantees about the memory it returns and the frame's slots. -/
theorem enterFrame_setup (body : CIL.Method) (args : List Value) (m result : Memory)
    (frame : Frame) (h : enterFrame body args m = .ok (frame, result)) :
    FrameSetup frame.activation m result frame.locals frame.owned := by
  simp only [enterFrame] at h
  cases hl : makeSelectedLocals m.nextIdentity body.opaqueVectorLocals body.localKinds
      body.locals m <;>
    simp only [hl, Bind.bind, Except.bind] at h
  · cases h
  · rename_i locals
    obtain ⟨slots, owned, memory⟩ := locals
    cases hp : makeParameterHomes m.nextIdentity body.parameterHomes args memory <;>
      simp only [hp, Pure.pure, Except.pure] at h
    · cases h
    · rename_i parameters
      obtain ⟨parameters, ids, final⟩ := parameters
      cases h
      exact (makeSelectedLocals_setup _ _ _ _ _ _ _ _ hl).append
        (makeParameterHomes_setup _ _ _ _ _ _ _ hp)

/-- Entering a frame charges nothing to the object heap budget, so a caller's grant reaches the
    callee's first `newobj` whole. -/
theorem enterFrame_heapBudget {body : CIL.Method} {args : List Value} {m result : Memory}
    {frame : Frame} (h : enterFrame body args m = .ok (frame, result)) :
    result.heapBudget = m.heapBudget :=
  (enterFrame_setup _ _ _ _ _ h).budget

/-- Entering a frame creates no class instance. -/
theorem enterFrame_objectsKept {body : CIL.Method} {args : List Value} {m result : Memory}
    {frame : Frame} (h : enterFrame body args m = .ok (frame, result)) : ObjectsKept m result :=
  (enterFrame_setup _ _ _ _ _ h).objects

#print axioms enterFrame_heapBudget
#print axioms enterFrame_objectsKept
#print axioms makeLocal_setup
#print axioms makeLocals_setup
#print axioms makeParameterHomes_setup
#print axioms enterFrame_setup

theorem makeLocal_preserves_wellFormed (m result : Memory) (activation : Nat)
    (kind : CIL.LocalKind) (initial : CIL.Value) (slot : LocalSlot) (owned : List AllocationId)
    (hm : m.WellFormed) (h : makeLocal activation kind initial m = .ok (slot, owned, result)) :
    result.WellFormed := by
  exact (makeLocal_setup _ _ _ _ _ _ _ h).wellFormed hm

theorem makeLocals_preserves_wellFormed (m result : Memory) (activation : Nat)
    (kinds : List CIL.LocalKind) (initializers : List CIL.Value)
    (slots : List LocalSlot) (owned : List AllocationId) (hm : m.WellFormed)
    (h : makeLocals activation kinds initializers m = .ok (slots, owned, result)) :
    result.WellFormed := by
  exact (makeLocals_setup _ _ _ _ _ _ _ h).wellFormed hm

#print axioms makeLocal_preserves_wellFormed
#print axioms makeLocals_preserves_wellFormed

theorem enterFrame_preserves_wellFormed (body : CIL.Method) (args : List Value)
    (m result : Memory) (frame : Frame) (hm : m.WellFormed)
    (h : enterFrame body args m = .ok (frame, result)) : result.WellFormed := by
  exact (enterFrame_setup _ _ _ _ _ h).wellFormed hm

#print axioms enterFrame_preserves_wellFormed

end CIL.Safety
