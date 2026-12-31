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

theorem allocateHome_fresh {alignment : Nat} {reserved : List (Nat × Nat)}
    (m result : Memory) (activation width : Nat)
    (r : Reference)
    (h : allocateHome m activation width alignment reserved = .ok (r, result)) :
    AllocationExtension m result ∧ r.allocation = m.nextIdentity ∧
      r.allocation < result.nextIdentity := by
  unfold allocateHome at h
  cases ha : allocate m ⟨.frame activation, ⟨width, alignment, reserved⟩, true, [width]⟩ <;>
    simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at h
  · cases h
  · rename_i home
    obtain ⟨id, memory⟩ := home
    cases h
    have ext := allocate_extends_allocations _ _ _ _ ha
    have ids := allocation_identity_fresh _ _ _ _ ha
    exact ⟨⟨ext.next, ext.lookup⟩, ids.1, by rw [ids.1, ids.2]; exact Nat.lt_succ_self _⟩

/-- A holder store keeps every allocation. -/
theorem storeHolder_extends_allocations {m result : Memory} {home : Reference} {size : Nat}
    {field : SpanField} {bytes : HolderBytes} {view : SpanView}
    (stored : storeHolder m home size field bytes view = .ok result) :
    AllocationExtension m result := by
  obtain ⟨_, _, front, back, assigned⟩ := storeHolder_cases stored
  exact (writeSnapshot_extends_allocations _ _ _ _ _ front).trans
    ((writeSnapshot_extends_allocations _ _ _ _ _ back).trans (storeSpanField_extension assigned))
#print axioms storeHolder_extends_allocations

/-- What storing one local does to memory: nothing, or one successful write to the slot's home. -/
private inductive LocalStoreEffect (m : Memory) : LocalSlot → Memory → Prop where
  | unchanged {slot} : LocalStoreEffect m slot m
  | holder {size : Fin (2 ^ 64)} {spans home field bytes view result}
      (stored : storeHolder m home size field bytes view = .ok result) :
      LocalStoreEffect m (.structWithSpans size spans home) result
  | write {kind home bytes alignment result}
      (stored : write m home bytes alignment = .ok result) :
      LocalStoreEffect m (.bytes kind home) result
  | snapshot {kind home bytes alignment result}
      (stored : writeSnapshot m home bytes alignment = .ok result) :
      LocalStoreEffect m (.bytes kind home) result

/-- Every successful local store has a `LocalStoreEffect`, so the preservation lemmas below need
    not walk the slot and value cases again. -/
private theorem storeLocal_effect {m result : Memory} {slot final : LocalSlot} {value : Value}
    (h : storeLocal m slot value = .ok (final, result)) : LocalStoreEffect m slot result := by
  unfold storeLocal at h
  repeat' first
    | contradiction
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  all_goals first
    | exact .unchanged
    | exact .holder (by assumption)
    | exact .write (checkedAt_ok (by assumption))
    | exact .snapshot (checkedAt_ok (by assumption))
#print axioms storeLocal_effect

theorem storeLocal_extends_allocations (m result : Memory) (slot final : LocalSlot)
    (value : Value) (h : storeLocal m slot value = .ok (final, result)) :
    AllocationExtension m result := by
  cases storeLocal_effect h with
  | unchanged => exact .refl m
  | holder stored => exact storeHolder_extends_allocations stored
  | write stored => exact write_extends_allocations _ _ _ _ _ stored
  | snapshot stored => exact writeSnapshot_extends_allocations _ _ _ _ _ stored
#print axioms storeLocal_extends_allocations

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

theorem allocateHome_owned {alignment : Nat} {reserved : List (Nat × Nat)}
    (m result : Memory) (activation width : Nat)
    (r : Reference)
    (h : allocateHome m activation width alignment reserved = .ok (r, result)) :
    FrameAllocations result activation [r.allocation] := by
  unfold allocateHome at h
  cases ha : allocate m ⟨.frame activation, ⟨width, alignment, reserved⟩, true, [width]⟩ <;>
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

theorem allocateHome_preserves_caller_memory {alignment : Nat} {reserved : List (Nat × Nat)}
    (m result : Memory)
    (activation width : Nat) (r : Reference)
    (h : allocateHome m activation width alignment reserved = .ok (r, result)) :
    MemoryBelow m.nextIdentity m result := by
  unfold allocateHome at h
  cases ha : allocate m ⟨.frame activation, ⟨width, alignment, reserved⟩, true, [width]⟩ <;>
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

/-- Roots and spans retain checked references and extents; byte and struct slots name live
    storage. -/
def LocalSlot.ReferencesValid (m : Memory) : LocalSlot → Prop
  | .methodPointer .. | .methodTable .. => True
  | .root none | .root (some .null) | .readOnlyRoot .null | .opaque128 _ => True
  | .object none | .object (some .null) => True
  | .object (some (.address r)) => formObject m (.address r) = .ok (.object (.address r))
  | .root (some (.address r)) | .readOnlyRoot (.address r) | .bytes _ r
  | .structWithSpans _ _ r => form m r = .ok r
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
  | bytes _ r | structWithSpans _ _ r => exact ext.preserves_reference hm r r valid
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

theorem allocateHome_reference_valid {alignment : Nat} {reserved : List (Nat × Nat)}
    (m result : Memory)
    (activation width : Nat) (r : Reference)
    (h : allocateHome m activation width alignment reserved = .ok (r, result)) :
    form result r = .ok r := by
  unfold allocateHome at h
  cases ha : allocate m ⟨.frame activation, ⟨width, alignment, reserved⟩, true, [width]⟩ <;>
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

/-- Byte and struct homes are allocated after the entry watermark; roots do not own bytes. -/
def LocalSlot.Above (watermark : Nat) : LocalSlot → Prop
  | .root _ | .readOnlyRoot _ | .opaque128 _ | .span .. | .array ..
  | .methodPointer .. | .methodTable .. | .object _ => True
  | .bytes _ r | .structWithSpans _ _ r => watermark ≤ r.allocation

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

/-- A holder store preserves the static registry. -/
theorem storeHolder_staticBindings {m result : Memory} {home : Reference} {size : Nat}
    {field : SpanField} {bytes : HolderBytes} {view : SpanView}
    (stored : storeHolder m home size field bytes view = .ok result) :
    result.staticBindings = m.staticBindings := by
  obtain ⟨_, _, front, back, assigned⟩ := storeHolder_cases stored
  obtain ⟨-, rfl⟩ := storeSpanField_ok assigned
  exact (writeSnapshot_staticBindings back).trans (writeSnapshot_staticBindings front)
#print axioms storeHolder_staticBindings

theorem storeLocal_staticBindings {m result : Memory} {slot final : LocalSlot} {value : Value}
    (h : storeLocal m slot value = .ok (final, result)) :
    result.staticBindings = m.staticBindings := by
  cases storeLocal_effect h with
  | unchanged => exact rfl
  | holder stored => exact storeHolder_staticBindings stored
  | write stored => exact write_staticBindings stored
  | snapshot stored => exact writeSnapshot_staticBindings stored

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

/-- A holder store preserves the stack quota. -/
theorem storeHolder_stackLimit {m result : Memory} {home : Reference} {size : Nat}
    {field : SpanField} {bytes : HolderBytes} {view : SpanView}
    (stored : storeHolder m home size field bytes view = .ok result) :
    result.stackLimit = m.stackLimit := by
  obtain ⟨_, _, front, back, assigned⟩ := storeHolder_cases stored
  obtain ⟨-, rfl⟩ := storeSpanField_ok assigned
  exact (writeSnapshot_stackLimit back).trans (writeSnapshot_stackLimit front)
#print axioms storeHolder_stackLimit

/-- Storing a local leaves the stack allocation quota unchanged. -/
theorem storeLocal_stackLimit {m result : Memory} {slot final : LocalSlot} {value : Value}
    (h : storeLocal m slot value = .ok (final, result)) :
    result.stackLimit = m.stackLimit := by
  cases storeLocal_effect h with
  | unchanged => exact rfl
  | holder stored => exact storeHolder_stackLimit stored
  | write stored => exact write_stackLimit stored
  | snapshot stored => exact writeSnapshot_stackLimit stored

/-- An allocation leaves the stack allocation quota unchanged. -/
theorem allocate_stackLimit {source target : Memory} {descriptor : Allocation}
    {identity : AllocationId} (allocated : allocate source descriptor = .ok (identity, target)) :
    target.stackLimit = source.stackLimit := by
  unfold allocate at allocated
  repeat' first | cases allocated | split at allocated
  rfl

/-- Allocating a frame home leaves the stack allocation quota unchanged. -/
theorem allocateHome_stackLimit {source target : Memory} {activation width alignment : Nat}
    {reserved : List (Nat × Nat)} {reference : Reference}
    (allocated : allocateHome source activation width alignment reserved = .ok (reference, target)) :
    target.stackLimit = source.stackLimit := by
  unfold allocateHome at allocated
  cases ha : allocate source ⟨.frame activation, ⟨width, alignment, reserved⟩, true, [width]⟩ <;>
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

/-- A holder store preserves the heap budget. -/
theorem storeHolder_heapBudget {m result : Memory} {home : Reference} {size : Nat}
    {field : SpanField} {bytes : HolderBytes} {view : SpanView}
    (stored : storeHolder m home size field bytes view = .ok result) :
    result.heapBudget = m.heapBudget := by
  obtain ⟨_, _, front, back, assigned⟩ := storeHolder_cases stored
  obtain ⟨-, rfl⟩ := storeSpanField_ok assigned
  exact (writeSnapshot_heapBudget back).trans (writeSnapshot_heapBudget front)
#print axioms storeHolder_heapBudget

/-- Storing a local charges nothing to the object heap budget. -/
theorem storeLocal_heapBudget {m result : Memory} {slot final : LocalSlot} {value : Value}
    (h : storeLocal m slot value = .ok (final, result)) :
    result.heapBudget = m.heapBudget := by
  cases storeLocal_effect h with
  | unchanged => exact rfl
  | holder stored => exact storeHolder_heapBudget stored
  | write stored => exact write_heapBudget stored
  | snapshot stored => exact writeSnapshot_heapBudget stored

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

/-- A holder store preserves literal bindings. -/
theorem storeHolder_literals {m result : Memory} {home : Reference} {size : Nat}
    {field : SpanField} {bytes : HolderBytes} {view : SpanView}
    (stored : storeHolder m home size field bytes view = .ok result) :
    result.literals = m.literals := by
  obtain ⟨_, _, front, back, assigned⟩ := storeHolder_cases stored
  obtain ⟨-, rfl⟩ := storeSpanField_ok assigned
  exact (writeSnapshot_literals back).trans (writeSnapshot_literals front)
#print axioms storeHolder_literals

/-- Storing a local never rebinds a string literal. -/
theorem storeLocal_literals {m result : Memory} {slot final : LocalSlot} {value : Value}
    (h : storeLocal m slot value = .ok (final, result)) :
    result.literals = m.literals := by
  cases storeLocal_effect h with
  | unchanged => exact rfl
  | holder stored => exact storeHolder_literals stored
  | write stored => exact write_literals stored
  | snapshot stored => exact writeSnapshot_literals stored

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

/-- A holder store leaves the class instances unchanged. -/
theorem storeHolder_objectsKept {m result : Memory} {home : Reference} {size : Nat}
    {field : SpanField} {bytes : HolderBytes} {view : SpanView}
    (stored : storeHolder m home size field bytes view = .ok result) :
    ObjectsKept m result := by
  obtain ⟨_, _, front, back, assigned⟩ := storeHolder_cases stored
  obtain ⟨-, rfl⟩ := storeSpanField_ok assigned
  exact (writeSnapshot_objectsKept front).trans
    ((writeSnapshot_objectsKept back).trans (.of_allocations rfl))
#print axioms storeHolder_objectsKept

/-- Storing a local creates no class instance. -/
theorem storeLocal_objectsKept {m result : Memory} {slot final : LocalSlot} {value : Value}
    (h : storeLocal m slot value = .ok (final, result)) : ObjectsKept m result := by
  cases storeLocal_effect h with
  | unchanged => exact .refl _
  | holder stored => exact storeHolder_objectsKept stored
  | write stored => exact write_objectsKept stored
  | snapshot stored => exact writeSnapshot_objectsKept stored

/-- A frame home is not an object, so allocating one creates no class instance. -/
theorem allocateHome_objectsKept {alignment : Nat} {reserved : List (Nat × Nat)}
    {m result : Memory} {activation width : Nat}
    {r : Reference} (h : allocateHome m activation width alignment reserved = .ok (r, result)) :
    ObjectsKept m result := by
  unfold allocateHome at h
  cases ha : allocate m ⟨.frame activation, ⟨width, alignment, reserved⟩, true, [width]⟩ <;>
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

/-- A holder store affects only the allocation that owns the field. -/
theorem storeHolder_memory_below {m result : Memory} {home : Reference} {size : Nat}
    {field : SpanField} {bytes : HolderBytes} {view : SpanView}
    {watermark : Nat} (above : watermark ≤ home.allocation)
    (stored : storeHolder m home size field bytes view = .ok result) :
    MemoryBelow watermark m result := by
  obtain ⟨_, second, front, back, assigned⟩ := storeHolder_cases stored
  obtain ⟨-, rfl⟩ := storeSpanField_ok assigned
  apply (writeSnapshot_preserves_memory_below _ _ _ _ _ _ above front).trans
  let suffix := { home with offset := home.offset + (field.offset + spanFieldSize) }
  apply (writeSnapshot_preserves_memory_below _ _ suffix _ _ _ above back).trans
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, fun _ _ => rfl⟩
  · intro id old offset
    have different := Nat.ne_of_lt (Nat.lt_of_lt_of_le old above)
    simp [spanFieldWrite, setSlot, different]
  · intro id old offset writing
    have different := Nat.ne_of_lt (Nat.lt_of_lt_of_le old above)
    let address := { home with offset := home.offset + field.offset }
    let saved := setSlot second address view.reference
    change permitted { saved with views := writeViews saved address spanFieldSize }
      writing ⟨id, offset⟩ = _
    rw [writeViews_permitted]
    simp [permitted, viewContains, saved, address, setSlot, Ne.symm different]
  · intro id old offset
    have different := Nat.ne_of_lt (Nat.lt_of_lt_of_le old above)
    simp [spanFieldWrite, setSlot, different]
#print axioms storeHolder_memory_below

theorem storeLocal_memory_below {m result : Memory} {slot final : LocalSlot} {value : Value}
    {watermark : Nat} (above : slot.Above watermark)
    (h : storeLocal m slot value = .ok (final, result)) : MemoryBelow watermark m result := by
  cases storeLocal_effect h with
  | unchanged => exact .refl _ _
  | holder stored => exact storeHolder_memory_below above stored
  | write stored => exact write_preserves_memory_below _ _ _ _ _ _ above stored
  | snapshot stored => exact writeSnapshot_preserves_memory_below _ _ _ _ _ _ above stored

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

/-- Closes `activation ≤ memory.nextIdentity` when the activation is the counter itself, its
    predecessor or a hypothesis, as for the homes `enterFrame` and its parts allocate. -/
macro "cil_activation_issued" : tactic =>
  `(tactic| first
    | exact Nat.le_refl _
    | exact Nat.le_succ _
    | exact Nat.zero_le _
    | assumption
    | omega)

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
  /-- Setup keeps memory well formed when its homes' activation is issued. -/
  wellFormed : before.WellFormed →
    (issued : activation ≤ before.nextIdentity := by cil_activation_issued) → after.WellFormed
  /-- Setup's slots name valid storage when its homes' activation is issued. -/
  references : before.WellFormed →
    (issued : activation ≤ before.nextIdentity := by cil_activation_issued) →
      SlotsReferencesValid after slots
  above : ∀ slot ∈ slots, slot.Above before.nextIdentity
  /-- Frame homes are not objects, so setup leaves the object heap budget untouched. -/
  budget : after.heapBudget = before.heapBudget
  /-- Frame homes are not objects, so setup creates no class instance. -/
  objects : ObjectsKept before after
  /-- Frame setup never changes the stack allocation quota. -/
  stackLimit : after.stackLimit = before.stackLimit

theorem FrameSetup.empty (activation : Nat) (m : Memory) : FrameSetup activation m m [] [] :=
  ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, fun hm _ => hm,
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
    fun hm issued => b.wellFormed (a.wellFormed hm issued) (Nat.le_trans issued a.fresh.1.next),
    ?_, ?_, b.budget.trans a.budget, a.objects.trans b.objects, b.stackLimit.trans a.stackLimit⟩
  · intro hm issued slot member
    rcases List.mem_append.mp member with member | member
    · exact (a.references hm issued slot member).preserve (a.wellFormed hm issued) b.fresh.1
    · exact b.references (a.wellFormed hm issued) (Nat.le_trans issued a.fresh.1.next) slot member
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
      | bytes _ _ | structWithSpans _ _ _ => exact Nat.le_trans a.fresh.1.next bound

theorem allocateHome_setup {alignment : Nat} {reserved : List (Nat × Nat)}
    (m result : Memory) (activation width : Nat)
    (r : Reference) (kind : CIL.LocalKind)
    (h : allocateHome m activation width alignment reserved = .ok (r, result)) :
    FrameSetup activation m result [.bytes kind r] [r.allocation] := by
  have fresh := allocateHome_fresh _ _ _ _ _ h
  refine ⟨⟨fresh.1, ?_⟩, allocateHome_owned _ _ _ _ _ h,
    allocateHome_preserves_caller_memory _ _ _ _ _ h, ?_, ?_,
    fun hm issued => allocateHome_preserves_wellFormed _ _ _ _ _ hm h issued, ?_, ?_, ?_,
    allocateHome_objectsKept h, allocateHome_stackLimit h⟩
  · intro id member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨Nat.le_of_eq fresh.2.1.symm, fresh.2.2⟩
  · unfold allocateHome at h
    cases ha :
        allocate m ⟨.frame activation, ⟨width, alignment, reserved⟩, true, [width]⟩ <;>
      simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure,
        Except.pure] at h
    · cases h
    · cases h
      unfold allocate at ha
      repeat' first | rfl | cases ha | split at ha
  · unfold allocateHome at h
    cases ha :
        allocate m ⟨.frame activation, ⟨width, alignment, reserved⟩, true, [width]⟩ <;>
      simp only [ha, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure,
        Except.pure] at h
    · cases h
    · cases h
      unfold allocate at ha
      repeat' first | rfl | cases ha | split at ha
  · intro _ _ slot member
    obtain rfl := List.mem_singleton.mp member
    exact allocateHome_reference_valid _ _ _ _ _ h
  · intro slot member
    obtain rfl := List.mem_singleton.mp member
    exact Nat.le_of_eq fresh.2.1.symm
  · unfold allocateHome at h
    cases ha :
        allocate m ⟨.frame activation, ⟨width, alignment, reserved⟩, true, [width]⟩ <;>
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
    fun hm issued => storeLocal_preserves_wellFormed _ _ _ _ _ (setup.wellFormed hm issued) h,
    ?_, ?_,
    (storeLocal_heapBudget h).trans setup.budget,
    setup.objects.trans (storeLocal_objectsKept h), (storeLocal_stackLimit h).trans setup.stackLimit⟩
  · intro hm issued slot member
    obtain rfl := List.mem_singleton.mp member
    exact storeLocal_preserves_reference_validity _ _ _ _ _ (setup.wellFormed hm issued)
      (setup.references hm issued _ (by simp)) h
  · intro slot member
    obtain rfl := List.mem_singleton.mp member
    exact storeLocal_above above h

/-- Creating the bytes of a struct home that setup allocated keeps every setup effect. -/
theorem FrameSetup.initStructHome {activation : Nat} {before home : Memory}
    {kind : CIL.LocalKind} {reference : Reference} {owned : List AllocationId} (size : Nat)
    (spans : List CIL.SpanField) (zero : Bool)
    (setup : FrameSetup activation before home [.bytes kind reference] owned) :
    FrameSetup activation before (initStructHome home reference size spans zero)
      [.bytes kind reference] owned := by
  have extended := initStructHome_extension home reference size spans zero
  exact ⟨⟨setup.fresh.1.trans extended, fun id member => setup.fresh.2 id member⟩,
    fun id member => setup.allocations id member,
    setup.below.trans (initStructHome_memory_below
      (by simpa [LocalSlot.Above] using setup.above (.bytes kind reference) (by simp))),
    setup.registry, setup.literals,
    fun formed issued => initStructHome_wellFormed (setup.wellFormed formed issued),
    fun formed issued slot member => (setup.references formed issued slot member).preserve
      (setup.wellFormed formed issued) extended,
    setup.above, setup.budget,
    (fun id allocation type found isObject => setup.objects id allocation type found isObject),
    setup.stackLimit⟩
#print axioms FrameSetup.initStructHome

/-- A struct home's setup facts are those of a byte home at the same reference. -/
theorem FrameSetup.structHome {activation : Nat} {before after : Memory} {kind : CIL.LocalKind}
    {reference : Reference} {owned : List AllocationId} (size : Fin (2^64))
    (spans : List CIL.SpanField)
    (setup : FrameSetup activation before after [.bytes kind reference] owned) :
    FrameSetup activation before after [.structWithSpans size spans reference] owned :=
  { setup with
    references := fun formed issued slot member => by
      obtain rfl := List.mem_singleton.mp member
      exact setup.references formed issued (.bytes kind reference) (List.mem_singleton_self _)
    above := fun slot member => by
      obtain rfl := List.mem_singleton.mp member
      exact setup.above (.bytes kind reference) (List.mem_singleton_self _) }
#print axioms FrameSetup.structHome

theorem FrameSetup.root (activation : Nat) (m : Memory) (r : Option ManagedReference)
    (valid : (LocalSlot.root r).ReferencesValid m) : FrameSetup activation m m [.root r] [] :=
  ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, fun hm _ => hm,
    fun _ _ slot member => by obtain rfl := List.mem_singleton.mp member; exact valid,
    fun slot member => by obtain rfl := List.mem_singleton.mp member; trivial, rfl, .refl _, rfl⟩

/-- An object local owns no bytes and holds a reference checked against `m`. -/
theorem FrameSetup.object (activation : Nat) (m : Memory) (r : Option ManagedReference)
    (valid : (LocalSlot.object r).ReferencesValid m) :
    FrameSetup activation m m [.object r] [] :=
  ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, fun hm _ => hm,
    fun _ _ slot member => by obtain rfl := List.mem_singleton.mp member; exact valid,
    fun slot member => by obtain rfl := List.mem_singleton.mp member; trivial, rfl, .refl _, rfl⟩

theorem makeLocal_setup (m result : Memory) (activation : Nat) (kind : CIL.LocalKind)
    (initial : CIL.Value) (slot : LocalSlot) (owned : List AllocationId)
    (h : makeLocal activation kind initial m = .ok (slot, owned, result)) :
    FrameSetup activation m result [slot] owned := by
  unfold makeLocal at h
  split at h
  · split at h <;> first
      | (solve | cases h)
      | (cases h; exact ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl,
          fun hm _ => hm, by simp [SlotsReferencesValid, LocalSlot.ReferencesValid],
          by simp [LocalSlot.Above], rfl, .refl _, rfl⟩)
  · split at h <;> first
      | (solve | cases h)
      | (cases h; exact ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl,
          fun hm _ => hm, by simp [SlotsReferencesValid, LocalSlot.ReferencesValid],
          by simp [LocalSlot.Above], rfl, .refl _, rfl⟩)
  · rename_i element
    split at h
    · split at h
      · cases h
      rename_i width
      cases h
      refine ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, fun hm _ => hm,
        ?_, ?_, rfl, .refl _, rfl⟩
      · intro _ _ entry member
        obtain rfl := List.mem_singleton.mp member
        exact ArrayView.null_valid element m (by simpa using width)
      · intro entry member
        obtain rfl := List.mem_singleton.mp member
        trivial
    · cases h
      exact ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, fun hm _ => hm,
        by simp [SlotsReferencesValid, LocalSlot.ReferencesValid],
        by simp [LocalSlot.Above], rfl, .refl _, rfl⟩
    · cases h
  · rename_i width writable
    split at h
    · cases h
    · rename_i widthValid
      split at h
      · cases h
        refine ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl,
          fun hm _ => hm, ?_, ?_, rfl, .refl _, rfl⟩
        · intro _ _ entry member
          obtain rfl := List.mem_singleton.mp member
          simp_all [LocalSlot.ReferencesValid, SpanView.validate, Bind.bind, Except.bind,
            Pure.pure, Except.pure]
        · intro entry member
          obtain rfl := List.mem_singleton.mp member
          trivial
      · cases h
        exact ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, fun hm _ => hm,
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
  · rename_i size spans
    cases ha : allocateHome m activation size (localAlignment (.structWithSpans size spans))
        (spans.map CIL.SpanField.slot) <;> simp only [ha, Bind.bind, Except.bind] at h
    · cases h
    · rename_i home
      obtain ⟨reference, memory⟩ := home
      have setup := allocateHome_setup _ _ _ _ _ (.structWithSpans size spans) ha
      split at h
      · cases h; exact (setup.initStructHome _ _ _).structHome size spans
      · split at h
        · cases h; exact (setup.initStructHome _ _ _).structHome size spans
        · cases h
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
      · cases hs : storeLocal memory (.bytes kind reference) (.scalar initial) <;>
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
  ⟨⟨.refl _, by simp⟩, by simp [FrameAllocations], .refl _ _, rfl, rfl, fun hm _ => hm,
    fun _ _ slot member => by obtain rfl := List.mem_singleton.mp member; trivial,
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

/-- Issuing an activation identity keeps frame labels issued. -/
theorem Memory.FrameLabelsBounded.enterActivation {memory : Memory}
    (bounded : memory.FrameLabelsBounded) : memory.enterActivation.FrameLabelsBounded :=
  bounded.mono (fun _ => rfl) (Nat.le_succ _)
#print axioms Memory.FrameLabelsBounded.enterActivation

/-- Issuing a frame identity preserves every caller allocation and creates no local homes. -/
theorem Memory.enterActivation_setup (m : Memory) :
    FrameSetup m.nextIdentity m m.enterActivation [] [] := by
  have grows := Nat.le_succ m.nextIdentity
  refine ⟨⟨⟨grows, fun _ _ => rfl⟩, by simp⟩, by simp [FrameAllocations],
    ⟨fun _ _ => rfl, ?_, fun _ _ _ _ => rfl, ?_, fun _ _ => rfl⟩, rfl, rfl, ?_,
    by simp [SlotsReferencesValid], by simp, rfl, fun _ a _ present kind => ⟨a, present, kind⟩, rfl⟩
  · intro id bound offset
    simp [Memory.enterActivation, Nat.ne_of_lt bound]
  · intro id bound offset
    simp [Memory.enterActivation, Nat.ne_of_lt bound]
  · intro formed _
    refine ⟨fun id a found => ⟨Nat.lt_of_lt_of_le (formed.allocations id a found).1 grows,
      (formed.allocations id a found).2⟩, ?_, formed.views, formed.pools.mono grows,
      fun id state held => Nat.lt_of_lt_of_le (formed.collections id state held) grows,
      formed.frameLabels.enterActivation⟩
    intro id offset ref held
    change (if _ then ManagedReference.null else m.slots id offset) = _ at held
    split at held
    · cases held
    · exact Nat.lt_of_lt_of_le (formed.slots id offset ref held) grows
#print axioms Memory.enterActivation_setup

/-- The frame `enterFrame` builds carries the identity the caller's counter held. -/
theorem enterFrame_activation {body : CIL.Method} {args : List Value} {m result : Memory}
    {frame : Frame} (h : enterFrame body args m = .ok (frame, result)) :
    frame.activation = m.nextIdentity := by
  simp only [enterFrame] at h
  cases hl : makeSelectedLocals m.nextIdentity body.opaqueVectorLocals body.localKinds
      body.locals m.enterActivation <;>
    simp only [hl, Bind.bind, Except.bind] at h
  · cases h
  · rename_i locals
    obtain ⟨slots, owned, memory⟩ := locals
    cases hp : makeParameterHomes m.nextIdentity body.parameterHomes args memory <;>
      simp only [hp, Pure.pure, Except.pure] at h
    · cases h
    · cases h
      rfl
#print axioms enterFrame_activation

/-- Everything `enterFrame` guarantees about the memory it returns and the frame's slots. -/
theorem enterFrame_setup (body : CIL.Method) (args : List Value) (m result : Memory)
    (frame : Frame) (h : enterFrame body args m = .ok (frame, result)) :
    FrameSetup frame.activation m result frame.locals frame.owned := by
  simp only [enterFrame] at h
  have start := m.enterActivation_setup
  cases hl : makeSelectedLocals m.nextIdentity body.opaqueVectorLocals body.localKinds
      body.locals m.enterActivation <;>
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
      exact start.append ((makeSelectedLocals_setup _ _ _ _ _ _ _ _ hl).append
        (makeParameterHomes_setup _ _ _ _ _ _ _ hp))

/-- The frame `enterFrame` builds has an activation its memory's counter has passed. -/
theorem enterFrame_issued {body : CIL.Method} {args : List Value} {m result : Memory}
    {frame : Frame} (h : enterFrame body args m = .ok (frame, result)) :
    frame.activation ≤ result.nextIdentity := by
  rw [enterFrame_activation h]
  exact (enterFrame_setup _ _ _ _ _ h).fresh.1.next
#print axioms enterFrame_issued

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

/-- A local's home keeps memory well formed when its activation is issued. -/
theorem makeLocal_preserves_wellFormed (m result : Memory) (activation : Nat)
    (kind : CIL.LocalKind) (initial : CIL.Value) (slot : LocalSlot) (owned : List AllocationId)
    (hm : m.WellFormed) (h : makeLocal activation kind initial m = .ok (slot, owned, result))
    (issued : activation ≤ m.nextIdentity := by cil_activation_issued) : result.WellFormed := by
  exact (makeLocal_setup _ _ _ _ _ _ _ h).wellFormed hm issued

/-- Local homes keep memory well formed when their activation is issued. -/
theorem makeLocals_preserves_wellFormed (m result : Memory) (activation : Nat)
    (kinds : List CIL.LocalKind) (initializers : List CIL.Value)
    (slots : List LocalSlot) (owned : List AllocationId) (hm : m.WellFormed)
    (h : makeLocals activation kinds initializers m = .ok (slots, owned, result))
    (issued : activation ≤ m.nextIdentity := by cil_activation_issued) : result.WellFormed := by
  exact (makeLocals_setup _ _ _ _ _ _ _ h).wellFormed hm issued

#print axioms makeLocal_preserves_wellFormed
#print axioms makeLocals_preserves_wellFormed

theorem enterFrame_preserves_wellFormed (body : CIL.Method) (args : List Value)
    (m result : Memory) (frame : Frame) (hm : m.WellFormed)
    (h : enterFrame body args m = .ok (frame, result)) : result.WellFormed := by
  exact (enterFrame_setup _ _ _ _ _ h).wellFormed hm (Nat.le_of_eq (enterFrame_activation h))

#print axioms enterFrame_preserves_wellFormed

end CIL.Safety
