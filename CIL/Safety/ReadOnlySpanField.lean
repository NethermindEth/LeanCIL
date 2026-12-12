import CIL.Safety.ByteEncoding
import CIL.Safety.Frames
import CIL.Safety.MemoryLemmas
import CIL.Safety.SpanSliceProgress

/-!
# A frame-owned field holding a readonly byte span

The constructor and reader share one field home across frames.
The home keeps the interior reference in the managed slot table.
Four protected model cells hold the length and its initialization state.
The cells have no CLR byte offset and ordinary byte operations cannot address them.
-/

namespace CIL.Safety

/-- A logical home for one `ReadOnlySpan<byte>` field of a stack-only receiver. -/
structure ReadOnlySpanField where
  private mk ::
  /-- The home keeps this identity when assignment changes the backing buffer. -/
  allocation : AllocationId
  /-- A writable receiver can replace the stored readonly view. -/
  writable : Bool
  deriving DecidableEq, Repr

namespace ReadOnlySpanField

/-- The length has four private cells for a CLI Int32. -/
private def lengthBytes : Nat := 4

/-- Protecting every length cell also excludes raw byte copies of the home. -/
private def layout : Layout := ⟨lengthBytes, 1, [(0, lengthBytes)]⟩

/-- Reserve an uninitialized field and register it with the frame that expires it on return.
    The frame must be the innermost activation, as for every frame-owned allocation.
    A suspended frame that owns no storage shares its label with its callee (issue #748). -/
def reserve (memory : Memory) (frame : Frame) : Checked (ReadOnlySpanField × Frame × Memory) := do
  let (identity, memory) ← allocate memory ⟨.frame frame.activation, layout, true, []⟩
  let authority : View := ⟨identity, 0, lengthBytes, true, true⟩
  return (⟨identity, true⟩, { frame with owned := identity :: frame.owned },
    { memory with views := authority :: memory.views })

/-- A readonly receiver may reload the field after another receiver has assigned it. -/
def asReadOnly (field : ReadOnlySpanField) : ReadOnlySpanField := { field with writable := false }

/-- Reservation preserves well-formed memory and registers the fresh field with its owner. -/
theorem reserve_wellFormed {before after : Memory} {frame owner : Frame} {field : ReadOnlySpanField}
    (formed : before.WellFormed) (reserved : reserve before frame = .ok (field, owner, after)) :
    after.WellFormed ∧ owner.owned = field.allocation :: frame.owned := by
  unfold reserve at reserved
  cases allocated : allocate before ⟨.frame frame.activation, layout, true, []⟩ with
  | error reason => simp [allocated, Bind.bind, Except.bind] at reserved
  | ok pair =>
    obtain ⟨identity, memory⟩ := pair
    simp only [allocated, Bind.bind, Except.bind, Pure.pure, Except.pure] at reserved
    cases reserved
    have fresh := allocate_preserves_wellFormed _ _ _ _ formed allocated
    refine ⟨{
      allocations := fresh.allocations
      views := ?_
      slots := fresh.slots
      pools := fresh.pools
      collections := fresh.collections }, rfl⟩
    intro grant member
    rcases List.mem_cons.mp member with rfl | earlier
    · have lookup := allocation_lookup before _ identity memory allocated
      exact ⟨_, lookup, Nat.le_refl lengthBytes⟩
    · exact fresh.views grant earlier
#print axioms reserve_wellFormed

/-- Field access requires a live frame home and authority over the complete slot. -/
private def owner (field : ReadOnlySpanField) (memory : Memory) (writing : Bool) : Checked Nat := do
  let storage ← liveAllocation memory field.allocation
  let .frame activation := storage.kind | .error .unsupportedLayout
  if storage.layout != layout then throw .unsupportedLayout
  unless (List.range lengthBytes).all (fun index =>
      permitted memory writing ⟨field.allocation, index⟩) do
    throw (if writing then .unwritable else .unreadable)
  return activation

/-- A borrowed stack buffer must belong to the owning frame or predate its entry.
    Storage labels identify frames because storage is created only for the innermost frame. -/
private def checkLifetime (view : SpanView) (memory : Memory) (activation : Nat) :
    Checked Unit := do
  view.validate memory
  if let .address reference := view.reference then
    let backing ← liveAllocation memory reference.allocation
    if let .frame source := backing.kind then
      unless source == activation || reference.allocation < activation do throw .expiredLifetime

/-- Assign the field through its home. The assignment preserves the provenance of the view. -/
def store (field : ReadOnlySpanField) (memory : Memory) (view : SpanView) : Checked Memory := do
  unless field.writable do throw .unwritable
  let activation ← field.owner memory true
  if view.width != 1 || view.writable then throw .unsupportedLayout
  checkLifetime view memory activation
  let saved := setSlot memory ⟨field.allocation, 0⟩ view.reference
  let bytes := initializedCellAt (numberBytes view.length lengthBytes).toArray
  return { saved with
    views := writeViews saved ⟨field.allocation, 0⟩ lengthBytes
    cells := fun identity index =>
      if identity == field.allocation then
        match bytes index with
        | some value => ⟨value, true⟩
        | none => saved.cells identity index
      else saved.cells identity index }

/-- Reload the current view through any alias of the home and recheck its backing lifetime. -/
def load (field : ReadOnlySpanField) (memory : Memory) : Checked SpanView := do
  let activation ← field.owner memory false
  let cells := (List.range lengthBytes).map (memory.cells field.allocation)
  unless cells.all (·.initialized) do throw .uninitialized
  let length := byteNumber (cells.map Cell.bits)
  let view : SpanView := ⟨memory.slots field.allocation 0, length, 1, false⟩
  checkLifetime view memory activation
  return view

/-- Copy the current field value and check its lifetime against the destination frame. -/
def copyTo (source destination : ReadOnlySpanField) (memory : Memory) : Checked Memory := do
  destination.store memory (← source.load memory)

/-- Loading preserves the stored reference and produces a readonly byte view. -/
theorem load_provenance {field : ReadOnlySpanField} {memory : Memory} {view : SpanView}
    (loaded : field.load memory = .ok view) :
    view.reference = memory.slots field.allocation 0 ∧ view.width = 1 ∧ view.writable = false := by
  unfold load at loaded
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded
  split at loaded <;> try contradiction
  split at loaded <;> simp_all [throw]
  split at loaded <;> cases loaded
  exact ⟨rfl, rfl, rfl⟩
#print axioms load_provenance

/-- Assignment preserves allocation identities and the slots and cells of every other allocation. -/
theorem store_framed {field : ReadOnlySpanField} {before after : Memory} {view : SpanView}
    (stored : field.store before view = .ok after) :
    after.allocations = before.allocations ∧ after.nextIdentity = before.nextIdentity ∧
      after.slots field.allocation 0 = view.reference ∧
      ∀ other, other ≠ field.allocation →
        after.slots other = before.slots other ∧ after.cells other = before.cells other := by
  unfold store at stored
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at stored
  repeat' first | contradiction | split at stored
  cases stored
  refine ⟨rfl, rfl, by simp [setSlot], ?_⟩
  intro other different
  simp [setSlot, different]
#print axioms store_framed

/-- Every checked home still has its protected layout. -/
private theorem owner_layout {field : ReadOnlySpanField} {memory : Memory} {writing : Bool}
    {activation : Nat} (checked : field.owner memory writing = .ok activation) :
    ∃ storage, memory.allocations field.allocation = some storage ∧ storage.layout = layout := by
  cases live : liveAllocation memory field.allocation with
  | error reason => simp [owner, live, Bind.bind, Except.bind] at checked
  | ok storage =>
    refine ⟨storage, (liveAllocation_ok _ _ _ live).1, ?_⟩
    by_cases same : storage.layout = layout
    · exact same
    · cases kind : storage.kind <;>
        simp [owner, live, kind, same, Bind.bind, Except.bind, throw] at checked
#print axioms owner_layout

/-- A validated interior reference names an identity already issued by the allocator. -/
private theorem backing_issued {view : SpanView} {memory : Memory} {activation : Nat}
    (formed : memory.WellFormed) (checked : checkLifetime view memory activation = .ok ())
    {reference : Reference} (address : view.reference = .address reference) :
    reference.allocation < memory.nextIdentity := by
  cases live : liveAllocation memory reference.allocation with
  | ok storage => exact (formed.allocations _ _ (liveAllocation_ok _ _ _ live).1).1
  | error reason =>
    cases valid : view.validate memory <;>
      simp [checkLifetime, valid, address, live, Bind.bind, Except.bind] at checked
#print axioms backing_issued

/-- Saving a view keeps every reference and access grant in well-formed memory bounded. -/
theorem store_wellFormed {field : ReadOnlySpanField} {before after : Memory} {view : SpanView}
    (formed : before.WellFormed) (stored : field.store before view = .ok after) :
    after.WellFormed := by
  unfold store at stored
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at stored
  repeat' first | contradiction | split at stored
  cases stored
  have checked : ∃ activation, field.owner before true = .ok activation ∧
      checkLifetime view before activation = .ok () := ⟨_, by assumption, by assumption⟩
  obtain ⟨_, owned, valid⟩ := checked
  obtain ⟨storage, found, shape⟩ := owner_layout owned
  let address : Reference := ⟨field.allocation, 0⟩
  have saved : (setSlot before address view.reference).WellFormed :=
    setSlot_preserves_wellFormed formed fun _ held => backing_issued formed valid held
  refine {
    allocations := saved.allocations
    slots := saved.slots
    pools := saved.pools
    collections := saved.collections
    views := ?_ }
  intro grant member
  change grant ∈ writeViews (setSlot before address view.reference) address lengthBytes at member
  unfold writeViews at member
  split at member
  · exact saved.views grant member
  · rcases List.mem_cons.mp member with rfl | earlier
    · exact ⟨storage, found, by simp [address, shape, layout]⟩
    · exact saved.views grant earlier
#print axioms store_wellFormed

/-- Lifetime checks read only allocation descriptors. -/
private theorem checkLifetime_congr {view : SpanView} {before after : Memory} {activation : Nat}
    (same : after.allocations = before.allocations) :
    checkLifetime view after activation = checkLifetime view before activation := by
  simp only [checkLifetime, SpanView.validate_congr view after before same, liveAllocation, same]
#print axioms checkLifetime_congr

/-- A view that passed a lifetime check has a valid extent. -/
private theorem checkLifetime_valid {view : SpanView} {memory : Memory} {activation : Nat}
    (checked : checkLifetime view memory activation = .ok ()) : view.validate memory = .ok () := by
  cases valid : view.validate memory with
  | error reason => simp [checkLifetime, valid, Bind.bind, Except.bind] at checked
  | ok _ => rfl
#print axioms checkLifetime_valid

/-- A home that admitted an assignment admits a reload through any handle on it.
    Its descriptor must be unchanged and its cells readable. -/
private theorem owner_reload {field reader : ReadOnlySpanField} {before after : Memory}
    {activation : Nat} (checked : field.owner before true = .ok activation)
    (same : reader.allocation = field.allocation)
    (unchanged : after.allocations = before.allocations)
    (readable : ∀ index < lengthBytes, permitted after false ⟨field.allocation, index⟩ = true) :
    reader.owner after false = .ok activation := by
  have live : liveAllocation after field.allocation = liveAllocation before field.allocation := by
    simp only [liveAllocation, unchanged]
  cases found : liveAllocation before field.allocation with
  | error reason => simp [owner, found, Bind.bind, Except.bind] at checked
  | ok storage =>
    cases kind : storage.kind <;> by_cases shape : storage.layout = layout <;>
      simp_all [owner, Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw]
    all_goals split at checked <;> simp_all
#print axioms owner_reload

/-- Every handle on the home loads exactly the view assigned to it, including its length. -/
theorem load_store {field reader : ReadOnlySpanField} {before after : Memory} {view : SpanView}
    (stored : field.store before view = .ok after) (same : reader.allocation = field.allocation) :
    reader.load after = .ok view := by
  cases writable : field.writable
  · simp [store, writable, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at stored
  cases owned : field.owner before true with
  | error reason => simp [store, writable, owned, Bind.bind, Except.bind] at stored
  | ok activation =>
  by_cases shape : (view.width != 1 || view.writable) = true
  · simp [store, writable, owned, shape, Bind.bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at stored
  cases lifetime : checkLifetime view before activation with
  | error reason =>
    simp [store, writable, owned, shape, lifetime, Bind.bind, Except.bind] at stored
  | ok _ =>
  simp only [store, writable, owned, shape, lifetime, Bind.bind, Except.bind, Pure.pure,
    Except.pure, Bool.false_eq_true, ite_false, ite_true, Except.ok.injEq] at stored
  let saved := setSlot before ⟨field.allocation, 0⟩ view.reference
  have unchanged : after.allocations = before.allocations := by rw [← stored]; rfl
  have slot : after.slots field.allocation 0 = view.reference := by rw [← stored]; simp [setSlot]
  have cells : (List.range lengthBytes).map (after.cells field.allocation) =
      (numberBytes view.length lengthBytes).map fun bits => (⟨bits, true⟩ : Cell) := by
    rw [← stored]
    apply List.ext_getElem (by simp [numberBytes_length])
    intro index inRange inBytes
    have encoded : index < (numberBytes view.length lengthBytes).length := by simpa using inBytes
    simp [initializedCellAt_eq, List.getElem?_eq_getElem encoded]
  have readable :
      ∀ index < lengthBytes, permitted after false ⟨field.allocation, index⟩ = true := by
    intro index bound
    have widened := writeViews_permitted saved ⟨field.allocation, 0⟩ lengthBytes false
      ⟨field.allocation, index⟩
    simp only [permitted] at widened ⊢
    rw [← stored, widened]
    simp [viewContains, bound]
  have bounded := SpanView.length_bounded view before (checkLifetime_valid lifetime)
  have reloaded := owner_reload owned same unchanged readable
  have relifetime : checkLifetime view after activation = .ok () :=
    (checkLifetime_congr unchanged).trans lifetime
  simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, not_or, Bool.not_eq_true,
    Decidable.not_not] at shape
  obtain ⟨width, readonly⟩ := shape
  have decoded : byteNumber (numberBytes view.length lengthBytes) = view.length := by
    rw [byteNumber_numberBytes]
    exact Nat.mod_eq_of_lt (by simp only [lengthBytes]; omega)
  have assigned :
      (⟨after.slots field.allocation 0, view.length, 1, false⟩ : SpanView) = view := by
    cases view; simp_all
  simp [load, reloaded, same, cells, decoded, assigned, relifetime, Bind.bind, Except.bind,
    Pure.pure, Except.pure, List.map_map, Function.comp_def]
#print axioms load_store

end ReadOnlySpanField
end CIL.Safety
