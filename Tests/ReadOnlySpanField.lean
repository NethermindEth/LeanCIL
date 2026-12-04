import CIL.Safety.ReadOnlySpanField

/-! # Construction, aliasing and lifetime of a readonly byte-span field -/

namespace Tests.ReadOnlySpanField
open CIL.Safety

/-- Allocation zero is a caller-owned buffer with initialized bytes and a writable alias. -/
private def memory : Memory := {
  allocations := fun identity => if identity == 0 then
    some ⟨.callerStack, ⟨512, 1, []⟩, true, [512]⟩ else none
  cells := fun _ _ => ⟨0, true⟩
  views := [⟨0, 0, 512, true, true⟩]
  nextIdentity := 1 }

/-- The interior slice needs two bytes to encode its length. -/
private def digits : SpanView := ⟨.address ⟨0, 9⟩, 300, 1, false⟩

/-- The frame enters at the allocation watermark used by the interpreter. -/
private def frame (memory : Memory) : Frame := {
  activation := memory.nextIdentity, locals := [], owned := [] }

/-- Each case starts with a fresh field and the frame responsible for expiring it. -/
private def withField {α : Type} (inspect : ReadOnlySpanField → Frame → Memory → Checked α) := do
  let (field, owner, reserved) ← ReadOnlySpanField.reserve memory (frame memory)
  inspect field owner reserved

/-- The constructor assignment preserves an interior reference and a multi-byte length. -/
theorem constructor_roundtrip :
    withField (fun field _ before => do
      let after ← field.store before digits
      field.load after) = .ok digits := rfl
#print axioms constructor_roundtrip

/-- An indexed reader observes writes to the original digits and checks the end of the slice. -/
theorem indexed_reader :
    withField (fun field _ before => do
      let after ← field.store before digits
      let changed ← write after ⟨0, 308⟩ [57] 1
      let view ← field.asReadOnly.load changed
      return (← view.read changed 299, view.read changed 300)) =
      .ok ([57], .error .outsideAllocation) := rfl
#print axioms indexed_reader

/-- The checked span indexer and `ldind.u1` consume the readonly reference held by the field. -/
theorem compiled_indexer_operations :
    withField (fun field _ before => do
      let after ← field.store before digits
      let changed ← write after ⟨0, 308⟩ [57] 1
      let view ← field.asReadOnly.load changed
      return (do
        let (heap, address) ← memoryInstruction (.spanItem 1)
          [.scalar (.i32 299), .bufferSpan view] changed
        let (_, stack) ← instruction (.ldind .u1) address heap
        return stack : ExecutionResult (List Value))) = .ok (.ok [.scalar (.i32 57)]) := rfl
#print axioms compiled_indexer_operations

/-- A borrowed field address observes reassignment while a copied field retains its old view. -/
theorem copy_and_reassign :
    withField (fun field owner before => do
      let address := field.asReadOnly
      let after ← field.store before digits
      let (other, _, both) ← ReadOnlySpanField.reserve after owner
      let copied ← field.copyTo other both
      let tail ← digits.slice copied 300 0
      let changed ← field.store copied tail
      return (← address.load changed, ← other.load changed)) =
      .ok (⟨.address ⟨0, 309⟩, 0, 1, false⟩, digits) := rfl
#print axioms copy_and_reassign

/-- A null empty span is initialized independently of a fresh field's uninitialized state. -/
theorem initialization :
    withField (fun field _ before => do
      let empty : SpanView := ⟨.null, 0, 1, false⟩
      let after ← field.store before empty
      return (field.load before, ← field.load after)) =
      .ok (.error .uninitialized, ⟨.null, 0, 1, false⟩) := rfl
#print axioms initialization

/-- Storing a field grants no authority to read uninitialized bytes or write through the view. -/
theorem backing_authority :
    withField (fun field _ before => do
      let after ← field.store { before with cells := fun _ _ => ⟨0, false⟩ } digits
      let view ← field.load after
      let hidden := { after with views := after.views.filter (·.allocation == field.allocation) }
      return (view.read after 0, view.read hidden 0, (view.write after 0 [1]).map fun _ => ())) =
      .ok (.error .uninitialized, .error .unreadable, .error .unwritable) := rfl
#print axioms backing_authority

/-- A nested reader may retain a slice of a buffer already owned by an outer frame. -/
theorem outer_frame_borrow :
    (do
      let outer := frame memory
      let (buffer, before) ← allocate memory ⟨.frame outer.activation, ⟨2, 1, []⟩, true, []⟩
      let (field, _, before) ← ReadOnlySpanField.reserve before (frame before)
      let view : SpanView := ⟨.address ⟨buffer, 1⟩, 1, 1, false⟩
      let after ← field.store before view
      return (← field.load after).reference) = .ok (.address ⟨1, 1⟩) := rfl
#print axioms outer_frame_borrow

/-- A new frame cannot retain one of its local buffers in a field owned by its caller. -/
theorem younger_frame_rejected :
    withField (fun destination _ before => do
      let callee := frame before
      let (source, callee, before) ← ReadOnlySpanField.reserve before callee
      let (buffer, before) ← allocate before ⟨.frame callee.activation, ⟨1, 1, []⟩, true, []⟩
      let after ← source.store before ⟨.address ⟨buffer, 0⟩, 1, 1, false⟩
      (source.copyTo destination after).map fun _ => ()) = .error .expiredLifetime := rfl
#print axioms younger_frame_rejected

/-- Receiver and backing lifetimes are independent and both are checked on load. -/
theorem expired_storage :
    withField (fun field owner before => do
      let after ← field.store before digits
      return (field.load (leaveFrame owner after), field.load (expire after 0))) =
      .ok (.error .expiredLifetime, .error .expiredLifetime) := rfl
#print axioms expired_storage

/-- A field address cannot be accessed as raw bytes or assigned through a readonly receiver. -/
theorem protected_storage :
    withField (fun field _ before => do
      let after ← field.store before digits
      let address : Reference := ⟨field.allocation, 0⟩
      return (read after address 1 1, (write after address [0] 1).map fun _ => (),
        (field.asReadOnly.store after digits).map fun _ => ())) =
      .ok (.error .unsupportedLayout, .error .unsupportedLayout, .error .unwritable) := rfl
#print axioms protected_storage

/-- A different span type or an out-of-bounds extent cannot initialize the field. -/
theorem invalid_values :
    withField (fun field _ before => return (
      (field.store before { digits with width := 2 }).map fun _ => (),
      (field.store before { digits with writable := true }).map fun _ => (),
      (field.store before { digits with length := 512 }).map fun _ => ())) =
      .ok (.error .unsupportedLayout, .error .unsupportedLayout, .error .outsideAllocation) := rfl
#print axioms invalid_values

end Tests.ReadOnlySpanField
