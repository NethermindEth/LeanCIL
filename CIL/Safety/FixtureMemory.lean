import CIL.Safety.Calling
import CIL.Safety.StaticLinking

/-!
# Fixture witness memories

Constructs concrete caller memories holding fixed-width, readable, writable caller-stack buffers
for refutation witnesses (`MethodContract.Refuted`). A fixture memory holds one live `callerStack`
allocation of `width` bytes per buffer, grants read and write authority over each buffer, leaves
the static registry empty and satisfies `Memory.WellFormed`, `ValidCall` and `StaticWorldValid`.
-/

namespace CIL.Safety

/-- The zero-offset reference to fixture buffer `id`. -/
def fixtureRef (id : Nat) : Reference := ⟨id, 0⟩

/-- A `width`-byte argument view covering fixture buffer `id`. -/
def fixtureView (width id : Nat) : ArgumentView := ⟨fixtureRef id, width⟩

/-- Caller memory containing `buffers.length` live `callerStack` allocations, each of `width`
    bytes, initialized from `buffers` (zero-padded past a buffer's length) and granted both read
    and write authority. Static bindings, object slots, literals and pools are empty. -/
def fixtureMemory (width : Nat) (buffers : List (List (BitVec 8))) : Memory where
  allocations := fun id =>
    if id < buffers.length then some ⟨.callerStack, ⟨width, 1, []⟩, true, [width]⟩ else none
  cells := fun id offset =>
    ⟨match buffers[id]? with
      | some bytes => bytes.getD offset 0
      | none => 0, true⟩
  views := (List.range buffers.length).map fun id => ⟨id, 0, width, true, true⟩
  nextIdentity := buffers.length

/-- Every fixture memory with a native-sized `width` is well formed. -/
theorem fixtureMemory_wellFormed (width : Nat) (buffers : List (List (BitVec 8)))
    (fits : width < nativeLimit := by decide) :
    (fixtureMemory width buffers).WellFormed where
  allocations id allocation present := by
    simp only [fixtureMemory] at present
    split at present
    · cases present
      refine ⟨by assumption, fits, Nat.zero_lt_one, ?_, ?_⟩
      · intro offset member
        simp only [List.mem_singleton] at member
        exact Nat.le_of_eq member
      · intro _ member
        exact nomatch member
    · cases present
  slots _ _ _ held := nomatch held
  views view member := by
    simp only [fixtureMemory, List.mem_map, List.mem_range] at member
    obtain ⟨id, inBounds, rfl⟩ := member
    exact ⟨⟨.callerStack, ⟨width, 1, []⟩, true, [width]⟩,
      by simp [fixtureMemory, inBounds], by simp⟩
  pools _ member := nomatch member

/-- Any slice inside one of `buffers` has both read and write access at alignment `1`. -/
theorem fixtureMemory_access (width : Nat) (buffers : List (List (BitVec 8)))
    (reference : Reference) (viewWidth : Nat) (writing : Bool)
    (fits : width < nativeLimit := by decide)
    (inBounds : reference.allocation < buffers.length := by decide)
    (within : reference.offset + viewWidth ≤ width := by decide) :
    access (fixtureMemory width buffers) reference viewWidth 1 writing = .ok () := by
  have offsetFits : reference.offset < nativeLimit := Nat.lt_of_le_of_lt (by omega) fits
  have positionValid :
      validPosition ⟨.callerStack, ⟨width, 1, []⟩, true, [width]⟩ reference.offset = true := by
    simp only [validPosition, offsetFits, decide_true, Bool.true_and, Bool.or_eq_true,
      decide_eq_true_eq, Bool.and_eq_true, List.contains_eq_mem, List.mem_singleton]
    by_cases strictlyInside : reference.offset < width
    · exact Or.inl strictlyInside
    · exact Or.inr ⟨by omega, by omega⟩
  have allPermitted :
      (List.range viewWidth).all (fun index =>
        permitted (fixtureMemory width buffers) writing
          { reference with offset := reference.offset + index }) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro index indexBound
    simp only [permitted, fixtureMemory, List.any_eq_true, List.mem_map, List.mem_range]
    refine ⟨⟨reference.allocation, 0, width, true, true⟩,
      ⟨reference.allocation, inBounds, rfl⟩, ?_⟩
    cases writing <;> simp [viewContains] <;> omega
  have allocAt : (fixtureMemory width buffers).allocations reference.allocation =
      some ⟨.callerStack, ⟨width, 1, []⟩, true, [width]⟩ := by
    simp [fixtureMemory, inBounds]
  simp only [access, form, liveAllocation, allocAt, positionValid, within, allPermitted,
    Bind.bind, Except.bind, Pure.pure, Except.pure, List.any_nil, Bool.false_eq_true, ite_false,
    ite_true, Nat.zero_lt_one, Nat.mod_one, beq_self_eq_true, Bool.and_self, decide_true]
  cases writing <;> rfl

/-- Reading `viewWidth` bytes inside a fixture buffer succeeds and returns its bytes,
    zero-padded past that buffer's length. -/
theorem fixtureMemory_read (width : Nat) (buffers : List (List (BitVec 8)))
    (reference : Reference) (viewWidth : Nat)
    (fits : width < nativeLimit := by decide)
    (inBounds : reference.allocation < buffers.length := by decide)
    (within : reference.offset + viewWidth ≤ width := by decide) :
    read (fixtureMemory width buffers) reference viewWidth 1 =
      .ok ((List.range viewWidth).map fun index =>
        match buffers[reference.allocation]? with
        | some bytes => bytes.getD (reference.offset + index) 0
        | none => 0) := by
  have readable := fixtureMemory_access width buffers reference viewWidth false fits inBounds within
  simp only [read, readable, Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [fixtureMemory]

/-- Reading the full `width` bytes of fixture buffer `id` returns its exact byte list when that
    list has length `width`. -/
theorem fixtureMemory_read_exact (width : Nat) (buffers : List (List (BitVec 8)))
    (id : Nat) (bytes : List (BitVec 8))
    (atId : buffers[id]? = some bytes) (exactLength : bytes.length = width)
    (fits : width < nativeLimit := by decide) :
    read (fixtureMemory width buffers) (fixtureRef id) width 1 = .ok bytes := by
  have inBounds : id < buffers.length := (List.getElem?_eq_some_iff.mp atId).1
  have readOk := fixtureMemory_read width buffers (fixtureRef id) width fits inBounds (by
    simp [fixtureRef])
  rw [readOk]
  congr 1
  simp only [fixtureRef, atId, Nat.zero_add]
  apply List.ext_getElem
  · simp [exactLength]
  · intro index leftBound rightBound
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem rightBound]
    rfl

/-- A fixture memory satisfies `ValidCall` for any input and output views fitting inside its
    buffers. -/
theorem fixtureMemory_validCall (width : Nat) (buffers : List (List (BitVec 8)))
    (inputs outputs : List ArgumentView)
    (fits : width < nativeLimit := by decide)
    (inputsIn : ∀ view ∈ inputs,
      view.reference.allocation < buffers.length ∧ view.reference.offset + view.width ≤ width :=
      by decide)
    (outputsIn : ∀ view ∈ outputs,
      view.reference.allocation < buffers.length ∧ view.reference.offset + view.width ≤ width :=
      by decide) :
    ValidCall (fixtureMemory width buffers) inputs outputs where
  wellFormed := fixtureMemory_wellFormed width buffers fits
  readable input member := by
    have ⟨inBounds, within⟩ := inputsIn input member
    exact ⟨_, fixtureMemory_read width buffers input.reference input.width fits inBounds within⟩
  writable output member := by
    have ⟨inBounds, within⟩ := outputsIn output member
    exact fixtureMemory_access width buffers output.reference output.width true fits inBounds within

/-- A fixture memory has an empty static registry, so it satisfies `StaticWorldValid` for any
    native-sized, non-colliding list of static descriptors. -/
theorem fixtureMemory_staticWorld (width : Nat) (buffers : List (List (BitVec 8)))
    (descriptors : List CIL.StaticDescriptor)
    (descriptorsFit : ∀ descriptor ∈ descriptors,
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide)
    (identities : ∀ left ∈ descriptors, ∀ right ∈ descriptors,
      left.identity = right.identity → left = right) :
    StaticWorldValid descriptors (fixtureMemory width buffers) :=
  empty_static_world_valid descriptors (fixtureMemory width buffers) descriptorsFit identities rfl

/-- Decidable-compatibility form of `fixtureMemory_staticWorld`, using
    `StaticDescriptorsCompatible`. -/
theorem fixtureMemory_staticWorld_compatible (width : Nat) (buffers : List (List (BitVec 8)))
    (descriptors : List CIL.StaticDescriptor)
    (descriptorsFit : ∀ descriptor ∈ descriptors,
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide)
    (compatible : StaticDescriptorsCompatible descriptors := by decide) :
    StaticWorldValid descriptors (fixtureMemory width buffers) :=
  fixtureMemory_staticWorld width buffers descriptors descriptorsFit compatible.identities

/-- The entry facts a concrete refutation witness over `fixtureMemory width buffers` needs:
    well-formed memory, `ValidCall` for its views and `StaticWorldValid` for its statics. -/
structure FixtureCallable (width : Nat) (buffers : List (List (BitVec 8)))
    (inputs outputs : List ArgumentView) (descriptors : List CIL.StaticDescriptor) : Prop where
  /-- The fixture memory satisfies the checked memory invariants. -/
  wellFormed : (fixtureMemory width buffers).WellFormed
  /-- Every listed input view is readable and every listed output view is writable. -/
  validCall : ValidCall (fixtureMemory width buffers) inputs outputs
  /-- The empty static registry satisfies `StaticWorldValid` for `descriptors`. -/
  staticWorld : StaticWorldValid descriptors (fixtureMemory width buffers)

/-- Constructs `FixtureCallable` in one step for any fixture memory whose views lie inside
    `buffers` and whose static descriptors fit and are compatible. -/
theorem fixtureMemory_call (width : Nat) (buffers : List (List (BitVec 8)))
    (inputs outputs : List ArgumentView) (descriptors : List CIL.StaticDescriptor)
    (fits : width < nativeLimit := by decide)
    (inputsIn : ∀ view ∈ inputs,
      view.reference.allocation < buffers.length ∧ view.reference.offset + view.width ≤ width :=
      by decide)
    (outputsIn : ∀ view ∈ outputs,
      view.reference.allocation < buffers.length ∧ view.reference.offset + view.width ≤ width :=
      by decide)
    (descriptorsFit : ∀ descriptor ∈ descriptors,
      descriptor.bytes.length < nativeLimit ∧ 0 < descriptor.alignment := by decide)
    (compatible : StaticDescriptorsCompatible descriptors := by decide) :
    FixtureCallable width buffers inputs outputs descriptors where
  wellFormed := fixtureMemory_wellFormed width buffers fits
  validCall := fixtureMemory_validCall width buffers inputs outputs fits inputsIn outputsIn
  staticWorld :=
    fixtureMemory_staticWorld_compatible width buffers descriptors descriptorsFit compatible

#print axioms fixtureMemory_wellFormed
#print axioms fixtureMemory_access
#print axioms fixtureMemory_read
#print axioms fixtureMemory_read_exact
#print axioms fixtureMemory_validCall
#print axioms fixtureMemory_staticWorld
#print axioms fixtureMemory_staticWorld_compatible
#print axioms fixtureMemory_call

end CIL.Safety
