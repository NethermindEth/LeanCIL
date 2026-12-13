import CIL.Safety.HeapObjects
import CIL.Safety.ArrayAllocationLemmas
import CIL.Safety.MemoryBelow

/-!
# Fresh class instances

What a successful `allocateObject` leaves behind: one new live allocation of object kind, every
older allocation, byte and authority unchanged, and the heap budget reduced by the instance's
size. `allocateStructFields` then adds one heap allocation per struct-typed field, which the
field's slot holds. `CIL/Safety/ExecutionInvariants.lean` classifies the `newobj` step by this
effect.
-/

namespace CIL.Safety

/-- Object creation adds one live object allocation with zeroed bytes and authority over them,
    then one zeroed heap allocation per struct-typed field, which the field's slot holds; it
    charges each size to the heap budget and changes no frame. -/
inductive ObjectAllocationEffect (memory : Memory) (type : RuntimeType) :
    Reference → Memory → Prop where
  | fresh {size identity allocated}
      (affordable : size ≤ memory.heapBudget.getD size)
      (allocation : allocate memory ⟨.object type, ⟨size, objectAlignment, []⟩, true, [size]⟩ =
        .ok (identity, allocated)) :
      ObjectAllocationEffect memory type ⟨identity, 0⟩
        { arrayMemory allocated identity size with heapBudget := memory.heapBudget.map (· - size) }
  | field {object : Reference} {middle : Memory} {size identity : Nat} {allocated : Memory}
      {offset : Nat}
      (created : ObjectAllocationEffect memory type object middle)
      (affordable : size ≤ middle.heapBudget.getD size)
      (allocation : allocate middle ⟨.managedHeap, ⟨size, objectAlignment, []⟩, true, [size]⟩ =
        .ok (identity, allocated)) :
      ObjectAllocationEffect memory type object
        (setSlot
          { arrayMemory allocated identity size with
            heapBudget := middle.heapBudget.map (· - size) }
          ⟨object.allocation, offset⟩ (.address ⟨identity, 0⟩))

/-- A successful allocation retains its checked allocation evidence and budget. -/
theorem allocateObject_effect {memory result : Memory} {type : RuntimeType} {size : Nat}
    {object : Reference} (success : allocateObject memory type size = .ok (object, result)) :
    ObjectAllocationEffect memory type object result := by
  unfold allocateObject at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first
    | solve | exact .fresh (by omega) (checkedAt_ok (by assumption))
    | cases success
    | split at success

#print axioms allocateObject_effect

/-- One struct field's storage, once the instance's slot at `offset` holds it, extends the
    instance's effect. -/
theorem allocateFieldStorage_effect {memory middle after : Memory} {type : RuntimeType}
    {object storage : Reference} {size : Nat}
    (created : ObjectAllocationEffect memory type object middle)
    (allocated : allocateFieldStorage middle size = .ok (storage, after)) (offset : Nat) :
    ObjectAllocationEffect memory type object
      (setSlot after ⟨object.allocation, offset⟩ (.address storage)) := by
  unfold allocateFieldStorage at allocated
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at allocated
  repeat' first
    | solve | exact .field created (by omega) (checkedAt_ok (by assumption))
    | cases allocated
    | split at allocated

#print axioms allocateFieldStorage_effect

/-- Giving the struct-typed fields of a new instance their own allocations extends its effect. -/
theorem allocateStructFields_effect {memory middle result : Memory} {type : RuntimeType}
    {object : Reference} {fields : List (Nat × Nat)}
    (created : ObjectAllocationEffect memory type object middle)
    (stored : allocateStructFields object fields middle = .ok result) :
    ObjectAllocationEffect memory type object result := by
  induction fields generalizing middle with
  | nil =>
    change Except.ok middle = Except.ok result at stored
    cases stored
    exact created
  | cons field rest ih =>
    obtain ⟨index, size⟩ := field
    cases allocated : allocateFieldStorage middle size with
    | error fault => simp [allocateStructFields, allocated, Bind.bind, Except.bind] at stored
    | ok pair =>
      obtain ⟨storage, after⟩ := pair
      simp only [allocateStructFields, allocated, Bind.bind, Except.bind] at stored
      exact ih (allocateFieldStorage_effect created allocated _) stored

#print axioms allocateStructFields_effect

/-- Allocation keeps every allocation the memory already had. -/
theorem allocate_keeps {memory result : Memory} {descriptor : Allocation} {identity : AllocationId}
    (allocation : allocate memory descriptor = .ok (identity, result)) {id : AllocationId}
    {held : Allocation} (present : memory.allocations id = some held) :
    result.allocations id = some held := by
  unfold allocate at allocation
  split at allocation
  · cases allocation
  split at allocation
  · cases allocation
  rename_i _ unused
  cases allocation
  by_cases same : id = memory.nextIdentity
  · subst same
    simp [present] at unused
  · simp [same, present]

#print axioms allocate_keeps

/-- Storing into a slot of an allocation at or above `watermark` keeps the memory below it. -/
theorem setSlot_memory_below {watermark : Nat} (memory : Memory) {field : Reference}
    (above : watermark ≤ field.allocation) (value : ManagedReference) :
    MemoryBelow watermark memory (setSlot memory field value) := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
  intro id old offset
  simp only [setSlot, Nat.ne_of_lt (Nat.lt_of_lt_of_le old above), ite_false]

#print axioms setSlot_memory_below

/-- The old allocation table is preserved and the new identity is fresh. -/
theorem ObjectAllocationEffect.allocations {memory result : Memory} {type : RuntimeType}
    {object : Reference}
    (effect : ObjectAllocationEffect memory type object result) :
    AllocationExtension memory result := by
  induction effect with
  | fresh _ allocation =>
    have extension := allocate_extends_allocations _ _ _ _ allocation
    exact ⟨extension.next, extension.lookup⟩
  | field _ _ allocation ih =>
    have extension := allocate_extends_allocations _ _ _ _ allocation
    exact ih.trans ⟨extension.next, extension.lookup⟩

#print axioms ObjectAllocationEffect.allocations

/-- The instance object creation returns is the start of its first fresh allocation. -/
theorem ObjectAllocationEffect.start {memory result : Memory} {type : RuntimeType}
    {object : Reference} (effect : ObjectAllocationEffect memory type object result) :
    object = ⟨memory.nextIdentity, 0⟩ := by
  induction effect with
  | fresh _ allocation => rw [(allocation_identity_fresh _ _ _ _ allocation).1]
  | field _ _ _ ih => exact ih

#print axioms ObjectAllocationEffect.start

/-- The one instance object creation adds is of `type`; every other instance was already there
    with the same runtime type. -/
theorem ObjectAllocationEffect.objects {memory result : Memory} {type : RuntimeType}
    {object : Reference} (effect : ObjectAllocationEffect memory type object result)
    {id : AllocationId} {allocation : Allocation} {created : RuntimeType}
    (present : result.allocations id = some allocation)
    (kind : allocation.kind = .object created) :
    created = type ∨
      ∃ earlier, memory.allocations id = some earlier ∧ earlier.kind = .object created := by
  induction effect with
  | fresh _ allocated =>
    unfold allocate at allocated
    split at allocated
    · cases allocated
    split at allocated
    · cases allocated
    cases allocated
    by_cases fresh : id = memory.nextIdentity
    · simp only [arrayMemory, fresh, ite_true, Option.some.injEq] at present
      subst present
      cases kind
      exact Or.inl rfl
    · simp only [arrayMemory, fresh, ite_false] at present
      exact Or.inr ⟨allocation, present, kind⟩
  | @field _ middle _ _ _ _ _ _ allocated ih =>
    unfold allocate at allocated
    split at allocated
    · cases allocated
    split at allocated
    · cases allocated
    cases allocated
    by_cases fresh : id = middle.nextIdentity
    · simp only [setSlot, arrayMemory, fresh, ite_true, Option.some.injEq] at present
      subst present
      cases kind
    · simp only [setSlot, arrayMemory, fresh, ite_false] at present
      exact ih present

#print axioms ObjectAllocationEffect.objects

/-- Granting authority over the new instance preserves well-formed memory. -/
theorem ObjectAllocationEffect.wellFormed {memory result : Memory} {type : RuntimeType}
    {object : Reference}
    (effect : ObjectAllocationEffect memory type object result) (valid : memory.WellFormed) :
    result.WellFormed := by
  induction effect with
  | fresh _ allocation =>
    have ready := allocate_preserves_wellFormed _ _ _ _ valid allocation
    refine {
      allocations := ready.allocations
      views := ?_
      slots := ready.slots
      pools := ready.pools
      collections := ready.collections }
    intro permission member
    rcases List.mem_cons.mp member with rfl | member
    · have found := allocation_lookup _ _ _ _ allocation
      exact ⟨_, found, by simp⟩
    · exact ready.views permission member
  | @field _ middle _ identity allocated _ _ _ allocation ih =>
    have ready := allocate_preserves_wellFormed _ _ _ _ ih allocation
    obtain ⟨same, next⟩ := allocation_identity_fresh _ _ _ _ allocation
    apply setSlot_preserves_wellFormed
    · refine {
        allocations := ready.allocations
        views := ?_
        slots := ready.slots
        pools := ready.pools
        collections := ready.collections }
      intro permission member
      rcases List.mem_cons.mp member with rfl | member
      · have found := allocation_lookup _ _ _ _ allocation
        exact ⟨_, found, by simp⟩
      · exact ready.views permission member
    · intro reference held
      cases held
      show identity < allocated.nextIdentity
      rw [next, same]
      exact Nat.lt_succ_self _

#print axioms ObjectAllocationEffect.wellFormed

/-- The new reference names a live instance at offset 0, so it may be held and passed on. -/
theorem ObjectAllocationEffect.object_valid {memory result : Memory} {type : RuntimeType}
    {object : Reference}
    (effect : ObjectAllocationEffect memory type object result) :
    formObject result (.address object) = .ok (.object (.address object)) := by
  induction effect with
  | fresh _ allocation =>
    have found := allocation_lookup _ _ _ _ allocation
    simp [formObject, liveAllocation, arrayMemory, found, checkedAt, Except.mapError,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  | @field object middle _ _ _ _ _ _ allocation ih =>
    rw [← ih]
    obtain ⟨held, found⟩ : ∃ held, middle.allocations object.allocation = some held := by
      cases present : middle.allocations object.allocation with
      | none =>
        simp [formObject, liveAllocation, present, checkedAt, Except.mapError, Bind.bind,
          Except.bind] at ih
      | some held => exact ⟨held, rfl⟩
    simp only [formObject, liveAllocation, setSlot, arrayMemory, allocate_keeps allocation found,
      found]

#print axioms ObjectAllocationEffect.object_valid

/-- Object creation retains every pre-existing byte, authority and allocation descriptor. -/
theorem ObjectAllocationEffect.memoryBelow {memory result : Memory} {type : RuntimeType}
    {object : Reference}
    (effect : ObjectAllocationEffect memory type object result) :
    MemoryBelow memory.nextIdentity memory result := by
  induction effect with
  | fresh _ allocation =>
    have before := allocate_preserves_memory_below _ _ _ _ allocation
    have fresh := (allocation_identity_fresh _ _ _ _ allocation).1
    refine before.trans ⟨fun _ _ => rfl, ?_, ?_, fun _ _ _ => rfl⟩
    · intro identity old offset
      simp only [arrayMemory, fresh, beq_iff_eq, Nat.ne_of_lt old, ite_false]
    · intro identity old offset writing
      simp [arrayMemory, permitted, viewContains, fresh, Ne.symm (Nat.ne_of_lt old)]
  | @field object middle size identity allocated offset created _ allocation ih =>
    have before := allocate_preserves_memory_below _ _ _ _ allocation
    have fresh := (allocation_identity_fresh _ _ _ _ allocation).1
    have charged : MemoryBelow middle.nextIdentity middle
        { arrayMemory allocated identity size with
          heapBudget := middle.heapBudget.map (· - size) } := by
      refine before.trans ⟨fun _ _ => rfl, ?_, ?_, fun _ _ _ => rfl⟩
      · intro other old position
        simp only [arrayMemory, fresh, beq_iff_eq, Nat.ne_of_lt old, ite_false]
      · intro other old position writing
        simp [arrayMemory, permitted, viewContains, fresh, Ne.symm (Nat.ne_of_lt old)]
    have above : memory.nextIdentity ≤ object.allocation :=
      Nat.le_of_eq (congrArg Reference.allocation created.start).symm
    exact ih.trans ((charged.weaken created.allocations.next).trans
      (setSlot_memory_below (field := ⟨object.allocation, offset⟩) _ above _))

#print axioms ObjectAllocationEffect.memoryBelow

/-- Object creation never changes the static field registry. -/
theorem ObjectAllocationEffect.registry {memory result : Memory} {type : RuntimeType}
    {object : Reference}
    (effect : ObjectAllocationEffect memory type object result) :
    result.staticBindings = memory.staticBindings := by
  induction effect with
  | fresh _ allocation =>
    unfold allocate at allocation
    split at allocation <;> try cases allocation
    split at allocation <;> cases allocation
    rfl
  | field _ _ allocation ih =>
    unfold allocate at allocation
    split at allocation <;> try cases allocation
    split at allocation <;> cases allocation
    exact ih

#print axioms ObjectAllocationEffect.registry

/-- In well-formed memory with budget for it, an instance of fewer than `nativeLimit` bytes is
    allocated at the next identity, giving `objectMemory`. -/
theorem allocateObject_ok {memory : Memory} (formed : memory.WellFormed) (type : RuntimeType)
    {size : Nat} (affordable : size ≤ memory.heapBudget.getD size) (bounded : size < nativeLimit) :
    allocateObject memory type size =
      .ok (⟨memory.nextIdentity, 0⟩, objectMemory memory type size) := by
  have unused : memory.allocations memory.nextIdentity = none := by
    cases found : memory.allocations memory.nextIdentity with
    | none => rfl
    | some allocation => exact absurd (formed.allocations _ _ found).1 (Nat.lt_irrefl _)
  have aligned : 0 < objectAlignment := by decide
  simp only [allocateObject, allocate, Allocation.valid, objectMemory, arrayMemory, unused,
    bounded, aligned, Nat.not_lt.mpr affordable, checkedAt, Except.mapError, Bind.bind,
    Except.bind, Pure.pure, Except.pure, decide_true, List.all_cons, List.all_nil,
    Nat.le_refl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
    Option.isSome_none, Except.ok.injEq, Prod.mk.injEq, true_and]
  congr 1
  funext identity offset
  by_cases same : identity = memory.nextIdentity <;> simp [same]

#print axioms allocateObject_ok

/-- Without budget for it, `newobj` fails with `allocationFailure`, before any allocation. -/
theorem allocateObject_insufficient {memory : Memory} (type : RuntimeType) {size : Nat}
    (insufficient : memory.heapBudget.getD size < size) :
    allocateObject memory type size =
      .error (.allocationFailure size (memory.heapBudget.getD size)) := by
  simp [allocateObject, insufficient, Bind.bind, Except.bind]

#print axioms allocateObject_insufficient

/-- A successful `newarr` of a class is an allocation of an instance of its array type. -/
theorem newReferenceArray_allocation {memory result : Memory} {element : CIL.Extraction.TypeExpr}
    {length : CIL.Value} {array : Reference}
    (success : newReferenceArray memory element length = .ok (array, result)) :
    ∃ size, allocateObject memory (referenceArrayType element) size = .ok (array, result) := by
  unfold newReferenceArray at success
  cases length <;> simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  all_goals try cases success
  all_goals repeat' split at success
  all_goals first | cases success | exact ⟨_, success⟩

#print axioms newReferenceArray_allocation

/-- `newarr` of a decodable, supported `length` of class references allocates an object of the
    array type with one slot per element; the allocation alone decides success. -/
theorem newReferenceArray_decoded (memory : Memory) (element : CIL.Extraction.TypeExpr)
    {value : CIL.Value} {length : Nat}
    (decoded : value = .i32 (BitVec.ofNat 32 length) ∨ value = .i64 (BitVec.ofNat 64 length))
    (small : length < 2^31) (bounded : length ≤ maxArrayLength) :
    newReferenceArray memory element value =
      allocateObject memory (referenceArrayType element) (objectFieldSlot * length) := by
  have toNat32 : (BitVec.ofNat 32 length).toNat = length := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have toNat64 : (BitVec.ofNat 64 length).toNat = length := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have toInt32 : (BitVec.ofNat 32 length).toInt = length := by
    rw [BitVec.toInt_eq_toNat_cond, toNat32]; split <;> omega
  have toInt64 : (BitVec.ofNat 64 length).toInt = length := by
    rw [BitVec.toInt_eq_toNat_cond, toNat64]; split <;> omega
  have within : ¬ maxArrayLength < length := Nat.not_lt.mpr bounded
  rcases decoded with rfl | rfl <;>
    simp only [newReferenceArray, toInt32, toInt64, Bind.bind, Except.bind, Pure.pure,
      Except.pure, Int.toNat_natCast, Int.natCast_nonneg, Int.not_lt.mpr, within,
      ite_false, gt_iff_lt]

#print axioms newReferenceArray_decoded

/-- In well-formed memory with budget for it, `newarr` of `length` class references allocates a
    fresh array at the next identity, all of whose slots hold null. -/
theorem newReferenceArray_ok {memory : Memory} (formed : memory.WellFormed)
    (element : CIL.Extraction.TypeExpr) {value : CIL.Value} {length : Nat}
    (decoded : value = .i32 (BitVec.ofNat 32 length) ∨ value = .i64 (BitVec.ofNat 64 length))
    (small : length < 2^31) (bounded : length ≤ maxArrayLength)
    (affordable : objectFieldSlot * length ≤ memory.heapBudget.getD (objectFieldSlot * length)) :
    newReferenceArray memory element value =
      .ok (⟨memory.nextIdentity, 0⟩,
        objectMemory memory (referenceArrayType element) (objectFieldSlot * length)) := by
  have native : objectFieldSlot * length < nativeLimit := by
    simp only [objectFieldSlot, nativeLimit]; omega
  rw [newReferenceArray_decoded memory element decoded small bounded]
  exact allocateObject_ok formed _ affordable native

#print axioms newReferenceArray_ok

/-- Without budget for its slots, `newarr` of `length` class references fails with the model's
    `allocationFailure`, which is not a CLR exception. -/
theorem newReferenceArray_insufficient (memory : Memory) (element : CIL.Extraction.TypeExpr)
    {value : CIL.Value} {length : Nat}
    (decoded : value = .i32 (BitVec.ofNat 32 length) ∨ value = .i64 (BitVec.ofNat 64 length))
    (small : length < 2^31) (bounded : length ≤ maxArrayLength)
    (short : memory.heapBudget.getD (objectFieldSlot * length) < objectFieldSlot * length) :
    newReferenceArray memory element value =
      .error (.allocationFailure (objectFieldSlot * length) (memory.heapBudget.getD (objectFieldSlot * length))) := by
  rw [newReferenceArray_decoded memory element decoded small bounded]
  exact allocateObject_insufficient _ short

#print axioms newReferenceArray_insufficient

/-- `newarr` of a class with a negative length throws `OverflowException` before allocating. -/
theorem newReferenceArray_negative (memory : Memory) (element : CIL.Extraction.TypeExpr)
    (bits : BitVec 32) (negative : bits.toInt < 0) :
    newReferenceArray memory element (.i32 bits) =
      .error (.thrown .overflow) := by
  simp [newReferenceArray, negative, Bind.bind, Except.bind, Pure.pure, Except.pure]

#print axioms newReferenceArray_negative

end CIL.Safety
