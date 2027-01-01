import CIL.Safety.NullAccess
import CIL.Safety.StepComposition

/-!
# Listed accesses raise exactly for a null address

`CIL.Safety.accessedAddresses` lists the instructions and runtime models that access memory through
an address, with the stack positions of their addresses. `step_raises_null_iff` states that each of
them reaches `NullReferenceException` exactly when such an address is null. The lemmas before it
show, one operation at a time, that an operation which completes through some address reports a
null dereference once null replaces that address. A new listed operation needs a lemma here, so the
list cannot name an operation that fails at null for another reason or does not fail there.
-/

namespace CIL.Safety

/-- `hold` makes a managed pointer from an address, writable or read-only. -/
def HoldsPointer (hold : ManagedReference → Value) : Prop :=
  hold = .reference ∨ hold = .readOnlyReference

/-- `run` faults as a null dereference on `stack` with the pointer at `position` null. -/
def FaultsAtNull (run : List Value → ExecutionResult α) (stack : List Value) (position : Nat)
    (hold : ManagedReference → Value) : Prop :=
  ∃ width, run (stack.set position (hold .null)) = .error (.memory .nullDereference .null width)

/-- A scalar or vector load through null is a null dereference at every width. -/
theorem loadValue_null (memory : Memory) (width : Nat) (signed : Bool) :
    loadValue memory .null width signed = .error (.memory .nullDereference .null width) := by
  simp only [loadValue, dereference]
  split <;> rfl

#print axioms loadValue_null

/-- A load that keeps initialization flags is a null dereference through null. -/
theorem loadSnapshot_null (memory : Memory) (shape : CIL.SnapshotShape) :
    loadSnapshot memory .null shape = .error (.memory .nullDereference .null 0) := rfl

#print axioms loadSnapshot_null

/-- A value that can be stored at some address faults as a null dereference at null. -/
theorem storeValue_null {memory after : Memory} {reference : ManagedReference} {value : CIL.Value}
    (stored : storeValue memory reference value = .ok after) :
    storeValue memory .null value = .error (.memory .nullDereference .null 0) := by
  simp only [storeValue, referenceAt_null, Bind.bind, Except.bind] at stored ⊢
  split at stored
  · cases stored
  · rename_i known
    rw [ite_eq_right known]
    cases value <;> first | rfl | (cases stored; done) | skip
    dsimp only at stored ⊢
    split at stored
    · rename_i admitted
      rw [ite_eq_left admitted]
    · cases stored

#print axioms storeValue_null

/-- A kind of value that loads from some address is a null dereference from null. -/
theorem loadTransfer_null {memory : Memory} {reference : ManagedReference}
    {kind : CIL.TransferKind} {value : CIL.Value}
    (loaded : loadTransfer memory reference kind = .ok value) :
    ∃ width, loadTransfer memory .null kind = .error (.memory .nullDereference .null width) := by
  cases kind with
  | snapshot shape => exact ⟨0, rfl⟩
  | scalar width signed =>
    unfold loadTransfer at loaded ⊢
    dsimp only at loaded ⊢
    split at loaded
    · rename_i admitted
      exact ⟨width, by rw [ite_eq_left admitted]; exact loadValue_null memory width signed⟩
    · cases loaded

#print axioms loadTransfer_null

/-- A typed store through null is a null dereference, whatever the value. -/
theorem storeTransfer_null (memory : Memory) (kind : CIL.TransferKind) (value : CIL.Value) :
    storeTransfer memory .null kind value = .error (.memory .nullDereference .null 0) := rfl

#print axioms storeTransfer_null

/-- A pointer has no unspecified bits, so putting another in its place keeps the operand check. -/
theorem unspecifiedOperands_set {hold : ManagedReference → Value} (pointer : HoldsPointer hold)
    {live address : ManagedReference} : ∀ (count position : Nat) (stack : List Value),
    stack[position]? = some (hold live) →
    unspecifiedOperands count (stack.set position (hold address)) = unspecifiedOperands count stack
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | count + 1, 0, head :: rest, held => by
    cases held
    rcases pointer with rfl | rfl <;> rfl
  | count + 1, position + 1, head :: rest, held => by
    have tail := unspecifiedOperands_set pointer (address := address) count position rest held
    simp only [unspecifiedOperands, List.set_cons_succ, List.take_succ_cons, List.any_cons]
      at tail ⊢
    rw [tail]

#print axioms unspecifiedOperands_set

section

variable {stack : List Value} {memory : Memory} {result : Memory × List Value} {position : Nat}
  {hold : ManagedReference → Value} {live : ManagedReference}

/-- A copy of some bytes faults at null in place of its source or its destination. -/
theorem copyBlockBytes_null {alignment : Nat} (pointer : HoldsPointer hold)
    (listed : position ∈ memoryAddresses (.copyBlock alignment) stack)
    (held : stack[position]? = some (hold live))
    (works : copyBlockBytes alignment stack memory = .ok result) :
    FaultsAtNull (copyBlockBytes alignment · memory) stack position hold := by
  unfold copyBlockBytes at works
  split at works <;> try contradiction
  all_goals
    rename_i count source destination rest
    have nonzero : count ≠ 0 := by
      intro zero
      simp [memoryAddresses, memoryAddresses.zeroCount, zero] at listed
    have width : count.toNat ≠ 0 := by simpa [← BitVec.toNat_inj] using nonzero
    simp only [memoryAddresses, memoryAddresses.zeroCount, nonzero, decide_false,
      Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at listed
    refine ⟨0, ?_⟩
    rcases pointer with rfl | rfl <;> rcases listed with rfl | rfl <;> cases held
    all_goals
      first
      | solve | simp [copyBlockBytes, referenceAt, width, Bind.bind, Except.bind]
      | cases source <;> simp_all [copyBlockBytes, referenceAt, Bind.bind, Except.bind]

#print axioms copyBlockBytes_null

/-- A fill of some bytes faults at null in place of its destination. -/
theorem initBlockBytes_null {alignment : Nat} (pointer : HoldsPointer hold)
    (listed : position ∈ memoryAddresses (.initBlock alignment) stack)
    (held : stack[position]? = some (hold live))
    (works : initBlockBytes alignment stack memory = .ok result) :
    FaultsAtNull (initBlockBytes alignment · memory) stack position hold := by
  unfold initBlockBytes at works
  split at works
  · rename_i count value destination rest
    have nonzero : count ≠ 0 := by
      intro zero
      simp [memoryAddresses, memoryAddresses.zeroCount, zero] at listed
    have width : count.toNat ≠ 0 := by simpa [← BitVec.toNat_inj] using nonzero
    simp only [memoryAddresses, memoryAddresses.zeroCount, nonzero, decide_false,
      Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    refine ⟨0, ?_⟩
    rcases pointer with rfl | rfl <;> cases held
    simp [initBlockBytes, referenceAt, width, Bind.bind, Except.bind]
  · cases works

#print axioms initBlockBytes_null

/-- `Unsafe.Read` and `Unsafe.Write` fault at null in place of their pointer. -/
theorem pointerTransfer_null {kind : CIL.TransferKind} {alignment : Nat} {store : Bool}
    (pointer : HoldsPointer hold)
    (listed : position ∈ memoryAddresses (.pointerTransfer kind alignment store) stack)
    (held : stack[position]? = some (hold live))
    (works : pointerTransferInstruction kind alignment store stack memory = .ok result) :
    FaultsAtNull (pointerTransferInstruction kind alignment store · memory) stack position
      hold := by
  unfold pointerTransferInstruction at works
  split at works
  all_goals first | (cases works; done) | skip
  all_goals
    simp only [memoryAddresses, Bool.false_eq_true, ite_true, ite_false, List.mem_singleton]
      at listed
    subst listed
    rcases pointer with rfl | rfl <;> cases held <;> exact ⟨0, rfl⟩

#print axioms pointerTransfer_null

/-- An unsafe vector load or store at no element offset faults at null. -/
theorem vectorUnsafe_null {width : CIL.UnsafeVectorWidth} {elementSize : Nat}
    {store offset : Bool} (pointer : HoldsPointer hold)
    (listed : position ∈ memoryAddresses (.vectorUnsafe width elementSize store offset) stack)
    (held : stack[position]? = some (hold live))
    (works : vectorUnsafeInstruction width elementSize store offset stack memory = .ok result) :
    FaultsAtNull (vectorUnsafeInstruction width elementSize store offset · memory) stack position
      hold := by
  unfold vectorUnsafeInstruction at works
  split at works
  all_goals first | (cases works; done) | skip
  all_goals
    simp only [memoryAddresses, List.mem_singleton, List.mem_ite_nil_right] at listed
    first | subst listed | obtain ⟨zero, rfl⟩ := listed
    rcases pointer with rfl | rfl <;> cases held
  all_goals first
    | exact ⟨0, rfl⟩
    | (obtain ⟨_, _, refused⟩ := except_bind_ok works
       cases refused
       done)
    | exact ⟨_, by simp only [List.set_cons_zero, vectorUnsafeInstruction, loadValue_null]; rfl⟩
    | (obtain ⟨_, stored, _⟩ := except_bind_ok works
       exact ⟨0, by
         simp only [List.set_cons_zero, vectorUnsafeInstruction, storeValue_null stored]; rfl⟩)

#print axioms vectorUnsafe_null

/-- `Math.BigMul` and `Math.DivRem` fault at a null out reference once their arithmetic
    succeeds. -/
theorem wideArithmetic_null {operation : CIL.MemoryOp} (pointer : HoldsPointer hold)
    (wide : (∃ signed, operation = .bigMul64 signed) ∨ ∃ width, operation = .divRemOut width)
    (held : stack[0]? = some (hold live))
    (works : wideArithmeticInstruction operation stack memory = .ok result) :
    FaultsAtNull (wideArithmeticInstruction operation · memory) stack 0 hold := by
  unfold wideArithmeticInstruction at works
  split at works
  all_goals first | (cases works; done) | skip
  all_goals rcases pointer with rfl | rfl <;> cases held
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  all_goals
    split at works
    · cases works
    · rename_i divided
      exact ⟨0, by simp only [List.set_cons_zero, wideArithmeticInstruction, divided]; rfl⟩

#print axioms wideArithmetic_null

/-- A `BinaryPrimitives` try-read faults at a null out reference, also from a short span. -/
theorem binaryRead_null {width : Nat} {signed bigEndian trying : Bool}
    (pointer : HoldsPointer hold)
    (listed : position ∈ memoryAddresses (.binaryRead width signed bigEndian trying) stack)
    (held : stack[position]? = some (hold live))
    (works : binaryTransferInstruction width signed bigEndian true trying stack memory =
      .ok result) :
    FaultsAtNull (binaryTransferInstruction width signed bigEndian true trying · memory) stack
      position hold := by
  cases trying
  · cases listed
  simp only [memoryAddresses, ite_true, List.mem_singleton] at listed
  subst listed
  unfold binaryTransferInstruction at works
  split at works
  all_goals first | contradiction | (cases works; done) | skip
  rcases pointer with rfl | rfl <;> cases held
  obtain ⟨_, valid, works⟩ := except_bind_ok works
  split at works
  · cases works
  rename_i bytes
  refine ⟨0, ?_⟩
  simp only [List.set_cons_zero, binaryTransferInstruction, valid, ok_bind_eq, bytes,
    Bool.false_eq_true, ite_false]
  dsimp only at works
  split at works <;> rename_i fits
  · obtain ⟨_, loaded, works⟩ := except_bind_ok works
    obtain ⟨_, ordered, _⟩ := except_bind_ok works
    simp only [fits, ite_true, loaded, ok_bind_eq, ordered, storeTransfer_null, error_bind_eq]
  · rw [ok_bind_eq] at works
    obtain ⟨_, ordered, _⟩ := except_bind_ok works
    simp only [fits, ite_false, ok_bind_eq, ordered, storeTransfer_null, error_bind_eq]

#print axioms binaryRead_null

/-- `MemoryMarshal.TryRead` faults at a null out reference, also from a short span. -/
theorem marshalRead_null {kind : CIL.TransferKind} {trying : Bool} (pointer : HoldsPointer hold)
    (listed : position ∈ memoryAddresses (.marshalRead kind trying) stack)
    (held : stack[position]? = some (hold live))
    (works : otherMemoryInstruction (.marshalRead kind trying) stack memory = .ok result) :
    FaultsAtNull (otherMemoryInstruction (.marshalRead kind trying) · memory) stack position
      hold := by
  cases trying
  · cases listed
  simp only [memoryAddresses, ite_true, List.mem_singleton] at listed
  subst listed
  rcases stack with _ | ⟨first, _ | ⟨second, rest⟩⟩
  · cases held
  · rcases pointer with rfl | rfl <;> cases held <;> cases works
  rcases pointer with rfl | rfl <;> cases held <;> cases second
  all_goals first | (cases works; done) | skip
  obtain ⟨_, valid, works⟩ := except_bind_ok works
  split at works
  · cases works
  rename_i bytes
  refine ⟨0, ?_⟩
  simp only [List.set_cons_zero, otherMemoryInstruction, valid, ok_bind_eq, bytes,
    Bool.false_eq_true, ite_false]
  dsimp only at works
  split at works <;> rename_i fits
  · obtain ⟨_, loaded, _⟩ := except_bind_ok works
    simp only [fits, ite_true, loaded, ok_bind_eq, storeTransfer_null, error_bind_eq]
  · simp only [fits, ite_false, storeTransfer_null, error_bind_eq]

#print axioms marshalRead_null

/-- `MemoryMarshal.Write` and `TryWrite` fault at a null source once the span is long enough. -/
theorem marshalWrite_null {kind : CIL.TransferKind} {trying : Bool} (pointer : HoldsPointer hold)
    (listed : position ∈ memoryAddresses (.marshalWrite kind trying) stack)
    (held : stack[position]? = some (hold live))
    (works : otherMemoryInstruction (.marshalWrite kind trying) stack memory = .ok result) :
    FaultsAtNull (otherMemoryInstruction (.marshalWrite kind trying) · memory) stack position
      hold := by
  rcases stack with _ | ⟨first, _ | ⟨second, rest⟩⟩
  · cases listed
  · cases listed
  cases second <;> first | (cases listed; done) | skip
  simp only [memoryAddresses, List.mem_ite_nil_right, List.mem_singleton] at listed
  obtain ⟨fits, rfl⟩ := listed
  rcases pointer with rfl | rfl <;> cases held
  all_goals
    obtain ⟨_, valid, works⟩ := except_bind_ok works
    split at works
    · cases works
    rename_i bytes
    split at works
    · cases works
    rename_i writable
    rw [ite_eq_right (Nat.not_lt.mpr fits)] at works
    obtain ⟨_, loaded, _⟩ := except_bind_ok works
    obtain ⟨width, faulted⟩ := loadTransfer_null loaded
    refine ⟨width, ?_⟩
    simp only [List.set_cons_zero, otherMemoryInstruction, valid, ok_bind_eq, bytes, writable,
      Nat.not_lt.mpr fits, faulted, error_bind_eq, Bool.false_eq_true, ite_false]

#print axioms marshalWrite_null

/-- `CompareTo` on an integer faults at a null receiver. -/
theorem primitiveCompare_null {width : Nat} {signed : Bool} (pointer : HoldsPointer hold)
    (held : stack[1]? = some (hold live))
    (works : primitiveCompareInstruction width signed stack memory = .ok result) :
    FaultsAtNull (primitiveCompareInstruction width signed · memory) stack 1 hold := by
  unfold primitiveCompareInstruction at works
  split at works
  all_goals first | (cases works; done) | skip
  all_goals
    rcases pointer with rfl | rfl <;> cases held
    exact ⟨width / 8, by
      simp only [List.set_cons_succ, List.set_cons_zero, primitiveCompareInstruction,
        primitiveCompareValue, loadValue_null, error_bind_eq]⟩

#print axioms primitiveCompare_null

/-- A `Nullable<T>` member that takes a receiver faults at a null one. -/
theorem nullable_null {operation : CIL.NullableOperation} {width : Nat} {signed : Bool}
    (pointer : HoldsPointer hold)
    (listed : position ∈ memoryAddresses (.nullable operation width signed) stack)
    (held : stack[position]? = some (hold live))
    (works : nullableInstruction operation width signed stack memory = .ok result) :
    FaultsAtNull (nullableInstruction operation width signed · memory) stack position hold := by
  unfold nullableInstruction at works
  split at works
  all_goals first | (cases works; done) | (cases listed; done) | skip
  all_goals
    simp only [memoryAddresses, List.mem_singleton] at listed
    subst listed
    rcases pointer with rfl | rfl <;> cases held
  all_goals first
    | exact ⟨0, rfl⟩
    | (refine ⟨1, ?_⟩
       simp only [List.set_cons_zero, nullableInstruction, loadValue_null, error_bind_eq]
       done)
    | skip
  all_goals
    split at works
    · rename_i number admitted
      simp only [FaultsAtNull, List.set_cons_succ, List.set_cons_zero, nullableInstruction,
        admitted, referenceAt_null, loadValue_null, error_bind_eq]
      exact ⟨_, rfl⟩
    · cases works

#print axioms nullable_null

/-- Every listed memory operation faults at null in place of a listed address. -/
theorem memoryInstruction_null {operation : CIL.MemoryOp} (pointer : HoldsPointer hold)
    (listed : position ∈ memoryAddresses operation stack)
    (held : stack[position]? = some (hold live))
    (works : memoryInstruction operation stack memory = .ok result) :
    FaultsAtNull (memoryInstruction operation · memory) stack position hold := by
  have checked := unspecifiedOperands_set pointer (address := .null) operation.argumentCount
    position stack held
  unfold FaultsAtNull
  unfold memoryInstruction at works ⊢
  dsimp only
  rw [checked]
  split at works
  · cases works
  rename_i specified
  simp only [specified, Bool.false_eq_true, ite_false]
  cases operation
  case copyBlock => exact copyBlockBytes_null pointer listed held works
  case initBlock => exact initBlockBytes_null pointer listed held works
  case pointerTransfer => exact pointerTransfer_null pointer listed held works
  case vectorUnsafe => exact vectorUnsafe_null pointer listed held works
  case bigMul64 =>
    cases List.mem_singleton.mp listed
    exact wideArithmetic_null pointer (.inl ⟨_, rfl⟩) held works
  case divRemOut =>
    cases List.mem_singleton.mp listed
    exact wideArithmetic_null pointer (.inr ⟨_, rfl⟩) held works
  case binaryRead => exact binaryRead_null pointer listed held works
  case marshalRead => exact marshalRead_null pointer listed held works
  case marshalWrite => exact marshalWrite_null pointer listed held works
  case primitiveCompare =>
    cases List.mem_singleton.mp listed
    exact primitiveCompare_null pointer held works
  case nullable => exact nullable_null pointer listed held works
  all_goals cases listed

#print axioms memoryInstruction_null

/-- A wide vector load or store, as `ldobj` and `stobj` of a vector run it. -/
theorem vectorObject_null {operation : CIL.MemoryOp} (pointer : HoldsPointer hold)
    (vector : (position = 0 ∧ operation ∈ [.load128, .load256, .load512]) ∨
      (position = 1 ∧ operation ∈ [.store128, .store256, .store512]))
    (held : stack[position]? = some (hold live))
    (works : memoryInstruction operation stack memory = .ok result) :
    FaultsAtNull (memoryInstruction operation · memory) stack position hold := by
  have checked := unspecifiedOperands_set pointer (address := .null) operation.argumentCount
    position stack held
  unfold FaultsAtNull
  unfold memoryInstruction at works ⊢
  dsimp only
  rw [checked]
  split at works
  · cases works
  rename_i specified
  simp only [specified, Bool.false_eq_true, ite_false]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at vector
  rcases vector with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  all_goals
    dsimp only at works ⊢
    unfold otherMemoryInstruction at works
    split at works
    all_goals first | contradiction | (cases works; done) | skip
  all_goals rcases pointer with rfl | rfl <;> cases held
  all_goals first
    | (simp only [List.set_cons_zero, otherMemoryInstruction, loadValue_null, error_bind_eq]
       exact ⟨_, rfl⟩)
    | (obtain ⟨_, stored, _⟩ := except_bind_ok works
       simp only [List.set_cons_succ, List.set_cons_zero, otherMemoryInstruction,
         storeValue_null stored, error_bind_eq]
       exact ⟨_, rfl⟩)

#print axioms vectorObject_null

/-- A typed transfer faults at null in place of its address. -/
theorem transferValues_null {kind : CIL.TransferKind} {store : Bool} (pointer : HoldsPointer hold)
    (listed : position = if store then 1 else 0)
    (held : stack[position]? = some (hold live))
    (works : transferValues kind store stack memory = .ok result) :
    FaultsAtNull (transferValues kind store · memory) stack position hold := by
  subst listed
  unfold transferValues at works
  split at works
  all_goals first | (cases works; done) | skip
  all_goals
    try simp only [Bool.false_eq_true, ite_true, ite_false] at held ⊢
  -- Vectors
  case h_9 | h_11 | h_13 =>
    exact vectorObject_null pointer (.inl ⟨rfl, by simp⟩) held works
  case h_10 | h_12 | h_14 =>
    exact vectorObject_null pointer (.inr ⟨rfl, by simp⟩) held works
  all_goals rcases pointer with rfl | rfl <;> cases held
  -- Scalar loads
  case h_1.inl.refl | h_2.inr.refl =>
    split at works
    · rename_i admitted
      simp only [FaultsAtNull, List.set_cons_zero, transferValues, admitted, ite_true,
        loadValue_null, error_bind_eq]
      exact ⟨_, rfl⟩
    · cases works
  -- Aggregate loads
  case h_5.inl.refl | h_6.inr.refl => exact ⟨_, rfl⟩
  -- Stores
  case h_3.inl.refl =>
    dsimp only at works
    split at works
    all_goals first | (cases works; done) | exact ⟨_, rfl⟩
  all_goals
    split at works
    · cases works
    · rename_i admitted
      simp only [FaultsAtNull, List.set_cons_succ, List.set_cons_zero, transferValues, admitted,
        ite_false, Bool.false_eq_true, referenceAt_null, error_bind_eq]
      exact ⟨_, rfl⟩

#print axioms transferValues_null

/-- A typed transfer that checks its operands first faults at null. -/
theorem observedTransfer_null {kind : CIL.TransferKind} {store : Bool}
    (pointer : HoldsPointer hold) (listed : position = if store then 1 else 0)
    (held : stack[position]? = some (hold live))
    (works : observedTransfer kind store stack memory = .ok result) :
    FaultsAtNull (observedTransfer kind store · memory) stack position hold := by
  unfold observedTransfer at works
  by_cases unknown : unspecifiedOperands (if store then 2 else 1) stack = true
  · rw [ite_eq_left unknown] at works
    cases works
  rw [ite_eq_right unknown] at works
  obtain ⟨width, faulted⟩ := transferValues_null pointer listed held works
  refine ⟨width, ?_⟩
  unfold observedTransfer
  dsimp only
  rw [unspecifiedOperands_set pointer _ position stack held, ite_eq_right unknown]
  exact faulted

#print axioms observedTransfer_null

/-- The transfer of `ldobj` or `stobj`, apart from a span load. -/
theorem transferObject_null {shape : ValueShape} {store : Bool} (pointer : HoldsPointer hold)
    (listed : position = if store then 1 else 0)
    (held : stack[position]? = some (hold live))
    (works : transferObject shape store stack memory = .ok result) :
    FaultsAtNull (transferObject shape store · memory) stack position hold := by
  unfold transferObject at works
  split at works
  all_goals first | (cases works; done) | skip
  case h_1 | h_2 | h_3 => exact observedTransfer_null pointer listed held works
  case h_4 | h_5 | h_6 => exact vectorObject_null pointer (.inl ⟨listed, by simp⟩) held works
  case h_7 | h_8 | h_9 => exact vectorObject_null pointer (.inr ⟨listed, by simp⟩) held works
  case h_10 | h_11 =>
    subst listed
    rcases stack with _ | ⟨first, rest⟩
    · cases held
    · rcases pointer with rfl | rfl <;> cases held <;> exact ⟨0, rfl⟩

#print axioms transferObject_null

/-- `ldfld` through a managed pointer faults at null. -/
theorem fieldLoad_null {body : CIL.Method} {field : CIL.Extraction.FieldRef}
    (pointer : HoldsPointer hold) (held : stack[0]? = some (hold live))
    (works : fieldLoad body field stack memory = .ok result) :
    FaultsAtNull (fieldLoad body field · memory) stack 0 hold := by
  rcases stack with _ | ⟨first, rest⟩
  · cases held
  unfold fieldLoad at works
  split at works <;> rename_i shape <;> rcases pointer with rfl | rfl <;> cases held
  all_goals first
    | (cases works; done)
    | (simp only [classFieldLoad] at works; cases works; done)
    | exact ⟨0, by simp only [List.set_cons_zero, fieldLoad, shape]; rfl⟩

#print axioms fieldLoad_null

/-- A store to a primitive or vector field faults at a null receiver. -/
theorem storeValueField_null {offset width : Nat} {first : Value} {rest : List Value}
    (pointer : HoldsPointer hold)
    (works : storeValueField offset width (first :: hold live :: rest) memory = .ok result) :
    storeValueField offset width (first :: hold .null :: rest) memory =
      .error (.memory .nullDereference .null 0) := by
  have checked := unspecifiedOperands_set pointer (live := live) (address := .null) 2 1
    (first :: hold live :: rest) rfl
  simp only [List.set_cons_succ, List.set_cons_zero] at checked
  unfold storeValueField at works ⊢
  rw [checked]
  split at works
  · cases works
  rename_i specified
  rw [ite_eq_right specified]
  rcases pointer with rfl | rfl <;> split at works
  all_goals first | (cases works; done) | skip
  all_goals simp_all

#print axioms storeValueField_null

/-- A store to a struct field faults at a null receiver. -/
theorem storeAggregateField_null {offset size : Nat} {first : Value} {rest : List Value}
    (pointer : HoldsPointer hold)
    (works : storeAggregateField offset size (first :: hold live :: rest) memory = .ok result) :
    storeAggregateField offset size (first :: hold .null :: rest) memory =
      .error (.memory .nullDereference .null 0) := by
  have checked := unspecifiedOperands_set pointer (live := live) (address := .null) 2 1
    (first :: hold live :: rest) rfl
  simp only [List.set_cons_succ, List.set_cons_zero] at checked
  unfold storeAggregateField at works ⊢
  rw [checked]
  split at works
  · cases works
  rename_i specified
  rw [ite_eq_right specified]
  rcases pointer with rfl | rfl <;> split at works
  all_goals first | (cases works; done) | skip
  all_goals
    split at works
    · cases works
    · rename_i admitted
      simp_all [referenceAt_null]

#print axioms storeAggregateField_null

/-- A store to a span field faults at a null receiver. -/
theorem storeSpanFieldValue_null {offset width : Nat} {writable : Bool} {first : Value}
    {rest : List Value} (pointer : HoldsPointer hold)
    (works : storeSpanFieldValue offset width writable (first :: hold live :: rest) memory =
      .ok result) :
    storeSpanFieldValue offset width writable (first :: hold .null :: rest) memory =
      .error (.memory .nullDereference .null 0) := by
  rcases pointer with rfl | rfl
  · cases first <;> rfl
  · cases first <;> cases works

#print axioms storeSpanFieldValue_null

/-- `stfld` through a managed pointer faults at null. -/
theorem fieldStore_null {body : CIL.Method} {field : CIL.Extraction.FieldRef}
    (pointer : HoldsPointer hold) (held : stack[1]? = some (hold live))
    (works : fieldStore body field stack memory = .ok result) :
    FaultsAtNull (fieldStore body field · memory) stack 1 hold := by
  rcases stack with _ | ⟨first, _ | ⟨second, rest⟩⟩
  · cases held
  · cases held
  unfold fieldStore at works
  obtain rfl : second = hold live := by simpa using held
  split at works <;> rename_i shape <;>
    simp only [FaultsAtNull, List.set_cons_succ, List.set_cons_zero, fieldStore, shape]
  case h_1 => rcases pointer with rfl | rfl <;> cases works
  case h_2 =>
    rename_i slot _
    rcases pointer with rfl | rfl <;> cases slot <;> cases first <;> cases works
  case h_3 => exact ⟨_, storeValueField_null pointer works⟩
  case h_4 => exact ⟨_, storeAggregateField_null pointer works⟩
  case h_5 => exact ⟨_, storeSpanFieldValue_null pointer works⟩
  case h_6 => cases works

#print axioms fieldStore_null

/-- `ldflda` through a managed pointer faults at null. -/
theorem fieldReference_null {body : CIL.Method} {field : CIL.Extraction.FieldRef}
    (pointer : HoldsPointer hold) (held : stack[0]? = some (hold live))
    (works : fieldReference body field stack memory = .ok result) :
    FaultsAtNull (fieldReference body field · memory) stack 0 hold := by
  rcases stack with _ | ⟨first, rest⟩
  · cases held
  unfold fieldReference at works
  split at works <;> rename_i shape <;> rcases pointer with rfl | rfl <;> cases held
  all_goals first
    | (cases works; done)
    | exact ⟨0, by simp only [List.set_cons_zero, fieldReference, shape]; rfl⟩

#print axioms fieldReference_null

/-- `ldind` faults at null. -/
theorem instruction_ldind_null {kind : NumericKind} (pointer : HoldsPointer hold)
    (held : stack[0]? = some (hold live)) :
    FaultsAtNull (instruction (.ldind kind) · memory) stack 0 hold := by
  rcases stack with _ | ⟨first, rest⟩
  · cases held
  · rcases pointer with rfl | rfl <;> cases kind <;> exact ⟨_, rfl⟩

#print axioms instruction_ldind_null

/-- `stind` faults at null in place of its address. -/
theorem instruction_stind_null {kind : NumericKind} (pointer : HoldsPointer hold)
    (held : stack[1]? = some (hold live))
    (works : instruction (.stind kind) stack memory = .ok result) :
    FaultsAtNull (instruction (.stind kind) · memory) stack 1 hold := by
  rcases stack with _ | ⟨first, _ | ⟨second, rest⟩⟩
  · cases held
  · cases held
  obtain rfl : second = hold live := by simpa using held
  rcases pointer with rfl | rfl <;> cases kind <;> rcases first with value | _ | _ | _ | _ | _
  all_goals first
    | (cases works; done)
    | (cases value <;> first
        | (cases works; done)
        | exact ⟨_, rfl⟩
        | (unfold instruction at works; split at works <;> cases works))

#print axioms instruction_stind_null

/-- `cpobj` faults at null in place of its source or its destination. -/
theorem copyInitializedBytes_null {size : Nat} (pointer : HoldsPointer hold)
    (listed : position ∈ [0, 1]) (held : stack[position]? = some (hold live))
    (works : copyInitializedBytes size stack memory = .ok result) :
    FaultsAtNull (copyInitializedBytes size · memory) stack position hold := by
  unfold copyInitializedBytes at works
  split at works
  · rename_i source destination rest
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    refine ⟨0, ?_⟩
    rcases pointer with rfl | rfl <;> rcases listed with rfl | rfl <;> cases held
    · rfl
    · cases source with
      | null => cases works
      | address source => rfl
  · cases works

#print axioms copyInitializedBytes_null

/-- `initobj` faults at null. -/
theorem initializeBytes_null {size : Nat} (pointer : HoldsPointer hold)
    (held : stack[0]? = some (hold live))
    (works : initializeBytes size stack memory = .ok result) :
    FaultsAtNull (initializeBytes size · memory) stack 0 hold := by
  unfold initializeBytes at works
  split at works
  · rcases pointer with rfl | rfl <;> cases held
    exact ⟨0, rfl⟩
  · cases works

#print axioms initializeBytes_null

end

section

variable {body : CIL.Method} {pc : Nat} {operation : CIL.Instruction} {args stack : List Value}
  {frame : Frame} {memory : Memory} {action : FrameAction} {position : Nat}
  {hold : ManagedReference → Value} {live : ManagedReference}

/-- A step that checks its operands and then runs `run` faults at null where `run` does. -/
theorem step_null_of_run {run : List Value → ExecutionResult (Memory × List Value)} {count : Nat}
    (pointer : HoldsPointer hold) (held : stack[position]? = some (hold live))
    (runs : ∀ operands, step body operation pc args frame operands memory =
      if unspecifiedOperands count operands then
        .error (.unsupported "Instruction observes unspecified vector bits")
      else do
        let (after, values) ← run operands
        return .next (pc + 1) values frame after)
    (faults : ∀ result, run stack = .ok result → FaultsAtNull run stack position hold)
    (works : step body operation pc args frame stack memory = .ok action) :
    FaultsAtNull (step body operation pc args frame · memory) stack position hold := by
  rw [runs] at works
  split at works
  · cases works
  rename_i specified
  obtain ⟨result, ran, _⟩ := except_bind_ok works
  obtain ⟨width, faulted⟩ := faults result ran
  refine ⟨width, ?_⟩
  dsimp only
  rw [runs, unspecifiedOperands_set pointer _ position stack held, ite_eq_right specified, faulted]
  rfl

#print axioms step_null_of_run

/-- A listed memory operation reads its operands from the stack as they are. -/
theorem modelStep_listed {model : CIL.MemoryOp} {operands : List Value}
    (listed : position ∈ memoryAddresses model stack) :
    modelStep (some (.memory model)) body pc frame operands memory =
      if unspecifiedOperands model.argumentCount operands then
        .error (.unsupported "Instruction observes unspecified vector bits")
      else do
        let (after, values) ← memoryInstruction model operands memory
        return .next (pc + 1) values frame after := by
  rw [modelStep_memory]
  cases model
  all_goals first | (cases listed; done) | rfl

#print axioms modelStep_listed

/-- At an operation that works through a live address at a listed position, null there is a null
    dereference. -/
theorem step_null (pointer : HoldsPointer hold)
    (listed : position ∈ accessedAddresses body pc operation stack)
    (held : stack[position]? = some (hold live))
    (works : step body operation pc args frame stack memory = .ok action) :
    FaultsAtNull (step body operation pc args frame · memory) stack position hold := by
  unfold accessedAddresses at listed
  split at listed
  -- Loads, in the order of the list
  case h_1 kind =>
    cases List.mem_singleton.mp listed
    exact step_null_of_run (count := 0) pointer held (fun _ => step_ldind_eq ..)
      (fun _ _ => instruction_ldind_null pointer held) works
  case h_2 type =>
    cases List.mem_singleton.mp listed
    cases span : CIL.Extraction.spanLocal type
    · refine step_null_of_run (count := 1)
        (run := (transferObject (body.valueShape type) false · memory)) pointer held
        (fun operands => ?_) (fun _ ran => transferObject_null pointer rfl held ran) works
      simp only [step_ldobj_arm, span, Bool.false_eq_true, ite_false, viewOperands,
        spanFieldOperands, Pure.pure, Except.pure, Bind.bind, Except.bind]
    · have shape : body.valueShape type = .span := by
        have test := valueShape_span_test body type
        rw [span] at test
        revert test
        cases body.valueShape type <;> simp
      rcases stack with _ | ⟨first, rest⟩
      · cases held
      · refine ⟨0, step_ldobj_span_null body pc args frame memory shape ?_ rest⟩
        rcases pointer with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
  case h_3 type =>
    cases List.mem_singleton.mp listed
    cases width : (body.valueShape type).size? with
    | none =>
      rcases stack with _ | ⟨first, rest⟩
      · cases held
      unfold step at works
      simp only [width] at works
      split at works
      · cases works
      rcases pointer with rfl | rfl <;> cases held <;> split at works <;> cases works
    | some size =>
      exact step_null_of_run pointer held
        (fun _ => step_initobj_eq body pc args frame memory width _)
        (fun _ ran => initializeBytes_null pointer held ran) works
  case h_4 field =>
    cases List.mem_singleton.mp listed
    exact step_null_of_run pointer held (step_ldfld_eq body pc args frame memory field)
      (fun _ ran => fieldLoad_null pointer held ran) works
  case h_5 field =>
    cases List.mem_singleton.mp listed
    exact step_null_of_run pointer held (step_ldflda_eq body pc args frame memory field)
      (fun _ ran => fieldReference_null pointer held ran) works
  -- Stores
  case h_6 kind =>
    cases List.mem_singleton.mp listed
    exact step_null_of_run (count := 0) pointer held (fun _ => step_stind_eq ..)
      (fun _ ran => instruction_stind_null pointer held ran) works
  case h_7 type =>
    cases List.mem_singleton.mp listed
    exact step_null_of_run pointer held (step_stobj_arm body pc args frame memory type)
      (fun _ ran => transferObject_null pointer rfl held ran) works
  case h_8 field =>
    cases List.mem_singleton.mp listed
    exact step_null_of_run pointer held (step_stfld_eq body pc args frame memory field)
      (fun _ ran => fieldStore_null pointer held ran) works
  -- Copies and blocks
  case h_9 type =>
    cases width : (body.valueShape type).size? with
    | none =>
      unfold step at works
      simp only [width] at works
      split at works <;> cases works
    | some size =>
      exact step_null_of_run pointer held
        (fun _ => step_cpobj_eq body pc args frame memory width _)
        (fun _ ran => copyInitializedBytes_null pointer listed held ran) works
  case h_10 alignment =>
    exact step_null_of_run (count := 3) (run := (copyBlockBytes alignment · memory)) pointer held
      (fun _ => by cil_kernel_rfl) (fun _ ran => copyBlockBytes_null pointer listed held ran) works
  case h_11 alignment =>
    exact step_null_of_run (count := 3) (run := (initBlockBytes alignment · memory)) pointer held
      (fun _ => by cil_kernel_rfl) (fun _ ran => initBlockBytes_null pointer listed held ran) works
  -- Runtime models
  case h_12 method prefixes =>
    split at listed
    case h_2 => cases listed
    rename_i link
    split at listed
    case h_2 => cases listed
    rename_i model found
    cases direct : prefixes.tail
    case true =>
      rw [step_call_eq, link, direct, callStep_none_tail] at works
      split at works <;> cases works
    have runs := step_call_model body pc args frame memory (prefixes := prefixes) link found direct
    cases model
    case memory model =>
      exact step_null_of_run pointer held (fun _ => (runs _).trans (modelStep_listed listed))
        (fun _ ran => memoryInstruction_null pointer listed held ran) works
    case typedTransfer kind store =>
      have at_position : position = if store then 1 else 0 := by
        cases store <;> exact List.mem_singleton.mp listed
      refine step_null_of_run (count := if store then 2 else 1)
        (run := (transferValues kind store · memory)) pointer held
        (fun operands => (step_call_typedTransfer body pc args frame memory link found direct
          operands).trans ?_)
        (fun _ ran => transferValues_null pointer at_position held ran) works
      unfold typedTransferCall observedTransfer
      by_cases unknown : unspecifiedOperands (if store then 2 else 1) operands = true
      · rw [ite_eq_left unknown, ite_eq_left unknown]
        rfl
      · rw [ite_eq_right unknown, ite_eq_right unknown]
    all_goals cases listed
  case h_13 => cases listed

#print axioms step_null

/-- Whether a listed operation accesses memory does not depend on the address. -/
theorem memoryAddresses_set {model : CIL.MemoryOp} {value : Value}
    (listed : position ∈ memoryAddresses model stack) :
    memoryAddresses model (stack.set position value) = memoryAddresses model stack := by
  cases model
  case copyBlock | initBlock =>
    rcases stack with _ | ⟨first, rest⟩
    · rfl
    · rcases position with _ | position
      · simp only [memoryAddresses] at listed
        split at listed <;> simp at listed
      · cases first <;> try rfl
        rename_i count
        cases count <;> rfl
  case vectorUnsafe width elementSize store offset =>
    cases offset
    · rfl
    rcases stack with _ | ⟨first, rest⟩
    · rfl
    · rcases position with _ | position
      · simp only [memoryAddresses] at listed
        split at listed
        · split at listed <;> simp at listed
        · cases listed
      · cases first <;> try rfl
        rename_i offset
        cases offset <;> rfl
  case marshalWrite kind trying =>
    rcases stack with _ | ⟨first, _ | ⟨second, rest⟩⟩
    · rfl
    · cases listed
    · rcases position with _ | position
      · cases second <;> rfl
      · simp only [memoryAddresses] at listed
        split at listed
        · split at listed <;> simp at listed
        · cases listed
  case nullable operation width signed => cases operation <;> rfl
  all_goals first | rfl | cases listed

#print axioms memoryAddresses_set

/-- Which operands an operation accesses memory through does not depend on those addresses. -/
theorem accessedAddresses_set {value : Value}
    (listed : position ∈ accessedAddresses body pc operation stack) :
    accessedAddresses body pc operation (stack.set position value) =
      accessedAddresses body pc operation stack := by
  unfold accessedAddresses at listed ⊢
  split at listed
  case h_10 | h_11 => exact memoryAddresses_set listed
  case h_12 method prefixes =>
    split at listed
    case h_2 => cases listed
    split at listed
    case h_2 => cases listed
    rename_i model _
    cases model
    case memory => exact memoryAddresses_set listed
    all_goals rfl
  all_goals rfl

#print axioms accessedAddresses_set

/-- An operation that accesses memory through null does not complete. -/
theorem step_accessesNull (null : accessesNull body pc operation stack = true) :
    step body operation pc args frame stack memory ≠ .ok action := by
  intro works
  obtain ⟨position, listed, held⟩ := List.any_eq_true.mp null
  obtain ⟨value, found, isNull⟩ : ∃ value, stack[position]? = some value ∧
      value.isNullPointer = true := by
    cases found : stack[position]? with
    | none => simp [found] at held
    | some value => exact ⟨value, rfl, by simpa [found] using held⟩
  simp only [Value.isNullPointer, Bool.or_eq_true, beq_iff_eq] at isNull
  obtain ⟨hold, pointer, rfl⟩ : ∃ hold, HoldsPointer hold ∧ value = hold .null := by
    rcases isNull with rfl | rfl
    · exact ⟨_, .inl rfl, rfl⟩
    · exact ⟨_, .inr rfl, rfl⟩
  obtain ⟨width, faulted⟩ := step_null pointer listed found works
  have same : stack.set position (hold .null) = stack := by
    obtain ⟨inside, atPosition⟩ := List.getElem?_eq_some_iff.mp found
    rw [← atPosition]
    exact List.set_getElem_self inside
  dsimp only at faulted
  rw [same, works] at faulted
  cases faulted

#print axioms step_accessesNull

/-- The runtime makes a `NullReferenceException` for a fault of an instruction other than
    `endfinally` exactly when the fault is a null dereference and a listed address is null. -/
theorem raisedException_null_iff {fault : ExecutionFault} (ordinary : operation ≠ .endfinally) :
    raisedException body pc operation stack fault none = some (.runtime .nullReference) ↔
      (∃ reference width, fault = .memory .nullDereference reference width) ∧
        accessesNull body pc operation stack = true := by
  have other : (operation matches .endfinally) = false := by
    cases operation <;> first | rfl | exact absurd rfl ordinary
  unfold raisedException
  split <;> simp_all

#print axioms raisedException_null_iff

/-- Every listed operation reaches `NullReferenceException` exactly when its address is null.
    `position` is a listed address of an operation that completes with the managed pointer
    `hold live` there. With `hold address` in its place and every other operand unchanged, the
    operation raises that exception if `address` is null, and raises it for no other address. -/
theorem step_raises_null_iff (pointer : HoldsPointer hold)
    (listed : position ∈ accessedAddresses body pc operation stack)
    (held : stack[position]? = some (hold live))
    (works : step body operation pc args frame stack memory = .ok action)
    (address : ManagedReference) :
    (∃ fault, step body operation pc args frame (stack.set position (hold address)) memory =
        .error fault ∧
      raisedException body pc operation (stack.set position (hold address)) fault none =
        some (.runtime .nullReference)) ↔ address = .null := by
  have ordinary : operation ≠ .endfinally := by
    rintro rfl
    cases listed
  have inside : position < stack.length := (List.getElem?_eq_some_iff.mp held).1
  simp only [raisedException_null_iff ordinary]
  constructor
  · rintro ⟨_, _, _, null⟩
    obtain ⟨other, otherListed, otherNull⟩ := List.any_eq_true.mp null
    rw [accessedAddresses_set listed] at otherListed
    by_cases same : position = other
    · subst same
      rw [List.getElem?_set_self inside] at otherNull
      rcases pointer with rfl | rfl <;> simpa [Value.isNullPointer] using otherNull
    · rw [List.getElem?_set_ne same] at otherNull
      exact absurd works (step_accessesNull (List.any_eq_true.mpr ⟨other, otherListed, otherNull⟩))
  · rintro rfl
    obtain ⟨width, faulted⟩ := step_null pointer listed held works
    refine ⟨_, faulted, ⟨_, _, rfl⟩, List.any_eq_true.mpr ⟨position, ?_, ?_⟩⟩
    · rw [accessedAddresses_set listed]
      exact listed
    · rw [List.getElem?_set_self inside]
      rcases pointer with rfl | rfl <;> rfl

#print axioms step_raises_null_iff

end

end CIL.Safety
