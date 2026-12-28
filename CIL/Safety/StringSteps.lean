import CIL.Safety.StringLemmas
import CIL.Safety.HeapObjectFacts

/-!
# Stepping string constructors

What `new string(char, int)` gives for each count, as proofs about extracted methods use it.
A negative count throws `ArgumentOutOfRangeException` (`stringFillInstruction_negative`).
Zero loads the interned empty literal as `ldstr ""` does (`stringFillInstruction_zero`).
A positive count within `maxStringLength` creates a fresh string at the next identity.
That holds in well-formed memory with budget for its bytes (`stringFillInstruction_fresh`).
`allocateString_ok` gives the creation itself.

`String.Create(length, state, action)` enters the callback that `stringCreateTarget` selects.
A negative length throws (`callbackCall_negative`).
Zero loads `""` without entering the callback (`callbackCall_zero`).
A positive length within `maxStringLength` enters it over a fresh string (`callbackCall_fresh`).
`callOperand`, `catalogOperand` and `ldftnOperand` name the site's operands from its equations.
-/

namespace CIL.Safety

/-- A negative count throws `ArgumentOutOfRangeException` before anything is allocated. -/
theorem stringFillInstruction_negative {count : BitVec 32} (character : BitVec 32)
    (rest : List Value) (memory : Memory) (negative : count.toInt < 0) :
    stringFillInstruction (.scalar (.i32 count) :: .scalar (.i32 character) :: rest) memory =
      .error (.thrown .argumentOutOfRange) := by
  simp only [stringFillInstruction, negative, ite_true]

#print axioms stringFillInstruction_negative

/-- A zero count loads the interned empty literal, exactly as `ldstr ""` does. -/
theorem stringFillInstruction_zero (character : BitVec 32) (rest : List Value) (memory : Memory) :
    stringFillInstruction (.scalar (.i32 0) :: .scalar (.i32 character) :: rest) memory =
      stringLiteralInstruction "" rest memory := by
  simp only [stringFillInstruction]
  rfl

#print axioms stringFillInstruction_zero

/-- In well-formed memory with budget for its bytes, a string is created at the next identity.
    It needs fewer than `nativeLimit` bytes, and it is a fresh instance of `stringType`.
    Code may access its code units alone. -/
theorem allocateString_ok {memory : Memory} (formed : memory.WellFormed) (units : List Nat)
    (affordable : (stringBytes units).length ≤ memory.heapBudget.getD (stringBytes units).length)
    (bounded : (stringBytes units).length < nativeLimit) :
    ∃ written, write (objectMemory memory stringType (stringBytes units).length)
        ⟨memory.nextIdentity, 0⟩ (stringBytes units) 1 = .ok written ∧
      allocateString memory units = .ok (⟨memory.nextIdentity, 0⟩,
        limitAuthority written memory.nextIdentity stringCharacterOffset (2 * units.length)) := by
  have nonempty : 0 < (stringBytes units).length := by rw [stringBytes_length]; omega
  obtain ⟨result, written⟩ := write_succeeds (objectMemory_access (offset := 0)
    (width := (stringBytes units).length) memory stringType bounded (by omega) nonempty true)
  refine ⟨result, written, ?_⟩
  simp only [allocateString, allocateObject_ok formed _ affordable bounded, written, checkedAt,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

#print axioms allocateString_ok

/-- A positive count within `maxStringLength` creates a fresh string at the next identity.
    That needs well-formed memory with budget for its `10 + 2 * count` bytes. -/
theorem stringFillInstruction_fresh {count : BitVec 32} (character : BitVec 32)
    (rest : List Value) {memory : Memory} (formed : memory.WellFormed)
    (positive : 0 < count.toInt) (bounded : count.toNat ≤ maxStringLength)
    (affordable : 10 + 2 * count.toNat ≤ memory.heapBudget.getD (10 + 2 * count.toNat)) :
    ∃ result,
      stringFillInstruction (.scalar (.i32 count) :: .scalar (.i32 character) :: rest) memory =
        .ok (result, .object (.address ⟨memory.nextIdentity, 0⟩) :: rest) ∧
      runtimeTypeOf result ⟨memory.nextIdentity, 0⟩ = .ok stringType := by
  have notNegative : ¬ count.toInt < 0 := by omega
  have nonzero : ¬ count = 0 := by
    intro zero
    subst zero
    simp at positive
  have within : ¬ count.toNat > maxStringLength := by omega
  have length : (stringBytes (List.replicate count.toNat (character.setWidth 16).toNat)).length =
      10 + 2 * count.toNat := by
    rw [stringBytes_length, List.length_replicate]
  obtain ⟨filled, written, created⟩ := allocateString_ok formed
    (List.replicate count.toNat (character.setWidth 16).toNat) (by rw [length]; exact affordable)
    (by rw [length]; simp only [maxStringLength, nativeLimit] at bounded ⊢; omega)
  refine ⟨limitAuthority filled memory.nextIdentity stringCharacterOffset
    (2 * (List.replicate count.toNat (character.setWidth 16).toNat).length), ?_, ?_⟩
  · simp only [stringFillInstruction, notNegative, nonzero, within, ite_false, created,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  · have kept := write_allocations _ _ _ _ _ written
    exact (runtimeTypeOf_of_allocations kept _).trans
      (objectMemory_runtimeTypeOf memory stringType _)

#print axioms stringFillInstruction_fresh

/-- The method of a checked instruction equation at a `call` site. -/
abbrev callOperand {site : Option CIL.Instruction} {method : CIL.Extraction.MethodRef}
    {prefixes : CallPrefixes} (_ : site = some (.call method prefixes)) :
    CIL.Extraction.MethodRef := method

/-- The catalog of a checked link equation at a call site that takes a callback. -/
abbrev catalogOperand {link : Option CIL.Link} {catalog : List CIL.ManagedTarget}
    (_ : link = some (.indirect catalog)) : List CIL.ManagedTarget := catalog

/-- The method pointer that the `ldftn` of a checked instruction equation pushes. -/
abbrev ldftnOperand {site : Option CIL.Instruction} {identity : CIL.ManagedIdentity}
    {signature : CIL.ManagedSignature} (_ : site = some (.ldftn identity signature)) :
    CIL.MethodPointer := ⟨signature, some identity⟩

/-- The body `String.Create` enters for `pointer`, when `method` takes a callback.
    It is `none` unless `catalog` lists the pointer's target with the callback's signature. -/
def stringCreateTarget (method : CIL.Extraction.MethodRef) (catalog : List CIL.ManagedTarget)
    (pointer : CIL.MethodPointer) : Option Nat :=
  (CIL.Extraction.stringCreateCallback? method).bind (indirectTarget · catalog pointer)

/-- A negative length throws `ArgumentOutOfRangeException` before anything is allocated. -/
theorem callbackCall_negative {method : CIL.Extraction.MethodRef}
    {catalog : List CIL.ManagedTarget} {pointer : CIL.MethodPointer} {callee : Nat}
    {length : BitVec 32} (selected : stringCreateTarget method catalog pointer = some callee)
    (negative : length.toInt < 0) (pc : Nat) (frame : Frame) (state : Value)
    (rest : List Value) (memory : Memory) :
    callbackCall method catalog false pc frame
        (.methodPointer pointer :: state :: .scalar (.i32 length) :: rest) memory =
      .error (.thrown .argumentOutOfRange) := by
  unfold stringCreateTarget at selected
  cases found : CIL.Extraction.stringCreateCallback? method with
  | none => simp [found] at selected
  | some callback =>
    simp only [found, Option.bind_some] at selected
    simp only [callbackCall, found, Bool.false_eq_true, ite_false, stringCreateStep, selected,
      negative, ite_true]

#print axioms callbackCall_negative

/-- A zero length loads the interned empty literal as `ldstr ""` does (`literalObject`).
    The caller continues at the next pc, and the callback is not entered. -/
theorem callbackCall_zero {method : CIL.Extraction.MethodRef}
    {catalog : List CIL.ManagedTarget} {pointer : CIL.MethodPointer} {callee : Nat}
    {length : BitVec 32} (selected : stringCreateTarget method catalog pointer = some callee)
    (zero : length = 0) (pc : Nat) (frame : Frame) (state : Value) (rest : List Value)
    (memory : Memory) :
    callbackCall method catalog false pc frame
        (.methodPointer pointer :: state :: .scalar (.i32 length) :: rest) memory =
      match literalObject memory "" with
      | .ok literal => .ok (.next (pc + 1) (literal :: rest) frame memory)
      | .error fault => .error fault := by
  subst zero
  unfold stringCreateTarget at selected
  cases found : CIL.Extraction.stringCreateCallback? method with
  | none => simp [found] at selected
  | some callback =>
    simp only [found, Option.bind_some] at selected
    simp only [callbackCall, found, Bool.false_eq_true, ite_false, stringCreateStep, selected,
      stringLiteralInstruction]
    cases literalObject memory "" <;> rfl

#print axioms callbackCall_zero

/-- A positive length within `maxStringLength` creates a string of zero code units.
    The string is at the next identity.
    The callback is entered with a null receiver, a writable span over the string and the state.
    The caller resumes with the string on its stack.
    That needs well-formed memory with budget for the string's `10 + 2 * length` bytes. -/
theorem callbackCall_fresh {method : CIL.Extraction.MethodRef}
    {catalog : List CIL.ManagedTarget} {pointer : CIL.MethodPointer} {callee : Nat}
    {length : BitVec 32} (selected : stringCreateTarget method catalog pointer = some callee)
    (pc : Nat) (frame : Frame) (state : Value) (rest : List Value) {memory : Memory}
    (formed : memory.WellFormed) (positive : 0 < length.toInt)
    (bounded : length.toNat ≤ maxStringLength)
    (affordable : 10 + 2 * length.toNat ≤ memory.heapBudget.getD (10 + 2 * length.toNat)) :
    ∃ result,
      allocateString memory (List.replicate length.toNat 0) =
        .ok (⟨memory.nextIdentity, 0⟩, result) ∧
      callbackCall method catalog false pc frame
          (.methodPointer pointer :: state :: .scalar (.i32 length) :: rest) memory =
        (do
          let argument ← callArgument frame result state
          let characters : SpanView :=
            ⟨.address ⟨memory.nextIdentity, stringCharacterOffset⟩, length.toNat, 2, true⟩
          return .call callee [.object .null, .bufferSpan characters, argument]
            (.object (.address ⟨memory.nextIdentity, 0⟩) :: rest) result) := by
  unfold stringCreateTarget at selected
  have notNegative : ¬ length.toInt < 0 := by omega
  have nonzero : ¬ length = 0 := by
    intro zero
    subst zero
    simp at positive
  have within : ¬ length.toNat > maxStringLength := by omega
  have size : (stringBytes (List.replicate length.toNat 0)).length = 10 + 2 * length.toNat := by
    rw [stringBytes_length, List.length_replicate]
  obtain ⟨_, _, created⟩ := allocateString_ok formed (List.replicate length.toNat 0)
    (by rw [size]; exact affordable)
    (by rw [size]; simp only [maxStringLength, nativeLimit] at bounded ⊢; omega)
  refine ⟨_, created, ?_⟩
  cases found : CIL.Extraction.stringCreateCallback? method with
  | none => simp [found] at selected
  | some callback =>
    simp only [found, Option.bind_some] at selected
    simp only [callbackCall, found, Bool.false_eq_true, ite_false, stringCreateStep, selected,
      notNegative, nonzero, within, created, Bind.bind, Except.bind]

#print axioms callbackCall_fresh

end CIL.Safety
