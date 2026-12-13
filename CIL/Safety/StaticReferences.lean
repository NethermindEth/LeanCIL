import CIL.Safety.ExecutionLifetime
import CIL.Safety.StaticInitialization
import CIL.Safety.SpanViewLemmas

/-!
# Static references are valid

A loaded readonly static binding is a reference that forms in memory, and a static memory
instruction run by the checked interpreter (`CIL/Safety/Execution.lean`) leaves only valid
values on the stack. Contracts use these to keep `ValuesValid` across static loads.
-/

namespace CIL.Safety

theorem StaticBindingValid.reference_valid {m : Memory} {descriptor : CIL.StaticDescriptor}
    {reference : Reference} (valid : StaticBindingValid m descriptor reference) :
    form m reference = .ok reference := by
  obtain ⟨_, _, _, _, _, _, _, _, readable, _⟩ := valid
  exact read_reference_valid _ _ _ _ _ readable

/-- Peeling one element adds `1` to `List.length`; used to prove static table lengths without
    deep kernel reduction. -/
theorem list_length_cons_step {α : Type u} (a : α) (rest : List α) {n : Nat}
    (h : rest.length = n) : (a :: rest).length = n + 1 := by
  subst h
  rfl

/-- Peeling sixteen elements adds `16` to `List.length`; used to prove wide static table lengths
    at default `maxRecDepth`. -/
theorem list_length_cons16 {α : Type u}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : α) (rest : List α)
    {n : Nat} (h : rest.length = n) :
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 ::
     a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: rest).length = n + 16 := by
  subst h
  rfl

/-- A valid non-opaque static binding reads back its exact descriptor bytes. -/
theorem StaticBindingValid.read {m : Memory} {descriptor : CIL.StaticDescriptor}
    {reference : Reference} (valid : StaticBindingValid m descriptor reference)
    (concrete : descriptor.opaqueValue = false) :
    CIL.Safety.read m reference descriptor.bytes.length 1 = .ok descriptor.bytes := by
  obtain ⟨_, _, _, _, _, _, _, bytes, readable, exact⟩ := valid
  rwa [exact concrete] at readable

/-- A valid non-opaque static binding reads back its descriptor bytes at an explicit length
    `width` equal to `descriptor.bytes.length`. -/
theorem StaticBindingValid.read_of_length {m : Memory} {descriptor : CIL.StaticDescriptor}
    {reference : Reference} {width : Nat} (valid : StaticBindingValid m descriptor reference)
    (concrete : descriptor.opaqueValue = false) (sized : descriptor.bytes.length = width) :
    CIL.Safety.read m reference width 1 = .ok descriptor.bytes :=
  sized ▸ valid.read concrete

/-- A valid non-opaque static binding reads back an explicit byte list `expected` at length
    `width` when `descriptor.bytes.length = width` and `descriptor.bytes = expected`. -/
theorem StaticBindingValid.read_of_bytes {m : Memory} {descriptor : CIL.StaticDescriptor}
    {reference : Reference} {width : Nat} {expected : List (BitVec 8)}
    (valid : StaticBindingValid m descriptor reference)
    (concrete : descriptor.opaqueValue = false) (sized : descriptor.bytes.length = width)
    (bytesEq : descriptor.bytes = expected) :
    CIL.Safety.read m reference width 1 = .ok expected :=
  bytesEq ▸ valid.read_of_length concrete sized

/-- A valid static binding in well-formed memory validates a read-only byte `SpanView` over its
    byte length whenever that length fits in a CLR span (`< 2 ^ 31`). -/
theorem StaticBindingValid.spanView_validate {m : Memory} {descriptor : CIL.StaticDescriptor}
    {reference : Reference} (formed : m.WellFormed)
    (valid : StaticBindingValid m descriptor reference)
    (lengthOk : descriptor.bytes.length < 2 ^ 31) :
    SpanView.validate ⟨.address reference, descriptor.bytes.length, 1, false⟩ m = .ok () := by
  obtain ⟨_, _, _, _, _, _, _, bytes, readable, _⟩ := valid
  have readableMul : CIL.Safety.read m reference (descriptor.bytes.length * 1) 1 = .ok bytes := by
    simpa only [Nat.mul_one] using readable
  exact SpanView.validate_of_read formed readableMul (by decide) lengthOk

/-- A valid static binding in well-formed memory validates a read-only byte `SpanView` at an
    explicit length `width` equal to `descriptor.bytes.length` whenever `width < 2 ^ 31`. -/
theorem StaticBindingValid.spanView_validate_of_length {m : Memory}
    {descriptor : CIL.StaticDescriptor} {reference : Reference} {width : Nat}
    (formed : m.WellFormed) (valid : StaticBindingValid m descriptor reference)
    (sized : descriptor.bytes.length = width) (lengthOk : width < 2 ^ 31) :
    SpanView.validate ⟨.address reference, width, 1, false⟩ m = .ok () :=
  sized ▸ valid.spanView_validate formed (sized.symm ▸ lengthOk)

/-- `RuntimeHelpers.CreateSpan<T>` over a valid static binding pushes a span over the field's
    bytes as `count` elements of `width` bytes and keeps memory, when `width` divides both the
    field's size and its alignment. -/
theorem StaticBindingValid.createSpan {memory : Memory} {descriptor : CIL.StaticDescriptor}
    {reference : Reference} (valid : StaticBindingValid memory descriptor reference)
    {width count : Nat} (positive : 0 < width) (divides : descriptor.bytes.length % width = 0)
    (aligned : descriptor.alignment % width = 0)
    (counted : descriptor.bytes.length / width = count) (rest : List Value) :
    memoryInstruction (.createSpan width) (.reference (.address reference) :: rest) memory =
      .ok (memory, .span (.address reference) count :: rest) := by
  subst counted
  obtain ⟨offset, allocation, present, live, kind, size, alignment, -⟩ := valid
  simp [memoryInstruction, unspecifiedOperands, Value.hasUnspecified, staticSpanInstruction,
    checkedAt, liveAllocation, present, live, kind, size, alignment, offset, positive, divides,
    aligned, staticSpanAligned, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure,
    CIL.MemoryOp.argumentCount]

#print axioms list_length_cons_step
#print axioms list_length_cons16
#print axioms StaticBindingValid.read
#print axioms StaticBindingValid.read_of_length
#print axioms StaticBindingValid.read_of_bytes
#print axioms StaticBindingValid.spanView_validate
#print axioms StaticBindingValid.spanView_validate_of_length
#print axioms StaticBindingValid.createSpan

/-- A successful static memory instruction pushes only values valid in the resulting memory. -/
theorem staticInstruction_values_valid (body : CIL.Method) (pc : Nat) (operation : CIL.MemoryOp)
    (stack values : List Value) (m result : Memory) (hm : m.WellFormed)
    (valid : ValuesValid m stack)
    (h : staticInstruction body pc operation stack m = .ok (result, values)) :
    ValuesValid result values :=
  (staticInstruction_contract _ _ _ _ _ _ _ h).values hm valid

#print axioms access_reference_valid
#print axioms staticReference_reference_valid
#print axioms staticInstruction_values_valid

end CIL.Safety
