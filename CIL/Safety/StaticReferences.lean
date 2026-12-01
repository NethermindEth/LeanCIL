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

/-- A valid static binding in well-formed memory validates a read-only byte `SpanView` over its
    byte length whenever that length fits in a CLR span (`< 2 ^ 31`). -/
theorem StaticBindingValid.spanView_validate {m : Memory} {descriptor : CIL.StaticDescriptor}
    {reference : Reference} (formed : m.WellFormed)
    (valid : StaticBindingValid m descriptor reference)
    (lengthOk : descriptor.bytes.length < 2 ^ 31) :
    SpanView.validate ⟨.address reference, descriptor.bytes.length, 1, false⟩ m = .ok () := by
  obtain ⟨_, _, _, _, _, _, _, bytes, readable, _⟩ := valid
  have readableMul : read m reference (descriptor.bytes.length * 1) 1 = .ok bytes := by
    simpa only [Nat.mul_one] using readable
  exact SpanView.validate_of_read formed readableMul (by decide) lengthOk

#print axioms StaticBindingValid.spanView_validate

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
