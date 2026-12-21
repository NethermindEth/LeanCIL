import Extracted
import CIL.Safety.SymbolicExecution

/-!
# Filled strings

`Examples.Strings.Stars(count)` is `new string('*', count)`, which the `stringFill` runtime model
runs as .NET 11's `String.Ctor(char, int)`. Proved: a zero count returns the object the caller
bound to `""`, the object `string.Empty` holds, and a negative count throws
`ArgumentOutOfRangeException` at the construction.
-/

open CIL.Safety
namespace ExampleProof

/-- `Stars(0)` returns the bound empty literal, not a fresh string. -/
theorem correctness (memory : Memory) (literal : Reference)
    (bound : memory.literals.lookup "" = some literal)
    (formed : formObject memory (.address literal) = .ok (.object (.address literal))) :
    ∃ fuel, invoke Extracted.program fuel 0 [.scalar (.i32 0)] memory =
      .ok (memory.enterActivation, [.object (.address literal)]) := by
  have entered : memory.enterActivation.literals.lookup _ = some literal := bound
  cil_checked_steps [stringFillInstruction_zero, stringLiteralInstruction,
    literalObject_of_lookup entered, formed]

#print axioms correctness

/-- A negative count throws `ArgumentOutOfRangeException` at the `newobj`. -/
theorem negative_throws (memory : Memory) (count : BitVec 32) (negative : count.toInt < 0) :
    ∃ fuel, invoke Extracted.program fuel 0 [.scalar (.i32 count)] memory =
      .error ⟨0, 2, .thrown .argumentOutOfRange⟩ := by
  cil_checked_steps [stringFillInstruction_negative _ _ _ negative]

#print axioms negative_throws
end ExampleProof
