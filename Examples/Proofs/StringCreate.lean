import Extracted
import CIL.Safety.SymbolicExecution

/-!
# Created strings

`Examples.Strings.Repeat(count, fill)` creates its string through `string.Create`.
Its static lambda `(characters, value) => characters.Fill(value)` fills the string.
The compiler caches the lambda's delegate in a static field.
The decoder folds that cache into the lambda's address.
Proved: a zero count returns the object the caller bound to `""` without running the lambda.
A negative count throws `ArgumentOutOfRangeException` at the call.
Two copies of `A` fill a fresh string through the lambda.
-/

open CIL.Safety
namespace ExampleProof

/-- `String.Create` enters the lambda, method 1, for the address the method takes. -/
private theorem selected :
    stringCreateTarget (callOperand Extracted.method0_instruction11)
      (catalogOperand Extracted.method0_link11) (ldftnOperand Extracted.method0_instruction7) =
      some 1 := by
  cil_kernel_rfl

#print axioms selected

/-- `Repeat(0, fill)` returns the bound empty literal, not a fresh string. -/
theorem correctness (memory : Memory) (literal : Reference) (fill : CIL.W32)
    (bound : memory.literals.lookup "" = some literal)
    (formed : formObject memory (.address literal) = .ok (.object (.address literal))) :
    ∃ fuel, invoke Extracted.program fuel 0 [.scalar (.i32 0), .scalar (.i32 fill)] memory =
      .ok (memory.enterActivation, [.object (.address literal)]) := by
  have entered : memory.enterActivation.literals.lookup _ = some literal := bound
  cil_checked_steps [callbackCall_zero selected, stringLiteralInstruction,
    literalObject_of_lookup entered, formed]

#print axioms correctness

/-- A negative count throws `ArgumentOutOfRangeException` at the `String.Create` call. -/
theorem negative_throws (memory : Memory) (count fill : CIL.W32) (negative : count.toInt < 0) :
    ∃ fuel, invoke Extracted.program fuel 0 [.scalar (.i32 count), .scalar (.i32 fill)] memory =
      .error ⟨0, 11, .thrown .argumentOutOfRange⟩ := by
  cil_checked_steps [callbackCall_negative selected negative]

#print axioms negative_throws

/-- The bytes that `Repeat(2, 'A')` leaves in its string, from empty memory. -/
private def filled : Option (List (BitVec 8)) :=
  match invoke Extracted.program 64 0 [.scalar (.i32 2), .scalar (.i32 65)] Memory.empty with
  | .ok (memory, [.object (.address string)]) =>
    some ((List.range 14).map fun offset => (memory.cells string.allocation offset).bits)
  | _ => none

/-- `Repeat(2, 'A')` returns a fresh string of length two whose code units are both `A`. -/
theorem fills : filled = some [2, 0, 0, 0, 65, 0, 65, 0, 0, 0, 0, 0, 0, 0] := by
  cil_kernel_rfl

#print axioms fills
end ExampleProof
