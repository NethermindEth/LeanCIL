import Extracted
import CIL.Safety.SymbolicExecution

/-!
# The empty string

`Examples.Strings.Empty()` returns `string.Empty`. CoreCLR stores the interned empty literal in
that field, so the extraction decodes its load as `ldstr ""`. Proved: the method returns the
object the caller bound to `""`, and with no object bound to `""` it stops as unsupported instead
of returning null.
-/

open CIL.Safety
namespace ExampleProof

/-- `Empty()` returns the bound empty literal. -/
theorem returns_literal (memory : Memory) (literal : Reference)
    (bound : memory.literals.lookup "" = some literal)
    (formed : formObject memory (.address literal) = .ok (.object (.address literal))) :
    ∃ fuel, invoke Extracted.program fuel 0 [] memory =
      .ok (memory.enterActivation, [.object (.address literal)]) := by
  have entered : memory.enterActivation.literals.lookup _ = some literal := bound
  cil_checked_steps [literalObject_of_lookup entered, formed]

#print axioms returns_literal

/-- With `""` unbound, `Empty()` is unsupported rather than a null result. -/
theorem unbound_unsupported (memory : Memory) (unbound : memory.literals.lookup "" = none) :
    ∃ fuel, invoke Extracted.program fuel 0 [] memory =
      .error ⟨0, 0, .unsupported "String literal is not bound by the caller"⟩ := by
  have missing : literalObject memory.enterActivation "" =
      .error (.unsupported "String literal is not bound by the caller") := by
    change literalObject memory _ = _
    simp only [literalObject, unbound]
  cil_checked_steps [missing]

#print axioms unbound_unsupported
end ExampleProof
