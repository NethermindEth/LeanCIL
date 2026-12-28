import Extracted

/-! A declared exception whose constructor calls both CoreLib and a pinned helper. -/

open CIL
namespace MultiAssemblyProof

/-- After the base constructor and the store of Lib's result beyond the inherited fields,
    the caller throws the allocated instance of App's exception class. -/
theorem correctness :
    Safety.invoke Extracted.program 256 0 [.scalar (.i64 7)] Safety.Memory.empty =
      .error ⟨0, 2, .thrownClass
        (.object Extracted.assembly0Scope "MultiFixture.ReaderException")⟩ := by
  cil_kernel_rfl

#print axioms correctness

/-- Rebind the base call at pc 2 with the same runtime rows after the caller's own pins. -/
private def bindBase (body : Extraction.BodyEvidence) : Option Extraction.BodyEvidence := do
  let callee ← Extracted.specializedMethods[Extracted.localMethods.length]?
  let dependencies := Extracted.method1Body.metadata.others.drop body.metadata.others.length
  body.bindConstructors? Extracted.method1SourceOriginal [(2, callee)] dependencies

/-- Slot zero belongs to the inherited exception. Binding the constructor accepts the recorded
    `Code` slot and refuses a claim that its store writes slot zero. -/
theorem inherited_slot_refused :
    let body := Extracted.method1SourceBody
    let operands : List (Nat × Extraction.RawOperand) := body.tokens.operands.map fun
      | (token, .field owner _ type name false) => (token, .field owner 0 type name false)
      | entry => entry
    let altered := { body with tokens := { operands } }
    (bindBase body).isSome = true ∧ (bindBase altered).isNone = true := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩

#print axioms inherited_slot_refused
end MultiAssemblyProof
