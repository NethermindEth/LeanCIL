import Extracted

/-! A declared exception whose constructor calls both CoreLib and a pinned helper. -/

open CIL
namespace MultiAssemblyProof

/-- After the base constructor and the store of Lib's result beyond the inherited fields,
    the caller throws the allocated instance of App's exception class. -/
theorem reader_exception :
    Safety.invoke Extracted.program 256 0 [.scalar (.i64 7)] Safety.Memory.empty =
      .error ⟨0, 2, .thrownClass
        (.object Extracted.assembly0Scope "MultiFixture.ReaderException")⟩ := by
  cil_kernel_rfl

#print axioms reader_exception
end MultiAssemblyProof
