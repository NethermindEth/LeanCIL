import Extracted

/-! A pinned reference's static readonly field set by a call to its own helper. -/

open CIL
namespace MultiAssemblyProof

/-- Lib's `Limits.Seed` holds `Echo(42)`, which the certificate reruns from Lib's body. -/
theorem seed :
    (CIL.Safety.invoke Extracted.program 32 0 []
      CIL.Extraction.initializerMemory).map Prod.snd = .ok [.scalar (.i64 42)] := by
  rfl

#print axioms seed
end MultiAssemblyProof
