import Extracted

/-! Reads a static readonly field declared by a class or struct in a pinned reference. -/

open CIL
namespace MultiAssemblyProof

/-- The initializer sets `Seed` to 42 directly or through the library's `Echo` helper. -/
theorem seed :
    (CIL.Safety.invoke Extracted.program 32 0 []
      CIL.Extraction.initializerMemory).map Prod.snd = .ok [.scalar (.i64 42)] := by
  rfl

#print axioms seed
end MultiAssemblyProof
