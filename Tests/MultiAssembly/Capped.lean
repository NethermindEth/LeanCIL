import Extracted

/-! Loads of a pinned reference's static readonly field, from either assembly. -/

open CIL
namespace MultiAssemblyProof

/-- An input below Lib's `Limits.Cap` is returned unchanged. -/
theorem below_cap :
    (CIL.Safety.invoke Extracted.program 32 0 [.scalar (.i64 5)]
      CIL.Extraction.initializerMemory).map Prod.snd = .ok [.scalar (.i64 5)] := by
  rfl

#print axioms below_cap

/-- An input above Lib's `Limits.Cap` returns the cap, 2^24. -/
theorem above_cap :
    (CIL.Safety.invoke Extracted.program 32 0 [.scalar (.i64 0x40000000)]
      CIL.Extraction.initializerMemory).map Prod.snd = .ok [.scalar (.i64 16777216)] := by
  rfl

#print axioms above_cap
end MultiAssemblyProof
