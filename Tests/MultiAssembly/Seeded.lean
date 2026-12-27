import Extracted

/-! A method of a pinned reference's type that has a static constructor. -/

open CIL
namespace MultiAssemblyProof

/-- `Seeded x` returns its input through Lib's `Seeded.Get`. -/
theorem seeded (x : W64) :
    (CIL.Safety.invoke Extracted.program 32 0 [.scalar (.i64 x)] Safety.Memory.empty).map Prod.snd =
      .ok [.scalar (.i64 x)] := by
  rfl

#print axioms seeded
end MultiAssemblyProof
