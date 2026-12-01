import Extracted
open CIL.Safety
namespace ExampleProof

theorem correctness :
    (invoke Extracted.program 32 0 [.scalar (.i64 42)] Memory.empty).map Prod.snd =
      .ok [.scalar (.i64 42)] := by decide +kernel
#print axioms correctness
end ExampleProof
