/-! The field identity survives argument loads and integer arithmetic above it. -/

namespace AtomicExample
open CIL.Safety.Resumable

/-- The two ordinary field loads compute the replacement and comparand for the same cell. -/
theorem correctness :
    observed original (original + 1) (resume handle 0 (start [cell 0])) = true := by
  decide +kernel
#print axioms correctness

end AtomicExample
