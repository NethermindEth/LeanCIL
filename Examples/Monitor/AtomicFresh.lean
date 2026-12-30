/-! A managed caller constructs a fresh cell and invokes its selected read. -/

namespace AtomicExample
open CIL.Safety.Resumable

/-- Fresh class storage is zeroed. Both previously allocated cells retain their contents. -/
theorem correctness :
    observed 0 original (resume handle 0 (start [])) = true := by decide +kernel
#print axioms correctness

end AtomicExample
