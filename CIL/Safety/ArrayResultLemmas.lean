import CIL.Safety.ArrayResults
import CIL.Safety.ArrayAllocationLemmas
import CIL.Safety.InstructionMemoryLemmas

/-! # Allocation and copy evidence for calls that return a fresh array -/

namespace CIL.Safety

/-- An empty array result is one array allocation. -/
theorem emptyArray_effect {memory result : Memory} {element : CIL.ArrayElement}
    {view : ArrayView} (success : emptyArray memory element = .ok (view, result)) :
    ArrayAllocationEffect memory view result :=
  allocateArray_effect success

#print axioms emptyArray_effect

/-- A successful `ToArray` is one array allocation followed by at most one checked write. -/
theorem spanToArray_effect {memory result : Memory} {element : CIL.ArrayElement}
    {view : SpanView} {array : ArrayView}
    (success : spanToArray memory element view = .ok (array, result)) :
    ∃ allocated, ArrayAllocationEffect memory array allocated ∧
      InstructionEffect allocated result := by
  unfold spanToArray at success
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first
    | solve | exact ⟨_, allocateArray_effect (by assumption), .unchanged _⟩
    | solve | exact ⟨_, allocateArray_effect (by assumption), .write (checkedAt_ok (by assumption))⟩
    | cases success
    | split at success

#print axioms spanToArray_effect

end CIL.Safety