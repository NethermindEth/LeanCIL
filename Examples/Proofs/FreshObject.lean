import Extracted
import CIL.MethodIdentity
import CIL.Safety.SymbolicExecution
import CIL.Safety.HeapObjectFacts
import CIL.Safety.MethodContract

/-!
# A method that constructs a class instance

`Objects.Fresh(step)` constructs a `Tally` through its constructor, which sets `Step`, stores 5
into `Count` and returns the sum of both fields. The instance is charged to the caller's heap
budget: with budget for it the result is `5 + step` and no memory the caller held changes;
without, `newobj` fails with the model's `allocationFailure` before the constructor runs.
-/

open CIL.Safety
open CIL (W32)
namespace ExampleProof

/-- The class identity of `Examples.Tally` instances. -/
def tallyType : CIL.Extraction.TypeExpr :=
  .object "Examples, Version=1.0.0.0, Culture=neutral, PublicKeyToken=null" "Examples.Tally"

/-- The runtime type of a `Tally` instance; `Tally` derives from `System.Object` directly. -/
def tally : RuntimeType := ⟨tallyType, []⟩

/-- The model size of a `Tally`: one 8-byte slot for each of its two fields. -/
def tallySize : Nat := 16

bind_method fresh freshBody := "System.UInt64 Examples.Objects::Fresh(System.UInt32)"

-- Stepping uses the two proved writes without unfolding the bytes of the symbolic step.
attribute [local irreducible] CIL.Safety.write in
/-- With 16 bytes of heap budget, `Fresh(step)` returns `5 + step` for every `step`, and every
    allocation, byte and authority the caller held is unchanged. -/
theorem correctness (memory : Memory) (formed : memory.WellFormed)
    (budget : tallySize ≤ memory.heapBudget.getD tallySize) (step : W32) :
    ∃ fuel final, invoke Extracted.program fuel fresh [.scalar (.i32 step)] memory =
        .ok (final, [.scalar (.i64 (5 + step.zeroExtend 64))]) ∧
      MemoryBelow memory.nextIdentity memory final := by
  let entered := memory.enterActivation
  let allocatedMemory := objectMemory entered tally tallySize
  let initialized := allocatedMemory.enterActivation
  have bounded : tallySize < nativeLimit := by decide
  have allocated := allocateObject_ok
    (memory.enterActivation_setup.wellFormed formed) tally budget bounded
  have created := objectMemory_formObject entered tally tallySize
  have owned := tally.identity_mem_lineage
  have stepField := objectMemory_field entered tally owned bounded (offset := 8) (by decide)
  have countField := objectMemory_field entered tally owned bounded (offset := 0) (by decide)
  -- The constructor writes `Step`, then `Fresh` writes `Count`; both in the fresh instance.
  have stepAccess := objectMemory_access entered tally bounded (offset := 8) (width := 4)
    (by decide) (by decide) true
  have stepReady : access initialized ⟨entered.nextIdentity, 8⟩ 4 1 true = .ok () :=
    stepAccess
  obtain ⟨afterStep, stepWritten⟩ := write_succeeds (bytes := numberBytes step.toNat 4)
    (alignment := 1) (by simpa only [numberBytes_length] using stepReady)
  have stepFramed : Confined [(⟨entered.nextIdentity, 8⟩, 4)] _ afterStep :=
    Confined.write stepWritten (by simp [numberBytes_length])
  have unborn : entered.nextIdentity < initialized.nextIdentity :=
    by simp [initialized, allocatedMemory, Memory.enterActivation, objectMemory] <;> omega
  have countReady : access afterStep ⟨entered.nextIdentity, 0⟩ 8 1 true = .ok () := by
    rw [stepFramed.access_write _ unborn]
    exact objectMemory_access entered tally bounded (by decide) (by decide) true
  obtain ⟨afterCount, countWritten, -, countRead⟩ := store_word64 5 countReady
  have stepAllocations := write_allocations _ _ _ _ _ stepWritten
  have countAllocations := write_allocations _ _ _ _ _ countWritten
  have createdIn : formObject initialized (.address ⟨entered.nextIdentity, 0⟩) =
      .ok (.object (.address ⟨entered.nextIdentity, 0⟩)) := created
  have stepFormed := (formObject_of_allocations stepAllocations _).trans createdIn
  have countFormed :=
    (formObject_of_allocations (countAllocations.trans stepAllocations) _).trans createdIn
  have countFieldAfterStep : objectFieldAddress afterStep (.address ⟨entered.nextIdentity, 0⟩)
      tallyType 0 = .ok ⟨entered.nextIdentity, 0⟩ :=
    (objectFieldAddress_of_allocations stepAllocations
      (.address ⟨entered.nextIdentity, 0⟩) _ _).trans countField
  have stepFieldAfter : objectFieldAddress afterCount (.address ⟨entered.nextIdentity, 0⟩)
      tallyType 8 = .ok ⟨entered.nextIdentity, 8⟩ := (objectFieldAddress_of_allocations
    (countAllocations.trans stepAllocations)
      (.address ⟨entered.nextIdentity, 0⟩) _ _).trans stepField
  have countFieldAfter : objectFieldAddress afterCount (.address ⟨entered.nextIdentity, 0⟩)
      tallyType 0 = .ok ⟨entered.nextIdentity, 0⟩ := (objectFieldAddress_of_allocations
    (countAllocations.trans stepAllocations) _ _ _).trans countField
  -- The step writes with the ordinary alignment and the literal's byte encoding.
  have countStored : write afterStep ⟨entered.nextIdentity, 0⟩ (numberBytes 5 8)
      ordinaryAccessAlignment = .ok afterCount := countWritten
  have stepStored := write_readback _ _ _ _ _ stepWritten
  rw [numberBytes_length] at stepStored
  have stepRead := write_preserves_disjoint_read countWritten stepStored
    (Or.inr (Or.inr (by simp [numberBytes_length])))
  have countLoaded := load_word64_of_read countRead
  have stepLoaded := load_scalar_of_read (width := 4) (x := step) (by decide) stepRead
  rw [exists_comm]
  simp only [exists_and_right]
  refine ⟨afterCount, ?_, ?_⟩
  · dsimp only [initialized, allocatedMemory, entered, tally, tallyType, tallySize] at *
    cil_checked_steps [allocated, created, stepField, stepWritten, stepFormed,
      countFieldAfterStep, countStored, countFormed, countFieldAfter, stepFieldAfter,
      countLoaded, stepLoaded, tally, tallyType, tallySize]
  · have entry := (Confined.enterActivation [] memory).nil_memoryBelow
    have born := (allocateObject_effect allocated).memoryBelow
    have grows : memory.nextIdentity ≤ allocatedMemory.nextIdentity := by
      simp [entered, allocatedMemory, objectMemory, Memory.enterActivation] <;> omega
    have ctor := (Confined.enterActivation [] allocatedMemory).nil_memoryBelow.weaken grows
    apply (entry.trans (born.weaken (Confined.enterActivation [] memory).grows)).trans
    apply ctor.trans
    apply MemoryBelow.weaken _ (Confined.enterActivation [] memory).grows
    exact
      ((write_preserves_memory_below _ _ _ _ _ _ (by simp [entered]) stepWritten).trans
        (write_preserves_memory_below _ _ _ _ _ _ (by simp [entered]) countWritten))

#print axioms correctness

/-- With less than 16 bytes of heap budget, `Fresh` fails at its `newobj` with the model's
    resource fault, which is not a CLR exception, and its constructor never runs. -/
theorem insufficient_budget (memory : Memory) (short : memory.heapBudget.getD tallySize < tallySize)
    (step : W32) :
    ∃ fuel, invoke Extracted.program fuel fresh [.scalar (.i32 step)] memory =
      .error ⟨fresh, 1, .allocationFailure tallySize (memory.heapBudget.getD tallySize)⟩ := by
  have failed := allocateObject_insufficient (memory := memory.enterActivation) tally short
  cil_checked_steps [failed, tally, tallyType, tallySize]

#print axioms insufficient_budget

end ExampleProof
