import Extracted
import CIL.MethodIdentity
import CIL.Safety.SymbolicExecution
import CIL.Safety.HeapObjectFacts
import CIL.Safety.ObjectFields
import CIL.Safety.ReferenceArrayElements

/-!
# Constructing a class instance holding a struct array and a vector array

`TileArrays.Hold(pairs, lanes)` constructs a `Tiles` and stores `pairs` into its `Pairs` field
and `lanes` into its `Lanes` field. `newobj` zeroes both fields, so each starts owned and null
(`fresh_holds_null`); each store is confined to its own field, so the first survives the second
(`Holds.after_confined`), and both arrays stay whole across the construction and the stores
(`WholeArray.after_below`, `WholeArray.after_confined`). Nothing the caller held changes.
-/

open CIL.Safety
open Extracted.Classes
namespace ExampleProof

bind_method hold holdBody :=
  "Examples.Tiles Examples.TileArrays::Hold(Examples.AggregateArrays/Pair[],\
System.Runtime.Intrinsics.Vector128`1<System.UInt64>[])"

/-- The runtime type of a `Tiles` instance; `Tiles` derives from `System.Object` directly. -/
def tiles : RuntimeType := ⟨Tiles.type, []⟩

/-- The model size of a `Tiles`: one reference slot for each of its two array fields. -/
def tilesSize : Nat := 16

/-- With heap budget for a `Tiles`, `Hold(pairs, lanes)` returns a fresh instance whose fields
    hold the two whole arrays it is given, and every allocation, byte and authority the caller
    held is unchanged. -/
theorem correctness (memory : Memory) (formed : memory.WellFormed)
    (budget : tilesSize ≤ memory.heapBudget.getD tilesSize) (pairs lanes : Reference) (pairCount laneCount : Nat)
    (wholePairs : WholeArray memory Tiles.Pairs.elementType pairs pairCount)
    (wholeLanes : WholeArray memory Tiles.Lanes.elementType lanes laneCount) :
    ∃ fuel final, invoke Extracted.program fuel hold
        [.array ⟨.address pairs, pairCount, Tiles.Pairs.elementType⟩,
          .array ⟨.address lanes, laneCount, Tiles.Lanes.elementType⟩] memory =
        .ok (final, [.object (.address ⟨memory.enterActivation.nextIdentity, 0⟩)]) ∧
      Tiles.Pairs.Holds final ⟨memory.enterActivation.nextIdentity, 0⟩ (.address pairs) ∧
      Tiles.Lanes.Holds final ⟨memory.enterActivation.nextIdentity, 0⟩ (.address lanes) ∧
      MemoryBelow memory.nextIdentity memory final := by
  let entered := memory.enterActivation
  let allocatedMemory := objectMemory entered tiles tilesSize
  have entry := Confined.enterActivation [] memory
  have ctor := Confined.enterActivation [] allocatedMemory
  have bounded : tilesSize < nativeLimit := by decide
  have allocated := allocateObject_ok
    (memory.enterActivation_setup.wellFormed formed) tiles budget bounded
  have created := objectMemory_formObject entered tiles tilesSize
  have declared := tiles.identity_mem_lineage
  have constructed : MemoryBelow entered.nextIdentity entered
      (objectMemory entered tiles tilesSize) :=
    (allocateObject_effect allocated).memoryBelow
  have grown : entered.nextIdentity ≤ (objectMemory entered tiles tilesSize).nextIdentity := by
    simp [objectMemory]
  -- `newobj` leaves both fields owned and null, and both arrays whole.
  have pairsFresh := Tiles.Pairs.fresh_holds_null entered tiles declared bounded (by decide)
  have lanesFresh := Tiles.Lanes.fresh_holds_null entered tiles declared bounded (by decide)
  have initialBelow := entry.nil_memoryBelow.trans (constructed.weaken entry.grows)
  have initialGrows := Nat.le_trans entry.grows grown
  have pairsAllocated := wholePairs.after_below initialBelow wholePairs.old initialGrows
  have lanesAllocated := wholeLanes.after_below initialBelow wholeLanes.old initialGrows
  have pairsKept := pairsAllocated.after_confined ctor
  have lanesKept := lanesAllocated.after_confined ctor
  have pairsOwned := pairsFresh.1.after_confined ctor (by simp)
  have initialLanes := lanesFresh.1.after_confined ctor (by simp)
  -- The `Pairs` store is confined to its slot, apart from `Lanes`.
  obtain ⟨pairsStored, pairsFramed, pairsHeld⟩ := pairsOwned.store_whole pairsKept
  have lanesOwned := initialLanes.after_confined pairsFramed (apart_of_entries rfl)
  have lanesWhole := lanesKept.after_confined pairsFramed
  obtain ⟨lanesStored, lanesFramed, lanesHeld⟩ := lanesOwned.store_whole lanesWhole
  have pairsFinal := pairsHeld.after_confined lanesFramed (apart_of_entries rfl)
  rw [exists_comm]
  simp only [exists_and_right]
  refine ⟨_, ?_, pairsFinal, lanesHeld,
    (initialBelow.trans (ctor.nil_memoryBelow.weaken initialGrows)).trans
      ((ReferenceArray.setSlot_below _ (by simp [entered, Memory.enterActivation]) _).trans
        (ReferenceArray.setSlot_below _ (by simp [entered, Memory.enterActivation]) _))⟩
  dsimp only [allocatedMemory, entered, tiles, tilesSize] at *
  cil_checked_steps [wholePairs.valid, wholeLanes.valid, allocated, created, pairsAllocated.valid,
    pairsKept.valid,
    lanesWhole.valid, pairsStored, lanesStored]

#print axioms correctness

end ExampleProof
