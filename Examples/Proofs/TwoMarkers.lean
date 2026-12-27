import Extracted
import CIL.MethodIdentity
import CIL.Safety.SymbolicExecution
import CIL.Safety.HeapObjectFacts
import CIL.Safety.MemoryLemmas
import CIL.Safety.ObjectFraming

/-!
# Instances of a class with no fields

`Objects.TwoMarkers()` constructs two instances of `Marker`, a class with no fields, and
compares them. A `Marker` occupies no bytes and costs no heap budget, yet the two instances are
distinct allocations, so the comparison reports them different. No byte of a `Marker` can be
read or written, so no field access of any width or offset succeeds on one.
-/

open CIL.Safety
namespace ExampleProof

/-- The class identity of `Examples.Marker` instances. -/
def markerType : CIL.Extraction.TypeExpr :=
  .object "Examples, Version=1.0.0.0, Culture=neutral, PublicKeyToken=null" "Examples.Marker"

/-- The runtime type of a `Marker` instance; `Marker` derives from `System.Object` directly. -/
def marker : RuntimeType := ⟨markerType, []⟩

bind_method twoMarkers twoMarkersBody := "System.Boolean Examples.Objects::TwoMarkers()"

/-- `TwoMarkers()` returns `true` from every well-formed memory, whatever its heap budget: two
    instances of a class with no fields are distinct by identity alone. -/
theorem correctness (memory : Memory) (formed : memory.WellFormed) :
    ∃ fuel final, invoke Extracted.program fuel twoMarkers [] memory =
      .ok (final, [.scalar (.i32 1)]) := by
  let entered := memory.enterActivation
  let firstReturned := (objectMemory entered marker 0).enterActivation
  have bounded : (0 : Nat) < nativeLimit := by decide
  have first := allocateObject_ok
    (memory.enterActivation_setup.wellFormed formed) marker (Nat.zero_le _) bounded
  have firstFormed : firstReturned.WellFormed :=
    (objectMemory entered marker 0).enterActivation_setup.wellFormed
      ((allocateObject_effect first).wellFormed (memory.enterActivation_setup.wellFormed formed))
  have second := allocateObject_ok firstFormed marker (Nat.zero_le _) bounded
  have firstCreated := objectMemory_formObject entered marker 0
  have secondCreated :=
    objectMemory_formObject firstReturned marker 0
  -- The second construction leaves the first instance live.
  have firstKept : formObject (objectMemory firstReturned marker 0)
      (.address ⟨entered.nextIdentity, 0⟩) =
        .ok (.object (.address ⟨entered.nextIdentity, 0⟩)) := by
    rw [formObject_of_allocation ((allocateObject_effect second).memoryBelow.allocations
      entered.nextIdentity
        (by simp [firstReturned, Memory.enterActivation, objectMemory] <;> omega))]
    exact firstCreated
  -- The second instance is a later allocation than the first.
  have distinct : entered.nextIdentity ≠ firstReturned.nextIdentity := by
    simp [firstReturned, Memory.enterActivation, objectMemory] <;> omega
  simp only [marker, markerType] at first second firstCreated secondCreated firstKept distinct
  rw [exists_comm]
  refine ⟨(objectMemory firstReturned marker 0).enterActivation, ?_⟩
  simp only [marker, markerType]
  dsimp only [firstReturned, entered, marker, markerType]
    at first second firstCreated secondCreated firstKept distinct ⊢
  cil_checked_steps [first, second, firstCreated, secondCreated, firstKept, distinct]

#print axioms correctness

/-- A fresh `Marker` has no byte at any offset: an access of any positive width, alignment and
    direction fails, so every field load and store, which reads or writes through `access`, fails
    on it. -/
theorem no_field_bytes (memory : Memory) (offset width alignment : Nat) (nonempty : 0 < width)
    (writing : Bool) :
    access (objectMemory memory marker 0) ⟨memory.nextIdentity, offset⟩ width alignment
      writing ≠ .ok () := by
  intro granted
  obtain ⟨allocation, found, -, fits⟩ :=
    access_within_allocation _ _ width alignment writing granted
  simp only [objectMemory, ite_true, Option.some.injEq] at found
  subst found
  simp only at fits
  omega

#print axioms no_field_bytes

end ExampleProof
