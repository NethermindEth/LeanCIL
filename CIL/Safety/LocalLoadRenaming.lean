import CIL.Safety.ResultRenaming
import CIL.Safety.ViewRenaming
import CIL.Safety.LocalSlotRenaming

/-!
# Local reads under allocation renaming

Formation and snapshot reads preserve successful values and mapped memory faults.
These operations do not allocate, so the existing allocation map remains fixed.
-/

namespace CIL.Safety

/-- Formation yields the mapped reference, including the exact null case. -/
theorem Memory.Renamed.formValue {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (reference : ManagedReference)
    (bound : reference.Below mapping.sourceLimit) :
    ResultRenamed mapping (fun source target => target = mapping.value source)
      (formValue source reference) (formValue target (mapping.managedReference reference)) := by
  cases reference with
  | null => exact .ok rfl
  | address reference =>
    dsimp only [CIL.Safety.formValue, AllocationRenaming.managedReference]
    rw [related.form reference bound]
    cases checked : CIL.Safety.form source reference with
    | error fault => exact .error (.memory fault (.address reference) 0)
    | ok address => exact .ok rfl
#print axioms Memory.Renamed.formValue

/-- Object formation yields the mapped reference: related allocations keep their kind. -/
theorem Memory.Renamed.formObject {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (reference : ManagedReference)
    (bound : reference.Below mapping.sourceLimit) :
    ResultRenamed mapping (fun source target => target = mapping.value source)
      (formObject source reference) (formObject target (mapping.managedReference reference)) := by
  cases reference with
  | null => exact .ok rfl
  | address reference =>
    have allocations := related.allocations reference.allocation bound
    simp only [CIL.Safety.formObject, AllocationRenaming.managedReference,
      AllocationRenaming.reference, CIL.Safety.liveAllocation, checkedAt, Except.mapError,
      Bind.bind, Except.bind]
    generalize source.allocations reference.allocation = sourceAllocation at allocations ⊢
    generalize target.allocations (mapping.image reference.allocation) = targetAllocation
      at allocations ⊢
    cases allocations with
    | none => exact .error (.memory .missingAllocation (.address reference) 0)
    | @some sourceDescriptor targetDescriptor descriptors =>
      obtain ⟨kinds, -, live, -⟩ := descriptors
      dsimp only
      rw [← live]
      cases sourceDescriptor.live with
      | false => exact .error (.memory .expiredLifetime (.address reference) 0)
      | true =>
        simp only [ite_true, Pure.pure, Except.pure]
        revert kinds
        generalize sourceDescriptor.kind = sourceKind
        generalize targetDescriptor.kind = targetKind
        intro kinds
        cases kinds with
        | frame => exact .error .invalidState
        | same =>
          cases sourceKind
          all_goals first
            | exact .error .invalidState
            | (by_cases origin : reference.offset = 0
               · rw [if_pos origin, if_pos origin]; exact .ok rfl
               · rw [if_neg origin, if_neg origin]; exact .error .invalidState)
#print axioms Memory.Renamed.formObject

/-- Snapshot reads preserve their scalar bits and initialization flags exactly. -/
theorem Memory.Renamed.loadSnapshot {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (reference : ManagedReference)
    (bound : reference.Below mapping.sourceLimit) (shape : CIL.SnapshotShape) :
    ResultRenamed mapping Eq (loadSnapshot source reference shape)
      (loadSnapshot target (mapping.managedReference reference) shape) := by
  cases reference with
  | null => exact .error (.memory .nullDereference .null 0)
  | address reference =>
    dsimp only [CIL.Safety.loadSnapshot, referenceAt, AllocationRenaming.managedReference,
      Bind.bind, Except.bind]
    rw [related.readSnapshot reference bound]
    cases read : CIL.Safety.readSnapshot source reference shape.width 1 with
    | error fault => exact .error (.memory fault (.address reference) shape.width)
    | ok bytes => exact .ok rfl
#print axioms Memory.Renamed.loadSnapshot


/-- Reading a retained local preserves its value, including restricted references and snapshots. -/
theorem Memory.Renamed.loadLocal {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (slot : LocalSlot)
    (bound : slot.Below mapping.sourceLimit) :
    ResultRenamed mapping (fun source target => target = mapping.value source)
      (loadLocal source slot) (loadLocal target (mapping.localSlot slot)) := by
  cases slot with
  | methodPointer _ value | methodTable _ value =>
    cases value <;> simp only [CIL.Safety.loadLocal, AllocationRenaming.localSlot]
    all_goals repeat' first
      | exact .error _
      | exact .ok rfl
      | split
  | root reference =>
    cases reference with
    | none => exact .error .invalidState
    | some reference => exact related.formValue reference (bound reference rfl)
  | object reference =>
    cases reference with
    | none => exact .error .invalidState
    | some reference => exact related.formObject reference (bound reference rfl)
  | readOnlyRoot reference =>
    exact (related.formValue reference bound).bind _ _ (fun _ _ _ => .ok rfl)
  | opaque128 contents =>
    cases contents with
    | none => exact .error (.unsupported "Uninitialized opaque vector local")
    | some contents => exact .ok rfl
  | structWithSpans _ _ _ => exact .error (.unsupported "Struct with span fields copied by value")
  | span width writable contents =>
    cases contents with
    | none => exact .error .invalidState
    | some view =>
      dsimp only [CIL.Safety.loadLocal, AllocationRenaming.localSlot, Option.map,
        AllocationRenaming.spanView]
      have validated := related.spanValidate view (bound view rfl)
      dsimp only [AllocationRenaming.spanView] at validated
      rw [validated]
      split
      · exact .error .invalidState
      · cases view.validate source with
        | error fault => exact .error (.memory fault view.reference 0)
        | ok value => exact .ok rfl
  | array element contents =>
    cases contents with
    | none => exact .error .invalidState
    | some view =>
      dsimp only [CIL.Safety.loadLocal, AllocationRenaming.localSlot, Option.map,
        AllocationRenaming.arrayView]
      have validated := related.arrayValidate view (bound view rfl)
      dsimp only [AllocationRenaming.arrayView] at validated
      rw [validated]
      split
      · exact .error .invalidState
      · cases view.validate source with
        | error fault => exact .error (.memory fault view.reference 0)
        | ok value => exact .ok rfl
  | bytes kind reference =>
    dsimp only [CIL.Safety.loadLocal, AllocationRenaming.localSlot]
    rw [related.read reference bound]
    cases shapeFound : localSnapshotShape kind with
    | none =>
      simp only
      cases CIL.Safety.read source reference (localWidth kind) 1 with
      | error fault => exact .error (.memory fault (.address reference) (localWidth kind))
      | ok bytes => cases kind <;> first | exact .ok rfl | exact .error .invalidState
    | some shape =>
      simp only
      cases CIL.Safety.read source reference (localWidth kind) 1 with
      | error fault =>
        cases fault <;> first
          | exact .error (.memory _ (.address reference) (localWidth kind))
          | exact (related.loadSnapshot (.address reference) bound shape).bind _ _
              (fun _ _ equal => by cases equal; exact .ok rfl)
      | ok bytes => cases kind <;> first | exact .ok rfl | exact .error .invalidState
#print axioms Memory.Renamed.loadLocal

/-- Taking a retained local's address preserves its mapped byte home pointer and all checks, and
    a span local's home names the relocated slot. -/
theorem Memory.Renamed.localAddress {indices : LocalIndexMap} {mapping : AllocationRenaming}
    {scopes : Nat → Nat → Prop} {source target : Memory}
    (related : Memory.Renamed mapping scopes source target) (index : Nat) (slot : LocalSlot)
    (bound : slot.Below mapping.sourceLimit) :
    ResultRenamed mapping (fun source target => target = indices.value mapping source)
      (localAddress source index slot)
      (localAddress target (indices.index index) (mapping.localSlot slot)) := by
  cases slot with
  | bytes _ reference | structWithSpans _ _ reference =>
    exact (related.formValue (.address reference) bound).imp fun left right formed same => by
      simp only [CIL.Safety.formValue, Bind.bind, Except.bind, checkedAt, Except.mapError]
        at formed
      split at formed <;> cases formed
      exact same
  | span width writable contents => exact .ok rfl
  | root _ | readOnlyRoot _ | opaque128 _ | array _ _
  | methodPointer _ _ | methodTable _ _ | object _ => exact .error _
#print axioms Memory.Renamed.localAddress

end CIL.Safety
