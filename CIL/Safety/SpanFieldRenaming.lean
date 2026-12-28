import CIL.Safety.CheckedMemoryRenaming
import CIL.Safety.MemoryInstructionRenaming
import CIL.Safety.ViewRenaming

/-!
# Span fields under allocation renaming

Corresponding span fields have related storage and hold corresponding views. An assignment
accepts a view exactly when the corresponding assignment accepts its image, because frame labels
split mapped identities alike (`Memory.Renamed.frameLabels`), and assignment keeps memories
related. Field loads, field stores and span operands given a field's address therefore transport
like any other memory instruction.
-/

namespace CIL.Safety

variable {mapping : AllocationRenaming} {scopes : Nat → Nat → Prop} {source target : Memory}

/-- Corresponding span fields have related storage, or the same fault. -/
theorem Memory.Renamed.spanFieldStorage (related : Memory.Renamed mapping scopes source target)
    (field : Reference) (bound : field.allocation < mapping.sourceLimit) :
    ResultEquivalent (fun left right => Allocation.Related scopes left right ∧
      ∀ owner other, left.kind = .frame owner → right.kind = .frame other →
        mapping.LabelsOrdered owner other) (CIL.Safety.spanFieldStorage source field)
      (CIL.Safety.spanFieldStorage target (mapping.reference field)) := by
  unfold CIL.Safety.spanFieldStorage
  rw [related.form field bound]
  cases CIL.Safety.form source field with
  | error fault => exact .error fault
  | ok formed =>
    simp only [Except.map, Bind.bind, Except.bind, AllocationRenaming.reference]
    have lookup := related.liveAllocation field.allocation bound
    generalize sourceFound : CIL.Safety.liveAllocation source field.allocation = sourceLive
      at lookup ⊢
    generalize targetFound :
        CIL.Safety.liveAllocation target (mapping.image field.allocation) = targetLive
      at lookup ⊢
    cases lookup with
    | error fault => exact .error fault
    | ok descriptor =>
      simp only [← descriptor.layout]
      split
      · refine .ok ⟨descriptor, fun owner other left right => ?_⟩
        exact related.frameLabels _ bound _ _
          (Memory.frameLabel_eq_some.mpr ⟨_, (liveAllocation_ok _ _ _ sourceFound).1, left⟩)
          (Memory.frameLabel_eq_some.mpr ⟨_, (liveAllocation_ok _ _ _ targetFound).1, right⟩)
      · exact .error _
#print axioms Memory.Renamed.spanFieldStorage

/-- Corresponding span fields grant the same authority. -/
theorem Memory.Renamed.spanFieldPermitted (related : Memory.Renamed mapping scopes source target)
    (field : Reference) (bound : field.allocation < mapping.sourceLimit) (writing : Bool) :
    CIL.Safety.spanFieldPermitted target writing (mapping.reference field) =
      CIL.Safety.spanFieldPermitted source writing field := by
  unfold CIL.Safety.spanFieldPermitted
  congr 1
  funext index
  exact related.permissions { field with offset := field.offset + index } bound writing
#print axioms Memory.Renamed.spanFieldPermitted

/-- Corresponding span fields record the same element width and access. -/
theorem Memory.Renamed.spanFieldType (related : Memory.Renamed mapping scopes source target)
    (field : Reference) (bound : field.allocation < mapping.sourceLimit) :
    CIL.Safety.spanFieldType target (mapping.reference field) =
      CIL.Safety.spanFieldType source field := by
  simp only [CIL.Safety.spanFieldType, AllocationRenaming.reference,
    related.cells field.allocation bound]
#print axioms Memory.Renamed.spanFieldType

/-- Corresponding span fields accept the same declared type, or fault alike. -/
theorem Memory.Renamed.spanFieldTyped (related : Memory.Renamed mapping scopes source target)
    (field : Reference) (bound : field.allocation < mapping.sourceLimit) (width : Nat)
    (writable : Bool) :
    CIL.Safety.spanFieldTyped target (mapping.reference field) width writable =
      CIL.Safety.spanFieldTyped source field width writable := by
  unfold CIL.Safety.spanFieldTyped
  rw [related.spanFieldType field bound]
  have storage := related.spanFieldStorage field bound
  generalize CIL.Safety.spanFieldStorage source field = sourceStorage at storage ⊢
  generalize CIL.Safety.spanFieldStorage target _ = targetStorage at storage ⊢
  cases storage <;> rfl
#print axioms Memory.Renamed.spanFieldTyped

/-- Corresponding span fields hold the same length cells. -/
theorem Memory.Renamed.spanFieldLengthCells (related : Memory.Renamed mapping scopes source target)
    (field : Reference) (bound : field.allocation < mapping.sourceLimit) :
    CIL.Safety.spanFieldLengthCells target (mapping.reference field) =
      CIL.Safety.spanFieldLengthCells source field := by
  simp only [CIL.Safety.spanFieldLengthCells, AllocationRenaming.reference,
    related.cells field.allocation bound]
#print axioms Memory.Renamed.spanFieldLengthCells

/-- A span field's slot names an identity the source has issued. -/
theorem Memory.Renamed.spanFieldSlot_below (related : Memory.Renamed mapping scopes source target)
    (formed : source.WellFormed) (field : Reference) :
    (source.slots field.allocation field.offset).Below mapping.sourceLimit := by
  cases held : source.slots field.allocation field.offset with
  | null => trivial
  | address reference =>
    change reference.allocation < mapping.sourceLimit
    rw [related.sourceLimit]
    exact formed.slots _ _ _ held
#print axioms Memory.Renamed.spanFieldSlot_below

/-- Corresponding span fields load corresponding views, or fail alike. -/
theorem Memory.Renamed.loadSpanField (related : Memory.Renamed mapping scopes source target)
    (formed : source.WellFormed) (field : Reference)
    (bound : field.allocation < mapping.sourceLimit) :
    ResultEquivalent (fun left right => right = mapping.spanView left)
      (CIL.Safety.loadSpanField source field)
      (CIL.Safety.loadSpanField target (mapping.reference field)) := by
  have slot := related.slots field.allocation bound field.offset
  have validated (length width : Nat) (writable : Bool) :
      (SpanView.mk (target.slots (mapping.image field.allocation) field.offset) length width
        writable).validate target =
      (SpanView.mk (source.slots field.allocation field.offset) length width writable).validate
        source := by
    rw [slot]
    exact related.spanValidate ⟨_, length, width, writable⟩
      (related.spanFieldSlot_below formed field)
  unfold CIL.Safety.loadSpanField
  apply ResultEquivalent.bind (related.spanFieldStorage field bound)
  intro _ _ _
  simp only [related.spanFieldPermitted field bound, related.spanFieldType field bound,
    related.spanFieldLengthCells field bound]
  simp only [AllocationRenaming.reference, validated]
  repeat first
    | exact .error _
    | exact .ok (by simp only [AllocationRenaming.spanView, slot])
    | (apply ResultEquivalent.bind_same; intro)
    | split
#print axioms Memory.Renamed.loadSpanField

/-- Corresponding views pass corresponding lifetime checks alike, since the backing buffer's
    frame label splits mapped identities as its image's label does. -/
theorem Memory.Renamed.spanFieldLifetime (related : Memory.Renamed mapping scopes source target)
    {sourceStorage targetStorage : Allocation}
    (storages : Allocation.Related scopes sourceStorage targetStorage)
    (owners : ∀ owner other, sourceStorage.kind = .frame owner → targetStorage.kind = .frame other →
      mapping.LabelsOrdered owner other) (view : SpanView)
    (viewBound : view.reference.Below mapping.sourceLimit) :
    CIL.Safety.spanFieldLifetime targetStorage target
        (mapping.spanView view) =
      CIL.Safety.spanFieldLifetime sourceStorage source view := by
  unfold CIL.Safety.spanFieldLifetime
  rw [related.spanValidate view viewBound]
  cases view.validate source with
  | error fault => rfl
  | ok unit =>
    simp only [Bind.bind, Except.bind]
    obtain ⟨reference, length, width, writable⟩ := view
    cases reference with
    | null => rfl
    | address reference =>
      change reference.allocation < mapping.sourceLimit at viewBound
      simp only [AllocationRenaming.spanView, AllocationRenaming.managedReference,
        AllocationRenaming.reference]
      have lookup := related.liveAllocation reference.allocation viewBound
      generalize sourceFound : CIL.Safety.liveAllocation source reference.allocation =
        sourceLive at lookup ⊢
      generalize targetFound :
        CIL.Safety.liveAllocation target (mapping.image reference.allocation) = targetLive
        at lookup ⊢
      cases lookup with
      | error fault => rfl
      | @ok backing targetBacking descriptor =>
        dsimp only
        have sourcePresent := (liveAllocation_ok _ _ _ sourceFound).1
        have targetPresent := (liveAllocation_ok _ _ _ targetFound).1
        have ordered (sourceLabel targetLabel : Nat)
            (sourceKind : backing.kind = .frame sourceLabel)
            (targetKind : targetBacking.kind = .frame targetLabel) :
            mapping.LabelsOrdered sourceLabel targetLabel :=
          related.frameLabels reference.allocation viewBound sourceLabel targetLabel
            (Memory.frameLabel_eq_some.mpr ⟨_, sourcePresent, sourceKind⟩)
            (Memory.frameLabel_eq_some.mpr ⟨_, targetPresent, targetKind⟩)
        have relatedCases {left right : StorageKind}
            (related : StorageKind.Related scopes left right) :
            left = right ∨ ∃ sourceLabel targetLabel,
              left = .frame sourceLabel ∧ right = .frame targetLabel := by
          cases related with
          | same => exact .inl rfl
          | frame _ => exact .inr ⟨_, _, rfl, rfl⟩
        have backingKinds := relatedCases descriptor.kind
        have storageKinds := relatedCases storages.kind
        generalize backing.kind = backingKind at backingKinds ordered ⊢
        generalize targetBacking.kind = targetBackingKind at backingKinds ordered ⊢
        generalize sourceStorage.kind = storageKind at storageKinds owners ⊢
        generalize targetStorage.kind = targetStorageKind at storageKinds owners ⊢
        have congruent {sourceLabel targetLabel owner other : Nat}
            (back : mapping.LabelsOrdered sourceLabel targetLabel)
            (home : mapping.LabelsOrdered owner other) :
            (if targetLabel ≤ other then (pure () : Checked Unit) else .error .expiredLifetime) =
            (if sourceLabel ≤ owner then pure () else .error .expiredLifetime) := by
          have order := back.order owner home.issued
          rw [home.mapped] at order
          exact ite_congr (propext order.symm) (fun _ => rfl) (fun _ => rfl)
        rcases backingKinds with same | ⟨_, _, rfl, rfl⟩
        · subst same
          rcases storageKinds with same | ⟨_, _, rfl, rfl⟩
          · subst same
            cases backingKind with
            | frame label =>
              cases storageKind <;>
                first | rfl | exact congruent (ordered label label rfl rfl) (owners _ _ rfl rfl)
            | _ => cases storageKind <;> rfl
          · cases backingKind with
            | frame label => exact congruent (ordered label label rfl rfl) (owners _ _ rfl rfl)
            | _ => rfl
        · rcases storageKinds with same | ⟨_, _, rfl, rfl⟩
          · subst same
            cases storageKind with
            | frame _ => exact congruent (ordered _ _ rfl rfl) (owners _ _ rfl rfl)
            | _ => rfl
          · exact congruent (ordered _ _ rfl rfl) (owners _ _ rfl rfl)
#print axioms Memory.Renamed.spanFieldLifetime

/-- A unit check is related to itself, including its exact fault. -/
private theorem unit_refl (result : Except Fault Unit) :
    ResultEquivalent (fun (_ _ : Unit) => True) result result := by
  cases result <;> first | exact .error _ | exact .ok trivial

/-- A span field accepts a view exactly when the corresponding field accepts its image. -/
theorem Memory.Renamed.spanFieldAssignable
    (related : Memory.Renamed mapping scopes source target) (field : Reference)
    (bound : field.allocation < mapping.sourceLimit) (view : SpanView)
    (viewBound : view.reference.Below mapping.sourceLimit) :
    ResultEquivalent (fun (_ _ : Unit) => True)
      (CIL.Safety.spanFieldAssignable source field view)
      (CIL.Safety.spanFieldAssignable target (mapping.reference field)
        (mapping.spanView view)) := by
  unfold CIL.Safety.spanFieldAssignable
  apply ResultEquivalent.bind (related.spanFieldStorage field bound)
  rintro sourceStorage targetStorage ⟨storages, owners⟩
  have immutable : (targetStorage.kind = .immutableStatic) =
      (sourceStorage.kind = .immutableStatic) := by
    have equal := storages.kind.immutable
    apply propext
    constructor <;> intro kind
    · have := congrArg (fun kind => kind == StorageKind.immutableStatic) kind
      simp only [beq_self_eq_true] at this
      exact (beq_iff_eq.mp (equal.trans this))
    · have := congrArg (fun kind => kind == StorageKind.immutableStatic) kind
      simp only [beq_self_eq_true] at this
      exact (beq_iff_eq.mp (equal.symm.trans this))
  rw [related.spanFieldLifetime storages owners view viewBound]
  simp only [immutable, related.spanFieldPermitted field bound, related.spanFieldType field bound,
    AllocationRenaming.spanView]
  exact unit_refl _
#print axioms Memory.Renamed.spanFieldAssignable

/-- Assigning corresponding views to corresponding span fields keeps memories related. -/
theorem Memory.Renamed.spanFieldWrite (related : Memory.Renamed mapping scopes source target)
    (field : Reference) (bound : field.allocation < mapping.sourceLimit) (view : SpanView) :
    Memory.Renamed mapping scopes (CIL.Safety.spanFieldWrite source field view)
      (CIL.Safety.spanFieldWrite target (mapping.reference field) (mapping.spanView view)) := by
  have saved := related.setSlot field bound view.reference
  refine ⟨saved.sourceLimit, saved.targetLimit, saved.allocations, ?_, ?_, saved.staticBindings,
    saved.stackLimit, saved.heapBudget, saved.slots, saved.literals, saved.literalsIssued,
    saved.pools, saved.poolsIssued, saved.collections, saved.frameLabels⟩
  · intro identity identityBound offset
    have identities : mapping.image identity = mapping.image field.allocation ↔
        identity = field.allocation :=
      ⟨mapping.injective _ _ identityBound bound, congrArg mapping.image⟩
    simp only [CIL.Safety.spanFieldWrite, CIL.Safety.setSlot, AllocationRenaming.reference,
      AllocationRenaming.spanView, identities, related.cells identity identityBound]
  · intro queried queryBound writing
    change permitted { CIL.Safety.setSlot target (mapping.reference field)
        (mapping.managedReference view.reference) with
          views := writeViews (CIL.Safety.setSlot target (mapping.reference field)
            (mapping.managedReference view.reference)) (mapping.reference field)
              spanFieldSize } writing (mapping.reference queried) =
      permitted { CIL.Safety.setSlot source field view.reference with
        views := writeViews (CIL.Safety.setSlot source field view.reference) field
          spanFieldSize } writing queried
    rw [writeViews_permitted, writeViews_permitted]
    exact (saved.prependView ⟨field.allocation, field.offset, spanFieldSize, true, false⟩
      bound).permissions queried queryBound writing
#print axioms Memory.Renamed.spanFieldWrite

/-- Corresponding span field assignments keep memories related, or fail alike. -/
theorem Memory.Renamed.storeSpanField (related : Memory.Renamed mapping scopes source target)
    (field : Reference) (bound : field.allocation < mapping.sourceLimit) (view : SpanView)
    (viewBound : view.reference.Below mapping.sourceLimit) :
    ResultEquivalent (Memory.Renamed mapping scopes) (CIL.Safety.storeSpanField source field view)
      (CIL.Safety.storeSpanField target (mapping.reference field) (mapping.spanView view)) := by
  unfold CIL.Safety.storeSpanField
  apply ResultEquivalent.bind (related.spanFieldAssignable field bound view viewBound)
  intro _ _ _
  exact .ok (related.spanFieldWrite field bound view)
#print axioms Memory.Renamed.storeSpanField

/-- The ordinary byte ranges are invariant and the view names the corresponding buffer. -/
theorem Memory.Renamed.loadHolder (related : Memory.Renamed mapping scopes source target)
    (formed : source.WellFormed) (home : Reference) (bound : home.allocation < mapping.sourceLimit)
    (size : Nat) (field : SpanField) :
    ResultRenamed mapping (fun left right => right = mapping.value left)
      (CIL.Safety.loadHolder source home size field)
      (CIL.Safety.loadHolder target (mapping.reference home) size field) := by
  simp only [CIL.Safety.loadHolder]
  split
  · exact .error _
  · apply (related.checkedReadSnapshot home bound field.offset 1 (.address home) field.offset).bind
    rintro front _ rfl
    let address := { home with offset := home.offset + field.offset }
    apply ((related.loadSpanField formed address bound).checkedAt (.address address)
      spanFieldSize).bind
    rintro view _ rfl
    by_cases mismatch : (view.width != field.width || view.writable != field.writable) = true
    · simp only [AllocationRenaming.spanView, mismatch, ite_true]
      exact .error _
    · simp only [AllocationRenaming.spanView, mismatch, Bool.false_eq_true, ite_false]
      let stop := field.offset + spanFieldSize
      let tail := { home with offset := home.offset + stop }
      apply (related.checkedReadSnapshot tail bound (size - stop) 1
        (.address tail) (size - stop)).bind
      rintro back _ rfl
      exact .ok rfl
#print axioms Memory.Renamed.loadHolder

/-- A holder store checks the same byte ranges and reference lifetime in related memories. -/
theorem Memory.Renamed.storeHolder (related : Memory.Renamed mapping scopes source target)
    (home : Reference) (bound : home.allocation < mapping.sourceLimit)
    (size : Nat) (field : SpanField) (bytes : HolderBytes)
    (view : SpanView) (viewBound : view.reference.Below mapping.sourceLimit) :
    ResultRenamed mapping (Memory.Renamed mapping scopes)
      (CIL.Safety.storeHolder source home size field bytes view)
      (CIL.Safety.storeHolder target (mapping.reference home) size field bytes
        (mapping.spanView view)) := by
  by_cases mismatch : (bytes.1.length != field.offset ||
      field.offset + spanFieldSize + bytes.2.length != size ||
      view.width != field.width || view.writable != field.writable) = true <;>
    simp only [CIL.Safety.storeHolder, AllocationRenaming.spanView, mismatch, ite_true,
      Bool.false_eq_true, ite_false]
  · exact .error _
  · apply (related.checkedWriteSnapshot home bound bytes.1 1 (.address home) field.offset).bind
    intro _ _ first
    let tail := { home with offset := home.offset + (field.offset + spanFieldSize) }
    apply (first.checkedWriteSnapshot tail bound bytes.2 1 (.address tail) bytes.2.length).bind
    intro _ _ second
    let address := { home with offset := home.offset + field.offset }
    exact (second.storeSpanField address bound view viewBound).checkedAt (.address address)
      spanFieldSize
#print axioms Memory.Renamed.storeHolder

/-- A field address formed from a bounded struct address is itself bounded. -/
private theorem spanFieldAddress_below (related : Memory.Renamed mapping scopes source target)
    (formed : source.WellFormed) {receiver field : Reference} {offset : Nat}
    (found : spanFieldAddress source receiver offset = .ok field) :
    field.allocation < mapping.sourceLimit := by
  rw [related.sourceLimit]
  exact formed.form_below (checked_add_result_valid _ _ _ _ _ _ _ found)

/-- `ldfld` of a span field loads the corresponding view in the corresponding struct. -/
theorem Memory.Renamed.loadSpanFieldValueResult {indices : LocalIndexMap}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (offset width : Nat) (writable : Bool) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (loadSpanFieldValue offset width writable stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (loadSpanFieldValue offset width writable stack source)
      (loadSpanFieldValue offset width writable (stack.map (indices.value mapping)) target) := by
  unfold loadSpanFieldValue at observable ⊢
  split at observable
  · rename_i receiver rest
    have receiverBound : receiver.allocation < mapping.sourceLimit := bounds _ List.mem_cons_self
    simp only [List.map_cons, LocalIndexMap.value, AllocationRenaming.managedReference,
      spanFieldAddress]
    apply (related.checkedAdd receiver receiverBound 1 (BitVec.ofNat 64 offset) _ 0).bindWithSuccess
    intro field otherField found same
    subst otherField
    have fieldBound := spanFieldAddress_below related formed found
    apply ((related.loadSpanField formed field fieldBound).checkedAt (.address field)
      spanFieldSize).bind
    intro view otherView same
    subst otherView
    by_cases mismatch : (view.width != width || view.writable != writable) = true
    · simp only [AllocationRenaming.spanView, mismatch, ite_true]
      exact .error _
    · simp only [AllocationRenaming.spanView, mismatch, Bool.false_eq_true, ite_false]
      exact .ok ⟨related, by simp [LocalIndexMap.value, AllocationRenaming.spanView]⟩
  · rename_i receiver rest
    have receiverBound : receiver.allocation < mapping.sourceLimit := bounds _ List.mem_cons_self
    simp only [List.map_cons, LocalIndexMap.value, AllocationRenaming.managedReference,
      spanFieldAddress]
    apply (related.checkedAdd receiver receiverBound 1 (BitVec.ofNat 64 offset) _ 0).bindWithSuccess
    intro field otherField found same
    subst otherField
    have fieldBound := spanFieldAddress_below related formed found
    apply ((related.loadSpanField formed field fieldBound).checkedAt (.address field)
      spanFieldSize).bind
    intro view otherView same
    subst otherView
    by_cases mismatch : (view.width != width || view.writable != writable) = true
    · simp only [AllocationRenaming.spanView, mismatch, ite_true]
      exact .error _
    · simp only [AllocationRenaming.spanView, mismatch, Bool.false_eq_true, ite_false]
      exact .ok ⟨related, by simp [LocalIndexMap.value, AllocationRenaming.spanView]⟩
  all_goals cases observable
#print axioms Memory.Renamed.loadSpanFieldValueResult

/-- `ldflda` of a span field forms the corresponding address in the corresponding struct. -/
theorem Memory.Renamed.spanFieldReferenceResult {indices : LocalIndexMap}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (offset width : Nat) (writable : Bool) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (spanFieldReference offset width writable stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (spanFieldReference offset width writable stack source)
      (spanFieldReference offset width writable (stack.map (indices.value mapping)) target) := by
  unfold spanFieldReference at observable ⊢
  split at observable
  all_goals first
    | cases observable
    | (rename_i receiver rest
       have receiverBound : receiver.allocation < mapping.sourceLimit :=
         bounds _ List.mem_cons_self
       simp only [List.map_cons, LocalIndexMap.value, AllocationRenaming.managedReference,
         spanFieldAddress]
       apply (related.checkedAdd receiver receiverBound 1 (BitVec.ofNat 64 offset) _
         0).bindWithSuccess
       intro field otherField found same
       subst otherField
       have fieldBound := spanFieldAddress_below related formed found
       rw [related.spanFieldTyped field fieldBound]
       apply ((ResultEquivalent.eq_refl _).checkedAt (.address field) spanFieldSize).bind
       intro left right same
       subst right
       exact .ok ⟨related, by simp [LocalIndexMap.value, AllocationRenaming.managedReference]⟩)
#print axioms Memory.Renamed.spanFieldReferenceResult

/-- `stfld` of a span field assigns the corresponding view to the corresponding field. -/
theorem Memory.Renamed.storeSpanFieldValueResult {indices : LocalIndexMap}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (offset width : Nat) (writable : Bool) (stack : List Value)
    (bounds : ∀ value ∈ stack, value.Below mapping.sourceLimit)
    (observable : SuccessOrThrow (storeSpanFieldValue offset width writable stack source)) :
    ResultRenamed mapping
      (fun left right => Memory.Renamed mapping scopes left.1 right.1 ∧
        right.2 = left.2.map (indices.value mapping))
      (storeSpanFieldValue offset width writable stack source)
      (storeSpanFieldValue offset width writable (stack.map (indices.value mapping)) target) := by
  unfold storeSpanFieldValue at observable ⊢
  split at observable
  · rename_i view receiver rest
    have viewBound : view.reference.Below mapping.sourceLimit := bounds _ List.mem_cons_self
    have receiverBound : receiver.allocation < mapping.sourceLimit :=
      bounds _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.map_cons, LocalIndexMap.value, AllocationRenaming.managedReference,
      spanFieldAddress]
    by_cases mismatch : (view.width != width || view.writable != writable) = true
    · simp only [AllocationRenaming.spanView, mismatch, ite_true]
      exact .error _
    · simp only [mismatch, Bool.false_eq_true, ite_false]
      have unchanged : ((mapping.spanView view).width != width ||
          (mapping.spanView view).writable != writable) = false := by
        simpa [AllocationRenaming.spanView] using mismatch
      simp only [unchanged, Bool.false_eq_true, ite_false]
      apply (related.checkedAdd receiver receiverBound 1 (BitVec.ofNat 64 offset) _
        0).bindWithSuccess
      intro field otherField found same
      subst otherField
      have fieldBound := spanFieldAddress_below related formed found
      apply ((related.storeSpanField field fieldBound view viewBound).checkedAt
        (.address field) spanFieldSize).bind
      intro left right memories
      exact .ok ⟨memories, rfl⟩
  · rename_i reference length receiver rest
    cases writable with
    | true => cases observable
    | false =>
      let view : SpanView := ⟨reference, length, width, false⟩
      have viewBound : reference.Below mapping.sourceLimit := bounds _ List.mem_cons_self
      have receiverBound : receiver.allocation < mapping.sourceLimit :=
        bounds _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [List.map_cons, LocalIndexMap.value, AllocationRenaming.managedReference,
        spanFieldAddress, Bool.false_eq_true, ite_false]
      apply (related.checkedAdd receiver receiverBound 1 (BitVec.ofNat 64 offset) _
        0).bindWithSuccess
      intro field otherField found same
      subst otherField
      have fieldBound := spanFieldAddress_below related formed found
      apply ((related.storeSpanField field fieldBound view viewBound).checkedAt
        (.address field) spanFieldSize).bind
      intro left right memories
      exact .ok ⟨memories, rfl⟩
  all_goals cases observable
#print axioms Memory.Renamed.storeSpanFieldValueResult

/-- A span operand given as a span field's address reads the corresponding view; any other operand
    is passed as its image. -/
theorem Memory.Renamed.spanFieldOperandResult {indices : LocalIndexMap}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed)
    (value : Value) (bound : value.Below mapping.sourceLimit) :
    ResultRenamed mapping
      (fun left right => right = indices.value mapping left ∧ left.Below mapping.sourceLimit)
      (spanFieldOperand source value)
      (spanFieldOperand target (indices.value mapping value)) := by
  cases value
  case reference reference | readOnlyReference reference =>
    cases reference with
    | null => exact .ok ⟨rfl, bound⟩
    | address field =>
      change field.allocation < mapping.sourceLimit at bound
      simp only [LocalIndexMap.value, AllocationRenaming.managedReference, spanFieldOperand]
      have storage := related.spanFieldStorage field bound
      generalize CIL.Safety.spanFieldStorage source field = sourceStorage at storage ⊢
      generalize CIL.Safety.spanFieldStorage target _ = targetStorage at storage ⊢
      cases storage with
      | error fault => exact .ok ⟨rfl, bound⟩
      | ok _ =>
        apply ((related.loadSpanField formed field bound).checkedAt (.address field)
          spanFieldSize).bindWithSuccess
        intro view otherView loaded same
        subst otherView
        have viewBound : view.reference.Below mapping.sourceLimit := by
          have reference := loadSpanField_reference (checkedAt_ok loaded)
          rw [reference]
          exact related.spanFieldSlot_below formed field
        exact .ok ⟨by simp [LocalIndexMap.value], viewBound⟩
  all_goals exact .ok ⟨rfl, bound⟩
#print axioms Memory.Renamed.spanFieldOperandResult

/-- Span operands given as span field addresses read corresponding views. -/
theorem Memory.Renamed.spanFieldOperandsResult {indices : LocalIndexMap}
    (related : Memory.Renamed mapping scopes source target) (formed : source.WellFormed) :
    ∀ (count : Nat) (stack : List Value),
      (∀ value ∈ stack, value.Below mapping.sourceLimit) →
      ResultRenamed mapping
        (fun left right => right = left.map (indices.value mapping) ∧
          ∀ value ∈ left, value.Below mapping.sourceLimit)
        (spanFieldOperands source count stack)
        (spanFieldOperands target count (stack.map (indices.value mapping)))
  | 0, _, bounds => .ok ⟨rfl, bounds⟩
  | _ + 1, [], _ => .ok ⟨rfl, by simp⟩
  | count + 1, value :: rest, bounds => by
    simp only [spanFieldOperands, List.map_cons]
    apply (related.spanFieldOperandResult (indices := indices) formed value
      (bounds value List.mem_cons_self)).bind
    intro head otherHead ⟨same, headBound⟩
    subst otherHead
    apply (related.spanFieldOperandsResult formed count rest
      (fun other member => bounds other (List.mem_cons_of_mem _ member))).bind
    intro tail otherTail ⟨same, tailBounds⟩
    subst otherTail
    refine .ok ⟨rfl, ?_⟩
    intro other member
    rcases List.mem_cons.mp member with rfl | member
    · exact headBound
    · exact tailBounds other member
#print axioms Memory.Renamed.spanFieldOperandsResult

end CIL.Safety
