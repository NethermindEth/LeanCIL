import CIL.Safety.Execution
import CIL.Safety.SpanViewLemmas
import CIL.Safety.ArrayViewLemmas
import CIL.Safety.SpanFieldLemmas

/-!
# Instruction effects and value validity

Facts about the checked interpreter's straight-line instructions. `Value.Valid` says a value
may sit on the stack: a numeric scalar, or a reference that still forms in memory. Every
successful instruction has an `InstructionContract`: its only memory change is one checked
write (an `InstructionEffect`), and it maps valid inputs to valid outputs. Well-formedness
and allocation extension across instructions follow from these.
-/

namespace CIL.Safety

/-- Empty spans retain their element width and capability without reading or changing memory. -/
theorem memoryInstruction_emptySpan (memory : Memory) (stack : List Value)
    (width : Nat) (writable : Bool) (bounded : 0 < width ∧ width < 2^64) :
    memoryInstruction (.spanEmpty width writable) stack memory =
      .ok (memory, .bufferSpan ⟨.null, 0, width, writable⟩ :: stack) := by
  simp [memoryInstruction, otherMemoryInstruction, unspecifiedOperands,
    CIL.MemoryOp.argumentCount, SpanView.validate, bounded, checkedAt]
  rfl
#print axioms memoryInstruction_emptySpan

theorem instructions_append (first second : List CIL.Instruction) (stack : List Value)
    (m : Memory) :
    instructions (first ++ second) stack m =
      (instructions first stack m).bind
        (fun (memory, values) => instructions second values memory) := by
  induction first generalizing stack m with
  | nil => rfl
  | cons op first ih =>
    simp only [List.cons_append, instructions]
    cases hi : instruction op stack m with
    | error fault => rfl
    | ok result =>
      rcases result with ⟨memory, values⟩
      exact ih values memory

/-- Reference validity is independent of readable initialization and access
    width. A span's accessible bytes are checked by the memory operation. -/
def Value.Valid (m : Memory) : Value → Prop
  | .typeHandle _ | .runtimeType _ | .methodPointer _ | .methodTable _ | .object .null => True
  | .object (.address r) => formObject m (.address r) = .ok (.object (.address r))
  | .scalar value => numericValue value = true
  | .bufferSpan view | .holder _ view => view.validate m = .ok ()
  | .array view => view.validate m = .ok ()
  | .readOnlyReference .null => True
  | .readOnlyReference (.address r) => form m r = .ok r
  | .reference .null | .span .null _ => True
  | .reference (.address r) | .span (.address r) _ => form m r = .ok r
  -- A home names a frame slot and addresses no memory; a call checks the view it reads.
  | .spanHome _ => True

/-- Every value in the list is valid in `m`. -/
def ValuesValid (m : Memory) (values : List Value) : Prop :=
  ∀ value ∈ values, value.Valid m

theorem ValuesValid.append {m : Memory} {left right : List Value}
    (hl : ValuesValid m left) (hr : ValuesValid m right) : ValuesValid m (left ++ right) := by
  intro value member
  rcases List.mem_append.mp member with member | member
  · exact hl _ member
  · exact hr _ member

theorem ValuesValid.head {m : Memory} {value : Value} {values : List Value}
    (valid : ValuesValid m (value :: values)) : value.Valid m := valid _ (by simp)

theorem ValuesValid.tail {m : Memory} {value : Value} {values : List Value}
    (valid : ValuesValid m (value :: values)) : ValuesValid m values :=
  fun _ member => valid _ (List.mem_cons_of_mem _ member)

theorem ValuesValid.cons {m : Memory} {value : Value} {values : List Value}
    (head : value.Valid m) (tail : ValuesValid m values) : ValuesValid m (value :: values) := by
  intro value member
  rcases List.mem_cons.mp member with rfl | member
  · exact head
  · exact tail _ member

theorem form_returns_input (m : Memory) (r result : Reference) (h : form m r = .ok result) :
    result = r := by
  unfold form at h
  cases hl : liveAllocation m r.allocation <;>
    simp only [hl, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  · cases h
  · split at h
    · exact Except.ok.inj h |>.symm
    · cases h

theorem formValue_returns_input (m : Memory) (r : ManagedReference) (value : Value)
    (h : formValue m r = .ok value) : value = .reference r := by
  cases r with
  | null => cases h; rfl
  | address r =>
    simp only [formValue] at h
    cases hf : form m r <;>
      simp only [hf, checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure,
        Except.pure] at h
    · cases h
    · rename_i formed
      have same := form_returns_input _ _ _ hf
      cases h
      rw [same]

/-- A formed object reference is returned unchanged. -/
theorem formObject_returns_input {m : Memory} {reference : ManagedReference} {value : Value}
    (formed : formObject m reference = .ok value) : value = .object reference := by
  cases reference with
  | null => cases formed; rfl
  | address r =>
    simp only [formObject, checkedAt, Except.mapError, Bind.bind, Except.bind] at formed
    split at formed
    · cases formed
    · split at formed
      · split at formed
        · cases formed; rfl
        · cases formed
      · cases formed

/-- A formed object reference is a valid stack value. -/
theorem formObject_result_valid {m : Memory} {reference : ManagedReference} {value : Value}
    (formed : formObject m reference = .ok value) : value.Valid m := by
  have same := formObject_returns_input formed
  subst value
  cases reference with
  | null => exact True.intro
  | address r => exact formed

/-- A type test leaves a valid object reference: its formed operand, or null. -/
theorem objectTest_valid {m : Memory} {type : CIL.Extraction.TypeExpr} {throwing : Bool}
    {reference result : ManagedReference}
    (tested : objectTest m type throwing reference = .ok result) :
    (Value.object result).Valid m := by
  unfold objectTest at tested
  cases formed : formObject m reference with
  | error fault => simp [formed, Bind.bind, Except.bind] at tested
  | ok value =>
    simp only [formed, Bind.bind, Except.bind] at tested
    cases reference with
    | null => cases tested; exact True.intro
    | address object =>
      simp only at tested
      cases typed : runtimeTypeOf m object with
      | error fault => simp [typed] at tested
      | ok runtime =>
        simp only [typed] at tested
        have valid := formObject_result_valid formed
        rw [formObject_returns_input formed] at valid
        split at tested
        · cases tested; exact valid
        · split at tested
          · cases tested
          · cases tested; exact True.intro
#print axioms objectTest_valid

/-- Object formation needs only the allocation table entry, which extension keeps. -/
theorem formObject_preserved {m result : Memory} {reference : ManagedReference}
    (formed : formObject m reference = .ok (.object reference)) (wellFormed : m.WellFormed)
    (ext : AllocationExtension m result) :
    formObject result reference = .ok (.object reference) := by
  cases reference with
  | null => rfl
  | address r =>
    cases found : m.allocations r.allocation with
    | none =>
      simp [formObject, liveAllocation, found, checkedAt, Except.mapError, Bind.bind,
        Except.bind] at formed
    | some allocation =>
      have kept := ext.lookup r.allocation (wellFormed.allocations _ _ found).1
      rw [found] at kept
      simpa only [formObject, liveAllocation, kept, found] using formed

/-- A formed non-null object reference names an identity already issued. -/
theorem formObject_issued {m : Memory} {reference : Reference} {value : Value}
    (formed : formObject m (.address reference) = .ok value) (wellFormed : m.WellFormed) :
    reference.allocation < m.nextIdentity := by
  cases found : m.allocations reference.allocation with
  | none =>
    simp [formObject, liveAllocation, found, checkedAt, Except.mapError, Bind.bind,
      Except.bind] at formed
  | some allocation => exact (wellFormed.allocations _ _ found).1

/-- A successful slot store checked the slot's write authority and the stored reference, and
    changed only that slot. -/
theorem storeSlot_ok {m result : Memory} {field : Reference} {value : ManagedReference}
    (stored : storeSlot m field value = .ok result) :
    access m field objectFieldSlot ordinaryAccessAlignment true = .ok () ∧
      formObject m value = .ok (.object value) ∧ result = setSlot m field value := by
  unfold storeSlot at stored
  cases accessed : access m field objectFieldSlot ordinaryAccessAlignment true <;>
    simp only [accessed, checkedAt, Except.mapError, Bind.bind, Except.bind] at stored
  · cases stored
  · cases formed : formObject m value with
    | error => simp only [formed] at stored; cases stored
    | ok formedValue =>
      simp only [formed, Pure.pure, Except.pure, Except.ok.injEq] at stored
      have same := formObject_returns_input formed
      subst same
      exact ⟨rfl, rfl, stored.symm⟩

/-- A slot store keeps memory well formed: the stored reference formed, so it was issued. -/
theorem storeSlot_preserves_wellFormed {m result : Memory} {field : Reference}
    {value : ManagedReference} (hm : m.WellFormed)
    (stored : storeSlot m field value = .ok result) : result.WellFormed := by
  obtain ⟨-, formed, rfl⟩ := storeSlot_ok stored
  exact setSlot_preserves_wellFormed hm fun reference held => by
    subst held
    exact formObject_issued formed hm

#print axioms formObject_returns_input
#print axioms formObject_result_valid
#print axioms formObject_preserved
/-- A loaded field reference formed, so it is a valid stack value. -/
theorem loadSlot_valid {m : Memory} {field : Reference} {value : Value}
    (loaded : loadSlot m field = .ok value) : value.Valid m := by
  unfold loadSlot at loaded
  cases accessed : access m field objectFieldSlot ordinaryAccessAlignment false <;>
    simp only [accessed, checkedAt, Except.mapError, Bind.bind, Except.bind] at loaded
  · cases loaded
  · exact formObject_result_valid loaded

#print axioms formObject_issued
#print axioms loadSlot_valid
#print axioms storeSlot_ok
#print axioms storeSlot_preserves_wellFormed

/-- An array whose extent was checked in `memory` is a valid stack value there. -/
theorem checkedArray_valid (view : ArrayView) (memory : Memory) (reference : ManagedReference)
    (width : Nat) (done : Unit)
    (formed : checkedAt reference width (view.validate memory) = .ok done) :
    (Value.array view).Valid memory := by
  cases done
  exact checkedAt_ok formed

/-- The array a value-array field holds was validated before it was pushed. -/
theorem arrayOfSlot_valid {m : Memory} {held : ManagedReference} {element : CIL.ArrayElement}
    {value : Value} (loaded : arrayOfSlot m held element = .ok value) : value.Valid m := by
  unfold arrayOfSlot at loaded
  repeat' first
    | solve | cases loaded; apply checkedArray_valid; assumption
    | cases loaded
    | split at loaded
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded

/-- A loaded value-array field is a valid stack value. -/
theorem loadArraySlot_valid {m : Memory} {field : Reference} {element : CIL.ArrayElement}
    {value : Value} (loaded : loadArraySlot m field element = .ok value) : value.Valid m := by
  unfold loadArraySlot at loaded
  cases accessed : access m field objectFieldSlot ordinaryAccessAlignment false <;>
    simp only [accessed, checkedAt, Except.mapError, Bind.bind, Except.bind] at loaded
  · cases loaded
  · exact arrayOfSlot_valid loaded

/-- A non-null reference kept for an array names an allocation, so its identity was issued. -/
theorem arraySlotValue_issued {m : Memory} {view : ArrayView} {element : CIL.ArrayElement}
    {reference : Reference} (valued : arraySlotValue m view element = .ok (.address reference))
    (wellFormed : m.WellFormed) : reference.allocation < m.nextIdentity := by
  unfold arraySlotValue at valued
  split at valued
  · cases valued
  · rename_i address _
    cases found : m.allocations address.allocation with
    | none =>
      simp [liveAllocation, found, checkedAt, Except.mapError, Bind.bind, Except.bind] at valued
    | some allocation =>
      have issued := (wellFormed.allocations _ _ found).1
      simp only [liveAllocation, found, checkedAt, Except.mapError, Bind.bind, Except.bind,
        Pure.pure, Except.pure] at valued
      repeat' first
        | solve | cases valued; exact issued
        | cases valued
        | split at valued

/-- A successful value-array field store checked the slot's write authority and the array, and
    changed only that slot. -/
theorem storeArraySlot_ok {m result : Memory} {field : Reference} {view : ArrayView}
    {element : CIL.ArrayElement} (stored : storeArraySlot m field view element = .ok result) :
    access m field objectFieldSlot ordinaryAccessAlignment true = .ok () ∧
      ∃ held, arraySlotValue m view element = .ok held ∧ result = setSlot m field held := by
  unfold storeArraySlot at stored
  cases accessed : access m field objectFieldSlot ordinaryAccessAlignment true <;>
    simp only [accessed, checkedAt, Except.mapError, Bind.bind, Except.bind] at stored
  · cases stored
  · cases valued : arraySlotValue m view element with
    | error => simp only [valued] at stored; cases stored
    | ok held =>
      simp only [valued, Pure.pure, Except.pure, Except.ok.injEq] at stored
      exact ⟨rfl, held, rfl, stored.symm⟩

/-- A value-array field store keeps memory well formed: the kept reference names an allocation. -/
theorem storeArraySlot_preserves_wellFormed {m result : Memory} {field : Reference}
    {view : ArrayView} {element : CIL.ArrayElement} (hm : m.WellFormed)
    (stored : storeArraySlot m field view element = .ok result) : result.WellFormed := by
  obtain ⟨-, held, valued, rfl⟩ := storeArraySlot_ok stored
  exact setSlot_preserves_wellFormed hm fun reference same => by
    subst same
    exact arraySlotValue_issued valued hm

#print axioms checkedArray_valid
#print axioms arrayOfSlot_valid
#print axioms loadArraySlot_valid
#print axioms arraySlotValue_issued
#print axioms storeArraySlot_ok
#print axioms storeArraySlot_preserves_wellFormed

theorem formValue_result_valid (m : Memory) (r : ManagedReference) (value : Value)
    (h : formValue m r = .ok value) : value.Valid m := by
  have same := formValue_returns_input _ _ _ h
  subst value
  cases r with
  | null => exact True.intro
  | address r =>
    cases hf : form m r <;>
      simp only [formValue, hf, checkedAt, Except.mapError, Bind.bind, Except.bind,
        Pure.pure, Except.pure] at h
    · cases h
    · rename_i formed
      have same := form_returns_input _ _ _ hf
      subst formed
      exact hf

/-- Forming a reference also validates the same address with a readonly restriction. -/
theorem formValue_readOnly_valid (m : Memory) (reference : ManagedReference) (value : Value)
    (formed : formValue m reference = .ok value) :
    (Value.readOnlyReference reference).Valid m := by
  have valid := formValue_result_valid m reference value formed
  rw [formValue_returns_input m reference value formed] at valid
  cases reference <;> exact valid

#print axioms formValue_readOnly_valid

/-- `checkedValue` either faults or returns its input, which is then valid. -/
theorem checkedValue_valid (m : Memory) (value result : Value)
    (h : checkedValue m value = .ok result) : result = value ∧ result.Valid m := by
  cases value with
  | typeHandle _ | runtimeType _ | methodPointer _ | methodTable _ => cases h; exact ⟨rfl, trivial⟩
  | spanHome _ => cases h
  | object r =>
    exact ⟨formObject_returns_input h, formObject_result_valid h⟩
  | scalar value =>
    simp only [checkedValue] at h
    split at h
    · rename_i numeric
      cases h
      exact ⟨rfl, numeric⟩
    · cases h
  | reference r =>
    exact ⟨formValue_returns_input _ _ _ h, formValue_result_valid _ _ _ h⟩
  | bufferSpan view | array view | holder _ view =>
    cases formed : view.validate m <;>
      simp only [checkedValue, formed, checkedAt, Except.mapError, Bind.bind, Except.bind,
        Pure.pure, Except.pure] at h
    · cases h
    · rename_i validated
      cases validated
      cases h
      exact ⟨rfl, formed⟩
  | readOnlyReference r =>
    cases formed : formValue m r <;>
      simp only [checkedValue, formed, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    · cases h
    · cases h
      have valid := formValue_result_valid _ _ _ formed
      rw [formValue_returns_input _ _ _ formed] at valid
      cases r <;> exact ⟨rfl, valid⟩
  | span r length =>
    simp only [checkedValue] at h
    cases hf : formValue m r <;>
      simp only [hf, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    · cases h
    · have valid := formValue_result_valid _ _ _ hf
      have same := formValue_returns_input _ _ _ hf
      cases h
      rw [same] at valid
      cases r <;> exact ⟨rfl, valid⟩

theorem checkedValue_of_valid (m : Memory) (value : Value) (valid : value.Valid m)
    (free : value.isHome = false) : checkedValue m value = .ok value := by
  cases value with
  | typeHandle _ | runtimeType _ | methodPointer _ | methodTable _ => rfl
  | spanHome _ => cases free
  | object r =>
    cases r with
    | null => rfl
    | address r => exact valid
  | scalar value => simp only [Value.Valid] at valid; simp [checkedValue, valid]
  | bufferSpan view | array view | holder _ view =>
    simp only [Value.Valid] at valid
    simp [checkedValue, valid, checkedAt, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  | readOnlyReference r => cases r <;>
      simp_all [Value.Valid, checkedValue, formValue, checkedAt, Except.mapError,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
  | reference r => cases r <;>
      simp_all [Value.Valid, checkedValue, formValue, checkedAt, Except.mapError,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
  | span r length => cases r <;>
      simp_all [Value.Valid, checkedValue, formValue, checkedAt, Except.mapError,
        Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Valid values stay valid when memory only gains allocations. -/
theorem ValuesValid.preserve {m result : Memory} {values : List Value}
    (valid : ValuesValid m values) (hm : m.WellFormed) (ext : AllocationExtension m result) :
    ValuesValid result values := by
  intro value member
  have hv := valid value member
  cases value with
  | typeHandle _ | runtimeType _ | scalar value | methodPointer _ | methodTable _ | spanHome _ => exact hv
  | object r =>
    cases r with
    | null => exact True.intro
    | address r => exact formObject_preserved hv hm ext
  | bufferSpan view | holder _ view => exact view.validate_preserved hv hm ext
  | array view => exact view.validate_preserved hv hm ext
  | readOnlyReference r =>
    cases r with
    | null => exact True.intro
    | address r => exact ext.preserves_reference hm r r hv
  | reference r =>
    cases r with
    | null => exact True.intro
    | address r => exact ext.preserves_reference hm r r hv
  | span r length =>
    cases r with
    | null => exact True.intro
    | address r => exact ext.preserves_reference hm r r hv

theorem checkedValues_valid (m : Memory) (values result : List Value)
    (h : values.mapM (checkedValue m) = .ok result) :
    result = values ∧ ValuesValid m result := by
  induction values generalizing result with
  | nil => cases h; exact ⟨rfl, by simp [ValuesValid]⟩
  | cons value values ih =>
    simp only [List.mapM_cons] at h
    cases hc : checkedValue m value <;> simp only [hc, Bind.bind, Except.bind] at h
    · cases h
    · rename_i checked
      have first := checkedValue_valid _ _ _ hc
      cases hr : values.mapM (checkedValue m) <;> simp only [hr, Pure.pure, Except.pure] at h
      · cases h
      · rename_i rest
        have tail := ih rest hr
        cases h
        refine ⟨by rw [first.1, tail.1], ?_⟩
        intro value member
        rcases List.mem_cons.mp member with rfl | member
        · exact first.2
        · exact tail.2 _ member

#print axioms checkedValue_valid
#print axioms checkedValue_of_valid
#print axioms ValuesValid.preserve
#print axioms checkedValues_valid

/-- Values valid in `memory`, none of them a home, pass the argument and result checks
    unchanged. -/
theorem checkedValues_of_valid {memory : Memory} {values : List Value}
    (valid : ValuesValid memory values) (free : ∀ value ∈ values, value.isHome = false) :
    values.mapM (checkedValue memory) = .ok values := by
  induction values with
  | nil => rfl
  | cons value rest restChecked =>
    have head := checkedValue_of_valid memory value (valid value (List.mem_cons_self ..))
      (free value (List.mem_cons_self ..))
    have tail := restChecked (fun other member => valid other (List.mem_cons_of_mem _ member))
      (fun other member => free other (List.mem_cons_of_mem _ member))
    simp only [List.mapM_cons, head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure]

#print axioms checkedValues_of_valid

/-- Valid values pass the argument and result checks unchanged, or one of them is a home and
    the check faults with `.invalidState`. -/
theorem checkedValues_of_valid_or_home {memory : Memory} :
    ∀ {values : List Value}, ValuesValid memory values →
      values.mapM (checkedValue memory) = .ok values ∨
        values.mapM (checkedValue memory) = .error .invalidState
  | [], _ => .inl rfl
  | value :: rest, valid => by
    have restValid : ValuesValid memory rest :=
      fun other member => valid other (List.mem_cons_of_mem _ member)
    cases value with
    | spanHome _ =>
      exact .inr (by simp [List.mapM_cons, checkedValue, Bind.bind, Except.bind])
    | _ =>
      have head := checkedValue_of_valid memory _ (valid _ (List.mem_cons_self ..)) rfl
      rcases checkedValues_of_valid_or_home restValid with tail | tail <;>
        simp [List.mapM_cons, head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure]

#print axioms checkedValues_of_valid_or_home

/-- A value `checkedValue` accepts is never a home, so no checked value names a frame slot. -/
theorem checkedValue_not_spanHome {m : Memory} {value result : Value}
    (checked : checkedValue m value = .ok result) : result.isHome = false := by
  obtain ⟨same, _⟩ := checkedValue_valid m value result checked
  subst same
  cases result <;> first | rfl | cases checked

#print axioms checkedValue_not_spanHome

/-- A formed managed pointer is a reference, never a home. -/
theorem formValue_not_spanHome {memory : Memory} {reference : ManagedReference} {result : Value}
    (formed : formValue memory reference = .ok result) : result.isHome = false := by
  unfold formValue at formed
  repeat' first
    | (cases formed <;> rfl)
    | split at formed
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at formed

#print axioms formValue_not_spanHome

/-- A formed object reference is an object, never a home. -/
theorem formObject_not_spanHome {memory : Memory} {reference : ManagedReference} {result : Value}
    (formed : formObject memory reference = .ok result) : result.isHome = false := by
  unfold formObject at formed
  repeat' first
    | (cases formed <;> rfl)
    | split at formed
    | simp only [Bind.bind, Except.bind] at formed

#print axioms formObject_not_spanHome

/-- A reference loaded from an object field is an object, never a home. -/
theorem loadSlot_not_spanHome {memory : Memory} {field : Reference} {result : Value}
    (loaded : loadSlot memory field = .ok result) : result.isHome = false := by
  unfold loadSlot at loaded
  simp only [Bind.bind, Except.bind] at loaded
  split at loaded
  · cases loaded
  · exact formObject_not_spanHome loaded

#print axioms loadSlot_not_spanHome

/-- A value array loaded from an object field is an array view, never a home. -/
theorem loadArraySlot_not_spanHome {memory : Memory} {field : Reference}
    {element : CIL.ArrayElement} {result : Value}
    (loaded : loadArraySlot memory field element = .ok result) : result.isHome = false := by
  unfold loadArraySlot arrayOfSlot at loaded
  repeat' first
    | (cases loaded <;> rfl)
    | split at loaded
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded

#print axioms loadArraySlot_not_spanHome

/-- A loaded holder contains a live view and no frame-local address. -/
theorem loadHolder_valid {memory : Memory} {home : Reference} {size : Nat} {field : SpanField}
    {result : Value} (loaded : loadHolder memory home size field = .ok result) :
    result.Valid memory ∧ result.isHome = false := by
  unfold loadHolder at loaded
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded
  repeat' first
    | solve
      | cases loaded
        exact ⟨loadSpanField_validate (checkedAt_ok (by assumption)), rfl⟩
    | cases loaded
    | split at loaded
#print axioms loadHolder_valid

/-- A loaded local is a value, never a home. -/
theorem loadLocal_not_spanHome {memory : Memory} {slot : LocalSlot} {result : Value}
    (loaded : loadLocal memory slot = .ok result) : result.isHome = false := by
  unfold loadLocal at loaded
  split at loaded <;> try simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded
  all_goals
    repeat' first
      | (cases loaded <;> rfl)
      | exact formValue_not_spanHome loaded
      | exact formObject_not_spanHome loaded
      | exact (loadHolder_valid loaded).2
      | split at loaded

#print axioms loadLocal_not_spanHome

/-- The view a home stands for, and every other value passed through, is never a home. -/
theorem spanView_not_spanHome {frame : Frame} {memory : Memory} {value result : Value}
    (viewed : spanView frame memory value = .ok result) : result.isHome = false := by
  cases value with
  | spanHome slot =>
    simp only [spanView] at viewed
    split at viewed
    · exact loadLocal_not_spanHome viewed
    · cases viewed
  | _ =>
    simp only [spanView, Pure.pure, Except.pure, Except.ok.injEq] at viewed
    subst viewed
    rfl

#print axioms spanView_not_spanHome

/-- A loaded argument is a checked value or a loaded local, never a home. -/
theorem loadArgument_not_spanHome {body : CIL.Method} {index : Nat} {args : List Value}
    {frame : Frame} {memory : Memory} {result : Value}
    (loaded : loadArgument body index args frame memory = .ok result) : result.isHome = false := by
  unfold loadArgument at loaded
  repeat' first
    | exact loadLocal_not_spanHome loaded
    | exact checkedValue_not_spanHome loaded
    | (cases loaded; done)
    | split at loaded
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded

#print axioms loadArgument_not_spanHome

/-- Every result of a successful `mapM` has a property each successful application gives. -/
theorem mapM_ok_forall {α β ε : Type} {apply : α → Except ε β} {property : β → Prop}
    (each : ∀ input output, apply input = .ok output → property output) :
    ∀ {inputs : List α} {outputs : List β}, inputs.mapM apply = .ok outputs →
      ∀ output ∈ outputs, property output
  | [], outputs, mapped => by
    cases mapped
    intro _ member
    cases member
  | input :: rest, outputs, mapped => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at mapped
    cases head : apply input with
    | error _ => simp [head] at mapped
    | ok produced =>
      cases tail : rest.mapM apply with
      | error _ => simp [head, tail] at mapped
      | ok others =>
        simp only [head, tail, Except.ok.injEq] at mapped
        subst mapped
        intro output member
        rcases List.mem_cons.mp member with same | inner
        · subst same
          exact each input _ head
        · exact mapM_ok_forall each tail output inner

#print axioms mapM_ok_forall

/-- Values `checkedValue` accepts one by one contain no home. -/
theorem checkedValues_not_spanHome {m : Memory} {values results : List Value}
    (checked : values.mapM (checkedValue m) = .ok results) :
    ∀ result ∈ results, result.isHome = false :=
  mapM_ok_forall (fun _ _ accepted => checkedValue_not_spanHome accepted) checked

#print axioms checkedValues_not_spanHome

theorem loadValue_scalar_valid (m : Memory) (r : ManagedReference) (width : Nat)
    {signed : Bool} (value : CIL.Value) (h : loadValue m r width signed = .ok value) :
    (Value.scalar value).Valid m := by
  unfold loadValue at h
  repeat' first
    | rfl
    | solve | exact loadSnapshot_numeric (by assumption)
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h

/-- Typed transfer reads produce numeric or snapshot values, never managed references. -/
theorem loadTransfer_numeric (memory : Memory) (reference : ManagedReference)
    (kind : CIL.TransferKind) (value : CIL.Value)
    (read : loadTransfer memory reference kind = .ok value) : numericValue value = true := by
  cases kind with
  | scalar width signed =>
    simp only [loadTransfer] at read
    split at read
    · exact loadValue_scalar_valid _ _ _ _ read
    · cases read
  | snapshot shape => exact loadSnapshot_numeric read
#print axioms loadTransfer_numeric

theorem add_result_valid (m : Memory) (r result : Reference) (size : Nat) (offset : BitVec 64)
    (h : add m r size offset = .ok result) : form m result = .ok result := by
  unfold add at h
  cases hf : form m r <;> simp only [hf, Bind.bind, Except.bind] at h
  · cases h
  · have same := form_returns_input _ _ _ h
    rw [← same] at h
    exact h

theorem checked_add_result_valid (m : Memory) (r result : Reference) (size : Nat)
    (offset : BitVec 64) (reference : ManagedReference) (width : Nat)
    (h : checkedAt reference width (add m r size offset) = .ok result) :
    form m result = .ok result := by
  cases ha : add m r size offset <;> simp only [ha, checkedAt, Except.mapError] at h
  · cases h
  · cases h
    exact add_result_valid _ _ _ _ _ ha

/-- The only memory changes made by an ordinary instruction. Successful
    primitive operations retain their checks, independently of input invariants. -/
inductive InstructionEffect : Memory → Memory → Prop where
  | unchanged (m) : InstructionEffect m m
  | write {m result r bytes alignment} (h : write m r bytes alignment = .ok result) :
      InstructionEffect m result
  | snapshot {m result r bytes alignment} (h : writeSnapshot m r bytes alignment = .ok result) :
      InstructionEffect m result
  | slot {m result field value} (h : storeSlot m field value = .ok result) :
      InstructionEffect m result
  | arraySlot {m result field view element}
      (h : storeArraySlot m field view element = .ok result) : InstructionEffect m result
  | spanField {m result field view} (h : storeSpanField m field view = .ok result) :
      InstructionEffect m result

theorem InstructionEffect.wellFormed {m result : Memory} (effect : InstructionEffect m result)
    (hm : m.WellFormed) : result.WellFormed := by
  cases effect with
  | unchanged => exact hm
  | write h => exact write_preserves_wellFormed _ _ _ _ _ hm h
  | snapshot h => exact writeSnapshot_preserves_wellFormed _ _ _ _ _ hm h
  | slot h => exact storeSlot_preserves_wellFormed hm h
  | arraySlot h => exact storeArraySlot_preserves_wellFormed hm h
  | spanField h => exact storeSpanField_wellFormed hm h

theorem InstructionEffect.allocations {m result : Memory} (effect : InstructionEffect m result) :
    AllocationExtension m result := by
  cases effect with
  | unchanged => exact .refl _
  | write h => exact write_extends_allocations _ _ _ _ _ h
  | snapshot h => exact writeSnapshot_extends_allocations _ _ _ _ _ h
  | slot h =>
    obtain ⟨-, -, rfl⟩ := storeSlot_ok h
    exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | arraySlot h =>
    obtain ⟨-, -, -, rfl⟩ := storeArraySlot_ok h
    exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | spanField h => exact storeSpanField_extension h

theorem storeValue_effect (m result : Memory) (reference : ManagedReference) (value : CIL.Value)
    (h : storeValue m reference value = .ok result) : InstructionEffect m result := by
  unfold storeValue at h
  repeat' first
    | solve | exact .write (checkedAt_ok (by assumption))
    | solve | exact .snapshot (checkedAt_ok (by assumption))
    | cases h
    | split at h
    | simp only [Bind.bind, Except.bind] at h

/-- A typed transfer changes memory by one checked write. -/
theorem storeTransfer_effect (memory result : Memory) (reference : ManagedReference)
    (kind : CIL.TransferKind) (value : CIL.Value)
    (stored : storeTransfer memory reference kind value = .ok result) :
    InstructionEffect memory result := by
  unfold storeTransfer at stored
  repeat' first
    | solve | exact .write (checkedAt_ok (by assumption))
    | solve | exact .snapshot (checkedAt_ok (by assumption))
    | cases stored
    | split at stored
    | simp only [Bind.bind, Except.bind] at stored
#print axioms storeTransfer_effect

/-- Memory effects and output validity share the same instruction case analysis.
    Validity remains conditional, so effect clients need no input invariant. -/
structure InstructionContract (m result : Memory) (stack values : List Value) : Prop where
  effect : InstructionEffect m result
  values : m.WellFormed → ValuesValid m stack → ValuesValid result values

/-- A span fill either leaves an empty view unchanged or performs one checked write. -/
theorem spanFill_effect (view : SpanView) (memory result : Memory) (element : List (BitVec 8))
    (filled : view.fill memory element = .ok result) : InstructionEffect memory result := by
  unfold SpanView.fill SpanView.fillWith at filled
  repeat' first
    | exact .write filled
    | solve | cases filled; exact .unchanged _
    | cases filled
    | split at filled
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at filled
#print axioms spanFill_effect

/-- Snapshot filling is one checked snapshot write, or leaves an empty view unchanged. -/
theorem spanFillSnapshot_effect (view : SpanView) (memory result : Memory)
    (element : List (BitVec 8 × Bool))
    (filled : view.fillSnapshot memory element = .ok result) : InstructionEffect memory result := by
  unfold SpanView.fillSnapshot SpanView.fillWith at filled
  repeat' first
    | exact .snapshot filled
    | solve | cases filled; exact .unchanged _
    | cases filled
    | split at filled
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at filled
#print axioms spanFillSnapshot_effect

/-- An instruction whose outputs are valid whenever its inputs are valid afterwards meets its
    contract, since its effect keeps the inputs valid. -/
theorem InstructionContract.of_effect {m result : Memory} {stack values : List Value}
    (effect : InstructionEffect m result)
    (preserve : ValuesValid result stack → ValuesValid result values) :
    InstructionContract m result stack values :=
  ⟨effect, fun hm valid => preserve (valid.preserve hm effect.allocations)⟩

/-- Validation establishes the invariant for a span value pushed by a constructor. -/
theorem checkedSpan_valid (view : SpanView) (memory : Memory) (width : Nat) (done : Unit)
    (formed : checkedAt view.reference width (view.validate memory) = .ok done) :
    (Value.bufferSpan view).Valid memory := by
  cases done
  exact checkedAt_ok formed

/-- Removing write permission does not change a span's checked extent. -/
theorem checkedReadOnlySpan_valid (view : SpanView) (memory : Memory) (width : Nat) (done : Unit)
    (formed : checkedAt view.reference width (view.validate memory) = .ok done) :
    (Value.bufferSpan view.asReadOnly).Valid memory := by
  cases done
  change view.validate memory = .ok ()
  exact checkedAt_ok formed

/-- A sliced value carries the extent checked by slicing. -/
theorem checkedSpanSlice_valid (view result : SpanView) (memory : Memory) (start length : Nat)
    (sliced : checkedAt view.reference 0 (view.slice memory start length) = .ok result) :
    (Value.bufferSpan result).Valid memory :=
  view.slice_valid result memory start length (checkedAt_ok sliced)

/-- Both writable and readonly element references are live checked addresses. -/
theorem checkedSpanElement_valid (view : SpanView) (memory : Memory) (width index : Nat)
    (reference : Reference)
    (found : checkedAt view.reference width (view.element memory index) = .ok reference) :
    (if view.writable then Value.reference (.address reference)
      else .readOnlyReference (.address reference)).Valid memory := by
  have valid := view.element_formed memory index reference (checkedAt_ok found)
  split <;> exact valid

#print axioms checkedSpan_valid
#print axioms checkedReadOnlySpan_valid
#print axioms checkedSpanSlice_valid
#print axioms checkedSpanElement_valid

/-- Reordering integer bytes always produces a defined scalar value. -/
theorem endianValue_numeric (width : Nat) (signed bigEndian : Bool) (input output : CIL.Value)
    (ordered : endianValue width signed bigEndian input = .ok output) :
    numericValue output = true := by
  unfold endianValue at ordered
  repeat' first
    | solve | cases ordered; rfl
    | cases ordered
    | split at ordered
    | simp only [Pure.pure, Except.pure] at ordered
#print axioms endianValue_numeric

/-- Checked array addresses retain a live allocation-relative reference. -/
theorem checkedArrayElement_valid (view : ArrayView) (memory : Memory) (index width : Nat)
    (reference : Reference) (found : arrayElement memory view index width = .ok reference) :
    (Value.reference (.address reference)).Valid memory := by
  unfold arrayElement at found
  repeat' first
    | solve | exact view.element_formed memory index reference (checkedAt_ok found)
    | cases found
    | split at found
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at found

#print axioms checkedArrayElement_valid

/-- A readonly array address retains validity without gaining write permission through the view. -/
theorem checkedArrayAddress_valid (view : ArrayView) (memory : Memory) (index width : Nat)
    (writable : Bool)
    (reference : Reference) (found : arrayElement memory view index width = .ok reference) :
    (if writable then Value.reference (.address reference)
      else .readOnlyReference (.address reference)).Valid memory := by
  cases writable <;> exact checkedArrayElement_valid view memory index width reference found

#print axioms checkedArrayAddress_valid

set_option hygiene false in
/-- Closes one success case of the instruction case analysis with `InstructionContract.of_effect`:
    picks the effect from the hypotheses, then rebuilds the output stack from retained inputs
    and validity lemmas for each pushed value. Used only by the instruction contract proofs. -/
macro "instruction_contract_close" : tactic => `(tactic| (
  refine InstructionContract.of_effect ?_ ?_
  · first
    | exact .unchanged _
    | exact .write (checkedAt_ok (by assumption))
    | exact .snapshot (checkedAt_ok (by assumption))
    | exact .slot (by assumption)
    | exact .arraySlot (by assumption)
    | apply storeValue_effect; assumption
    | exact spanFill_effect _ _ _ _ (checkedAt_ok (by assumption))
    | exact spanFillSnapshot_effect _ _ _ _ (checkedAt_ok (by assumption))
    | apply storeTransfer_effect; assumption
  · intro retained
    repeat' first
      | exact retained
      | exact retained.head
      | exact retained.tail
      | exact retained.tail.tail
      | exact retained.tail.tail.tail
      | solve |
          apply ValuesValid.cons
          · first
            | rfl
            | exact True.intro
            | exact bitcastValue_numeric (by assumption)
            | exact loadSnapshot_numeric (by assumption)
            | exact numericValue_snapshotSlice (by assumption)
            | exact loadTransfer_numeric _ _ _ _ (by assumption)
            | exact endianValue_numeric _ _ _ _ _ (by assumption)
            | exact retained.head
            | apply loadValue_scalar_valid; assumption
            | apply formValue_result_valid; assumption
            | apply formValue_readOnly_valid; assumption
            | apply loadSlot_valid; assumption
            | apply loadArraySlot_valid; assumption
            | split <;> first
                | apply formValue_result_valid; assumption
                | apply formValue_readOnly_valid; assumption
            | apply checked_add_result_valid; assumption
            | apply checkedSpan_valid; assumption
            | apply checkedReadOnlySpan_valid; assumption
            | apply checkedSpanSlice_valid; assumption
            | apply checkedSpanElement_valid; assumption
            | apply checkedArrayElement_valid; assumption
            | apply checkedArrayAddress_valid; assumption
          · first
            | exact retained
            | exact retained.tail
            | exact retained.tail.tail
            | exact retained.tail.tail.tail))

/-- Copying only changes checked destination bytes and returns a scalar flag or no value. -/
theorem spanCopyInstruction_contract (width : Nat) (tryCopy : Bool) (stack values : List Value)
    (memory result : Memory)
    (copied : spanCopyInstruction width tryCopy stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  cases tryCopy <;> unfold spanCopyInstruction at copied
  all_goals simp only [Bool.false_eq_true, Bool.true_eq, ite_true, ite_false,
    writeIndexed_eq, Bind.bind, Except.bind, Pure.pure, Except.pure] at copied
  all_goals repeat' first
    | solve | cases copied; instruction_contract_close
    | cases copied
    | split at copied
#print axioms spanCopyInstruction_contract

/-- Comparing views changes no memory and pushes only a scalar flag. -/
theorem spanEqualInstruction_contract (width : Nat) (stack values : List Value)
    (memory result : Memory)
    (compared : spanEqualInstruction width stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold spanEqualInstruction at compared
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at compared
  repeat' first
    | solve | cases compared; instruction_contract_close
    | cases compared
    | split at compared
#print axioms spanEqualInstruction_contract

/-- Fill and clear preserve the checked write effect and retain only valid stack values. -/
theorem spanFillInstruction_contract (width : Nat) (clear : Bool) (stack values : List Value)
    (memory result : Memory)
    (filled : spanFillInstruction width clear stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold spanFillInstruction at filled
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at filled
  repeat' first
    | solve | cases filled; instruction_contract_close
    | cases filled
    | split at filled
#print axioms spanFillInstruction_contract

/-- A span search preserves memory and pushes an initialized index. -/
theorem spanIndexOfAnyExceptInstruction_contract (width : Nat) (stack values : List Value)
    (memory result : Memory)
    (searched : spanIndexOfAnyExceptInstruction width stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold spanIndexOfAnyExceptInstruction at searched
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at searched
  repeat' first
    | solve | cases searched; instruction_contract_close
    | cases searched
    | split at searched
#print axioms spanIndexOfAnyExceptInstruction_contract

/-- Reversing changes only checked bytes of the span and pushes no value. -/
theorem spanReverseInstruction_contract (stack values : List Value) (memory result : Memory)
    (reversed : spanReverseInstruction stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold spanReverseInstruction at reversed
  simp only [writeIndexed_eq, Bind.bind, Except.bind, Pure.pure, Except.pure] at reversed
  repeat' first
    | solve | cases reversed; instruction_contract_close
    | cases reversed
    | split at reversed
#print axioms spanReverseInstruction_contract

/-- Array filling inherits the checked span write and retained-stack contract. -/
theorem arrayFillInstruction_contract (element : CIL.ArrayElement) (counted : Bool)
    (stack values : List Value)
    (memory result : Memory)
    (filled : arrayFillInstruction element counted stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold arrayFillInstruction at filled
  split at filled <;>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at filled
  all_goals repeat' first
    | cases filled
    | solve
      | have contract := spanFillInstruction_contract _ _ _ _ _ _ filled
        refine ⟨contract.effect, fun formed valid => contract.values formed ?_⟩
        simp only [ValuesValid, List.mem_cons, forall_eq_or_imp, Value.Valid,
          ArrayView.validate] at valid ⊢
        first
        | exact valid
        | exact ⟨valid.2.2.1, checkedSpanSlice_valid _ _ _ _ _ (by assumption), valid.2.2.2.2⟩
    | split at filled
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at filled
#print axioms arrayFillInstruction_contract

/-- A displaced reference is valid with either write capability. -/
theorem displaceReference_valid {memory : Memory} {reference result : ManagedReference}
    {size : Nat} {displacement : Int}
    (success : displaceReference memory reference size displacement = .ok result) :
    (Value.reference result).Valid memory ∧ (Value.readOnlyReference result).Valid memory := by
  simp only [displaceReference, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  repeat' first
    | split at success
    | solve | cases success
    | solve |
        cases success
        constructor <;> apply checked_add_result_valid <;> assumption
#print axioms displaceReference_valid

/-- Checked reference addition preserves memory and returns only a valid reference. -/
theorem referenceAddInstruction_contract (size : Nat) (signed : Bool)
    (stack values : List Value) (memory result : Memory)
    (executed : referenceAddInstruction size signed stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold referenceAddInstruction at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve
      | cases executed
        exact InstructionContract.of_effect (.unchanged _) fun retained =>
          ValuesValid.cons (displaceReference_valid (by assumption)).1 retained.tail.tail
      | cases executed
        exact InstructionContract.of_effect (.unchanged _) fun retained =>
          ValuesValid.cons (displaceReference_valid (by assumption)).2 retained.tail.tail
    | cases executed
    | split at executed
#print axioms referenceAddInstruction_contract

/-- Wide multiplication and out-reference division preserve checked effects and stack validity. -/
theorem wideArithmeticInstruction_contract (operation : CIL.MemoryOp)
    (stack values : List Value) (memory result : Memory)
    (executed : wideArithmeticInstruction operation stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold wideArithmeticInstruction at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms wideArithmeticInstruction_contract

/-- The length a method table answers is a well-formed native integer. -/
theorem methodTableLength_numeric {table : CIL.MethodTable} {length : CIL.Value}
    (counted : methodTableLength table = .ok length) : numericValue length = true := by
  unfold methodTableLength at counted
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at counted
  repeat' first
    | (cases counted <;> rfl)
    | split at counted
#print axioms methodTableLength_numeric

set_option maxHeartbeats 800000 in
/-- Array lengths, element loads and stores, and the two reads of a handler table preserve
    checked effects and stack validity. -/
theorem elementInstruction_contract (op : CIL.Instruction)
    (stack values : List Value) (memory result : Memory)
    (executed : elementInstruction op stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold elementInstruction at executed
  split at executed <;> try simp only [arrayLoad, arrayStore, Bind.bind, Except.bind, Pure.pure,
    Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | solve
      | cases executed
        exact InstructionContract.of_effect (.unchanged _) (fun retained =>
          ValuesValid.cons (methodTableLength_numeric (by assumption)) retained.tail)
    | cases executed
    | split at executed
#print axioms elementInstruction_contract

/-- Class instance field loads preserve checked effects and stack validity. -/
theorem classFieldLoad_contract (owner : CIL.Extraction.TypeExpr) (offset : Nat)
    (slot : CIL.ClassSlot) (stack values : List Value) (memory result : Memory)
    (executed : classFieldLoad owner offset slot stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold classFieldLoad at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms classFieldLoad_contract

/-- Class instance field stores preserve checked effects and stack validity. -/
theorem classFieldStore_contract (owner : CIL.Extraction.TypeExpr) (offset : Nat)
    (slot : CIL.ClassSlot) (stack values : List Value) (memory result : Memory)
    (executed : classFieldStore owner offset slot stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold classFieldStore at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms classFieldStore_contract

/-- A string literal leaves memory unchanged and pushes a formed object reference. -/
theorem stringLiteralInstruction_contract (text : String)
    (stack values : List Value) (memory result : Memory)
    (executed : stringLiteralInstruction text stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold stringLiteralInstruction literalObject at executed
  cases bound : memory.literals.lookup text with
  | none => simp only [bound, Bind.bind, Except.bind] at executed; cases executed
  | some reference =>
    cases formed : formObject memory (.address reference) with
    | error fault => simp only [bound, formed, Bind.bind, Except.bind] at executed; cases executed
    | ok value =>
      simp only [bound, formed, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at executed
      obtain ⟨rfl, rfl⟩ := executed
      exact InstructionContract.of_effect (.unchanged _)
        (fun retained => ValuesValid.cons (formObject_result_valid formed) retained)
#print axioms stringLiteralInstruction_contract

/-- A null guard leaves memory unchanged and pops its argument and parameter name. -/
theorem throwIfNullInstruction_contract (stack values : List Value) (memory result : Memory)
    (executed : throwIfNullInstruction stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold throwIfNullInstruction at executed
  split at executed
  all_goals cases executed
  exact InstructionContract.of_effect (.unchanged _) (fun retained => retained.tail.tail)
#print axioms throwIfNullInstruction_contract

/-- A zero guard leaves memory unchanged and pops its value and parameter name. -/
theorem zeroGuardInstruction_contract (guard : ZeroGuard) (width : Nat) (signed : Bool)
    (stack values : List Value) (memory result : Memory)
    (executed : zeroGuardInstruction guard width signed stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold zeroGuardInstruction at executed
  repeat' split at executed
  all_goals cases executed
  exact InstructionContract.of_effect (.unchanged _) (fun retained => retained.tail.tail)
#print axioms zeroGuardInstruction_contract

/-- A comparison guard leaves memory unchanged and pops its operands and parameter name. -/
theorem comparisonGuardInstruction_contract (guard : ComparisonGuard) (width : Nat)
    (signed : Bool) (stack values : List Value) (memory result : Memory)
    (executed :
      comparisonGuardInstruction guard width signed stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold comparisonGuardInstruction at executed
  repeat' split at executed
  all_goals cases executed
  exact InstructionContract.of_effect (.unchanged _) (fun retained => retained.tail.tail.tail)
#print axioms comparisonGuardInstruction_contract

/-- A primitive comparison leaves memory unchanged and replaces its operands with a scalar. -/
theorem primitiveCompareInstruction_contract (width : Nat) (signed : Bool)
    (stack values : List Value) (memory result : Memory)
    (executed : primitiveCompareInstruction width signed stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold primitiveCompareInstruction at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms primitiveCompareInstruction_contract

/-- The value field of a `Nullable<T>` is a valid scalar. -/
theorem nullableField_valid (width : Nat) (signed : Bool) (memory : Memory)
    (receiver : ManagedReference) (value : CIL.Value)
    (read : nullableField width signed memory receiver = .ok value) :
    (Value.scalar value).Valid memory := by
  unfold nullableField at read
  simp only [Bind.bind, Except.bind] at read
  split at read
  · cases read
  · exact loadValue_scalar_valid _ _ _ _ read
#print axioms nullableField_valid

/-- The fallback of `GetValueOrDefault(T)` is a valid scalar. -/
theorem nullableNumber_valid (width : Nat) (number : Int) (memory : Memory) :
    (Value.scalar (nullableNumber width number)).Valid memory := by
  unfold nullableNumber
  split <;> rfl
#print axioms nullableNumber_valid

/-- A `Nullable<T>` member reads its receiver, or performs one checked snapshot write when it
    constructs in place. -/
theorem nullableInstruction_contract (operation : CIL.NullableOperation) (width : Nat)
    (signed : Bool) (stack values : List Value) (memory result : Memory)
    (executed : nullableInstruction operation width signed stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold nullableInstruction at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | solve
      | (cases executed
         refine InstructionContract.of_effect (.unchanged _) ?_
         intro retained
         first
           | exact ValuesValid.cons (nullableField_valid _ _ _ _ _ ‹_›) retained.tail
           | exact ValuesValid.cons (nullableField_valid _ _ _ _ _ ‹_›) retained.tail.tail
           | exact ValuesValid.cons (nullableNumber_valid _ _ _) retained.tail.tail)
    | cases executed
    | split at executed
#print axioms nullableInstruction_contract

set_option maxHeartbeats 800000 in
/-- The remaining memory operations preserve their checked effects and stack validity. -/
theorem otherMemoryInstruction_contract (operation : CIL.MemoryOp)
    (stack values : List Value) (memory result : Memory)
    (executed : otherMemoryInstruction operation stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold otherMemoryInstruction at executed
  simp only [copyBlockBytes, initBlockBytes, reinterpretSpan, Bind.bind, Except.bind, Pure.pure,
    Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms otherMemoryInstruction_contract

/-- View observations preserve memory and return only valid references or scalar flags. -/
theorem viewObservationInstruction_contract (observation : CIL.ViewObservation)
    (stack values : List Value) (memory result : Memory)
    (observed : viewObservationInstruction observation stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold viewObservationInstruction at observed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at observed
  repeat' first
    | solve | cases observed; instruction_contract_close
    | cases observed
    | split at observed
#print axioms viewObservationInstruction_contract

/-- Endian transfers preserve checked writes and return initialized integer values. -/
theorem binaryTransferInstruction_contract (width : Nat) (signed bigEndian read trying : Bool)
    (stack values : List Value) (memory result : Memory)
    (transferred : binaryTransferInstruction width signed bigEndian read trying stack memory =
      .ok (result, values)) : InstructionContract memory result stack values := by
  unfold binaryTransferInstruction at transferred
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at transferred
  repeat' first
    | solve | cases transferred; instruction_contract_close
    | cases transferred
    | split at transferred
#print axioms binaryTransferInstruction_contract

/-- Single-reference construction preserves memory and validates the resulting view. -/
theorem singleSpanInstruction_contract (width : Nat) (writable : Bool)
    (stack values : List Value) (memory result : Memory)
    (constructed : singleSpanInstruction width writable stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold singleSpanInstruction at constructed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at constructed
  repeat' first
    | solve | cases constructed; instruction_contract_close
    | cases constructed
    | split at constructed
#print axioms singleSpanInstruction_contract

/-- Typed array transfers preserve checked effects and the validity of remaining stack values. -/
theorem arrayTransferInstruction_contract (element : CIL.ArrayElement) (store : Bool)
    (stack values : List Value) (memory result : Memory)
    (transferred : arrayTransferInstruction element store stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold arrayTransferInstruction at transferred
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at transferred
  repeat' first
    | solve | cases transferred; instruction_contract_close
    | cases transferred
    | split at transferred
#print axioms arrayTransferInstruction_contract

set_option maxHeartbeats 800000 in
/-- Typed element loads and stores, and the typed read of a handler table, preserve checked
    effects and stack validity. -/
theorem typedElementInstruction_contract (shape : CIL.ElementShape) (store : Bool)
    (stack values : List Value) (memory result : Memory)
    (executed : typedElementInstruction shape store stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold typedElementInstruction at executed
  split at executed
  any_goals split at executed
  any_goals exact arrayTransferInstruction_contract _ _ _ _ _ _ executed
  all_goals try simp only [arrayLoad, arrayStore, Bind.bind, Except.bind, Pure.pure,
    Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms typedElementInstruction_contract

/-- An element address writes nothing and returns only a valid reference. -/
theorem elementAddressInstruction_contract (shape : CIL.ElementShape) (readOnly : Bool)
    (stack values : List Value) (memory result : Memory)
    (executed : elementAddressInstruction shape readOnly stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold elementAddressInstruction at executed
  split at executed
  all_goals try unfold arrayAddress at executed
  all_goals try simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms elementAddressInstruction_contract

/-- Aligned transfers preserve the existing typed write effect and return only valid scalars. -/
theorem pointerTransferInstruction_contract (kind : CIL.TransferKind) (alignment : Nat)
    (store : Bool) (stack values : List Value) (memory result : Memory)
    (transferred : pointerTransferInstruction kind alignment store stack memory =
      .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold pointerTransferInstruction at transferred
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at transferred
  repeat' first
    | solve | cases transferred; instruction_contract_close
    | cases transferred
    | split at transferred
#print axioms pointerTransferInstruction_contract

/-- Unsafe vector transfers preserve memory well-formedness and return only valid scalars. -/
theorem vectorUnsafeInstruction_contract (width : CIL.UnsafeVectorWidth) (elementSize : Nat)
    (store offset : Bool) (stack values : List Value)
    (memory result : Memory)
    (transferred : vectorUnsafeInstruction width elementSize store offset stack memory =
      .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold vectorUnsafeInstruction displaceReference at transferred
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at transferred
  repeat' first
    | solve | cases transferred; instruction_contract_close
    | cases transferred
    | split at transferred
#print axioms vectorUnsafeInstruction_contract

/-- `Vector128.LoadUnsafe(ref source)` is the checked `load128`. -/
theorem vector128Load_eq_load128 (elementSize : Nat) (reference : ManagedReference)
    (rest : List Value) (memory : Memory) :
    memoryInstruction (.vectorUnsafe .vector128 elementSize false false)
      (.reference reference :: rest) memory =
      memoryInstruction .load128 (.reference reference :: rest) memory := by
  simp [memoryInstruction, vectorUnsafeInstruction, CIL.UnsafeVectorWidth.bytes,
    otherMemoryInstruction, unspecifiedOperands, CIL.MemoryOp.argumentCount, Value.hasUnspecified]
#print axioms vector128Load_eq_load128

/-- An element offset uses `Unsafe.Add<T>` before the checked 128-bit load. -/
theorem vector128LoadAt_eq_add_load128 (elementSize : Nat) (offset : CIL.W64)
    (reference : ManagedReference) (rest : List Value) (memory : Memory) :
    memoryInstruction (.vectorUnsafe .vector128 elementSize false true)
      (.scalar (.i64 offset) :: .reference reference :: rest) memory =
    (memoryInstruction (.add elementSize false)
      (.scalar (.i64 offset) :: .reference reference :: rest) memory).bind fun (added, stack) =>
      memoryInstruction .load128 stack added := by
  rcases located : referenceAt reference with _ | address
  · simp [memoryInstruction, vectorUnsafeInstruction, referenceAddInstruction,
      displaceReference, unspecifiedOperands, CIL.MemoryOp.argumentCount, CIL.offsetValue,
      Value.hasUnspecified, CIL.Value.hasUnspecified, located, Bind.bind, Except.bind]
  · rcases moved : checkedAt reference 0 (add memory address elementSize offset)
      with _ | target <;>
    simp [memoryInstruction, vectorUnsafeInstruction, CIL.UnsafeVectorWidth.bytes,
      referenceAddInstruction, otherMemoryInstruction, displaceReference, unspecifiedOperands,
      CIL.MemoryOp.argumentCount,
      CIL.offsetValue, Value.hasUnspecified, CIL.Value.hasUnspecified, located, moved, Bind.bind,
      Except.bind, Pure.pure, Except.pure]
#print axioms vector128LoadAt_eq_add_load128

/-- A readonly source loads through the same checked `load128`. -/
theorem vector128Load_readOnly_eq_load128 (elementSize : Nat) (reference : ManagedReference)
    (rest : List Value) (memory : Memory) :
    memoryInstruction (.vectorUnsafe .vector128 elementSize false false)
      (.readOnlyReference reference :: rest) memory =
      memoryInstruction .load128 (.readOnlyReference reference :: rest) memory := by
  simp [memoryInstruction, vectorUnsafeInstruction, CIL.UnsafeVectorWidth.bytes,
    otherMemoryInstruction, unspecifiedOperands, CIL.MemoryOp.argumentCount, Value.hasUnspecified]
#print axioms vector128Load_readOnly_eq_load128

/-- A readonly source keeps its restriction through `Unsafe.Add<T>` before the 128-bit load. -/
theorem vector128LoadAt_readOnly_eq_add_load128 (elementSize : Nat) (offset : CIL.W64)
    (reference : ManagedReference) (rest : List Value) (memory : Memory) :
    memoryInstruction (.vectorUnsafe .vector128 elementSize false true)
      (.scalar (.i64 offset) :: .readOnlyReference reference :: rest) memory =
    (memoryInstruction (.add elementSize false)
      (.scalar (.i64 offset) :: .readOnlyReference reference :: rest) memory).bind
      fun (added, stack) => memoryInstruction .load128 stack added := by
  rcases located : referenceAt reference with _ | address
  · simp [memoryInstruction, vectorUnsafeInstruction, referenceAddInstruction,
      displaceReference, unspecifiedOperands, CIL.MemoryOp.argumentCount, CIL.offsetValue,
      Value.hasUnspecified, CIL.Value.hasUnspecified, located, Bind.bind, Except.bind]
  · rcases moved : checkedAt reference 0 (add memory address elementSize offset)
      with _ | target <;>
    simp [memoryInstruction, vectorUnsafeInstruction, CIL.UnsafeVectorWidth.bytes,
      referenceAddInstruction, otherMemoryInstruction, displaceReference, unspecifiedOperands,
      CIL.MemoryOp.argumentCount,
      CIL.offsetValue, Value.hasUnspecified, CIL.Value.hasUnspecified, located, moved, Bind.bind,
      Except.bind, Pure.pure, Except.pure]
#print axioms vector128LoadAt_readOnly_eq_add_load128

/-- The checked store takes the vector above the reference on the stack. -/
theorem vector128Store_eq_store128 (elementSize : Nat) (bits : BitVec 128)
    (reference : ManagedReference) (rest : List Value) (memory : Memory) :
    memoryInstruction (.vectorUnsafe .vector128 elementSize true false)
      (.reference reference :: .scalar (.v128 bits) :: rest) memory =
      memoryInstruction .store128 (.scalar (.v128 bits) :: .reference reference :: rest)
        memory := by
  simp [memoryInstruction, vectorUnsafeInstruction, otherMemoryInstruction, unspecifiedOperands,
      CIL.MemoryOp.argumentCount, Value.hasUnspecified,
    CIL.Value.hasUnspecified]
#print axioms vector128Store_eq_store128

/-- An element offset uses `Unsafe.Add<T>` before the checked 128-bit store. -/
theorem vector128StoreAt_eq_add_store128 (elementSize : Nat) (offset : CIL.W64) (bits : BitVec 128)
    (reference : ManagedReference) (rest : List Value) (memory : Memory) :
    memoryInstruction (.vectorUnsafe .vector128 elementSize true true)
      (.scalar (.i64 offset) :: .reference reference :: .scalar (.v128 bits) :: rest) memory =
    (memoryInstruction (.add elementSize false)
      (.scalar (.i64 offset) :: .reference reference :: rest) memory).bind fun (added, stack) =>
      match stack with
        | .reference moved :: rest =>
          memoryInstruction .store128 (.scalar (.v128 bits) :: .reference moved :: rest) added
        | _ => .error .invalidState := by
  rcases located : referenceAt reference with _ | address
  · simp [memoryInstruction, vectorUnsafeInstruction, referenceAddInstruction,
      displaceReference, unspecifiedOperands, CIL.MemoryOp.argumentCount, CIL.offsetValue,
      Value.hasUnspecified, CIL.Value.hasUnspecified, located, Bind.bind, Except.bind]
  · rcases moved : checkedAt reference 0 (add memory address elementSize offset)
      with _ | target <;>
    simp [memoryInstruction, vectorUnsafeInstruction, referenceAddInstruction,
      otherMemoryInstruction, displaceReference, unspecifiedOperands, CIL.MemoryOp.argumentCount,
      CIL.offsetValue, Value.hasUnspecified, CIL.Value.hasUnspecified, located, moved, Bind.bind,
      Except.bind, Pure.pure, Except.pure]
#print axioms vector128StoreAt_eq_add_store128

/-- `Vector256.LoadUnsafe(ref source)` is the checked `load256`. -/
theorem vector256Load_eq_load256 (elementSize : Nat) (reference : ManagedReference)
    (rest : List Value) (memory : Memory) :
    memoryInstruction (.vectorUnsafe .vector256 elementSize false false)
      (.reference reference :: rest) memory =
      memoryInstruction .load256 (.reference reference :: rest) memory := by
  simp [memoryInstruction, vectorUnsafeInstruction, CIL.UnsafeVectorWidth.bytes,
    otherMemoryInstruction, unspecifiedOperands, CIL.MemoryOp.argumentCount, Value.hasUnspecified]
#print axioms vector256Load_eq_load256

/-- An element offset uses `Unsafe.Add<T>` before the checked 256-bit load. -/
theorem vector256LoadAt_eq_add_load256 (elementSize : Nat) (offset : CIL.W64)
    (reference : ManagedReference) (rest : List Value) (memory : Memory) :
    memoryInstruction (.vectorUnsafe .vector256 elementSize false true)
      (.scalar (.i64 offset) :: .reference reference :: rest) memory =
    (memoryInstruction (.add elementSize false)
      (.scalar (.i64 offset) :: .reference reference :: rest) memory).bind fun (added, stack) =>
      memoryInstruction .load256 stack added := by
  rcases located : referenceAt reference with _ | address
  · simp [memoryInstruction, vectorUnsafeInstruction, referenceAddInstruction,
      displaceReference, unspecifiedOperands, CIL.MemoryOp.argumentCount, CIL.offsetValue,
      Value.hasUnspecified, CIL.Value.hasUnspecified, located, Bind.bind, Except.bind]
  · rcases moved : checkedAt reference 0 (add memory address elementSize offset)
      with _ | target <;>
    simp [memoryInstruction, vectorUnsafeInstruction, CIL.UnsafeVectorWidth.bytes,
      referenceAddInstruction, otherMemoryInstruction, displaceReference, unspecifiedOperands,
      CIL.MemoryOp.argumentCount,
      CIL.offsetValue, Value.hasUnspecified, CIL.Value.hasUnspecified, located, moved, Bind.bind,
      Except.bind, Pure.pure, Except.pure]
#print axioms vector256LoadAt_eq_add_load256

/-- A readonly source loads through the same checked `load256`. -/
theorem vector256Load_readOnly_eq_load256 (elementSize : Nat) (reference : ManagedReference)
    (rest : List Value) (memory : Memory) :
    memoryInstruction (.vectorUnsafe .vector256 elementSize false false)
      (.readOnlyReference reference :: rest) memory =
      memoryInstruction .load256 (.readOnlyReference reference :: rest) memory := by
  simp [memoryInstruction, vectorUnsafeInstruction, CIL.UnsafeVectorWidth.bytes,
    otherMemoryInstruction, unspecifiedOperands, CIL.MemoryOp.argumentCount, Value.hasUnspecified]
#print axioms vector256Load_readOnly_eq_load256

/-- A readonly source keeps its restriction through `Unsafe.Add<T>` before the 256-bit load. -/
theorem vector256LoadAt_readOnly_eq_add_load256 (elementSize : Nat) (offset : CIL.W64)
    (reference : ManagedReference) (rest : List Value) (memory : Memory) :
    memoryInstruction (.vectorUnsafe .vector256 elementSize false true)
      (.scalar (.i64 offset) :: .readOnlyReference reference :: rest) memory =
    (memoryInstruction (.add elementSize false)
      (.scalar (.i64 offset) :: .readOnlyReference reference :: rest) memory).bind
      fun (added, stack) => memoryInstruction .load256 stack added := by
  rcases located : referenceAt reference with _ | address
  · simp [memoryInstruction, vectorUnsafeInstruction, referenceAddInstruction,
      displaceReference, unspecifiedOperands, CIL.MemoryOp.argumentCount, CIL.offsetValue,
      Value.hasUnspecified, CIL.Value.hasUnspecified, located, Bind.bind, Except.bind]
  · rcases moved : checkedAt reference 0 (add memory address elementSize offset)
      with _ | target <;>
    simp [memoryInstruction, vectorUnsafeInstruction, CIL.UnsafeVectorWidth.bytes,
      referenceAddInstruction, otherMemoryInstruction, displaceReference, unspecifiedOperands,
      CIL.MemoryOp.argumentCount,
      CIL.offsetValue, Value.hasUnspecified, CIL.Value.hasUnspecified, located, moved, Bind.bind,
      Except.bind, Pure.pure, Except.pure]
#print axioms vector256LoadAt_readOnly_eq_add_load256

/-- The checked store takes the vector above the reference on the stack. -/
theorem vector256Store_eq_store256 (elementSize : Nat) (bits : BitVec 256)
    (reference : ManagedReference) (rest : List Value) (memory : Memory) :
    memoryInstruction (.vectorUnsafe .vector256 elementSize true false)
      (.reference reference :: .scalar (.v256 bits) :: rest) memory =
      memoryInstruction .store256 (.scalar (.v256 bits) :: .reference reference :: rest)
        memory := by
  simp [memoryInstruction, vectorUnsafeInstruction, otherMemoryInstruction, unspecifiedOperands,
      CIL.MemoryOp.argumentCount, Value.hasUnspecified,
    CIL.Value.hasUnspecified]
#print axioms vector256Store_eq_store256

/-- An element offset uses `Unsafe.Add<T>` before the checked 256-bit store. -/
theorem vector256StoreAt_eq_add_store256 (elementSize : Nat) (offset : CIL.W64) (bits : BitVec 256)
    (reference : ManagedReference) (rest : List Value) (memory : Memory) :
    memoryInstruction (.vectorUnsafe .vector256 elementSize true true)
      (.scalar (.i64 offset) :: .reference reference :: .scalar (.v256 bits) :: rest) memory =
    (memoryInstruction (.add elementSize false)
      (.scalar (.i64 offset) :: .reference reference :: rest) memory).bind fun (added, stack) =>
      match stack with
        | .reference moved :: rest =>
          memoryInstruction .store256 (.scalar (.v256 bits) :: .reference moved :: rest) added
        | _ => .error .invalidState := by
  rcases located : referenceAt reference with _ | address
  · simp [memoryInstruction, vectorUnsafeInstruction, referenceAddInstruction,
      displaceReference, unspecifiedOperands, CIL.MemoryOp.argumentCount, CIL.offsetValue,
      Value.hasUnspecified, CIL.Value.hasUnspecified, located, Bind.bind, Except.bind]
  · rcases moved : checkedAt reference 0 (add memory address elementSize offset)
      with _ | target <;>
    simp [memoryInstruction, vectorUnsafeInstruction, referenceAddInstruction,
      otherMemoryInstruction, displaceReference, unspecifiedOperands, CIL.MemoryOp.argumentCount,
      CIL.offsetValue, Value.hasUnspecified, CIL.Value.hasUnspecified, located, moved, Bind.bind,
      Except.bind, Pure.pure, Except.pure]
#print axioms vector256StoreAt_eq_add_store256

/-- A reference that forms is a valid stack value in that memory. -/
theorem formValue_reference_valid (m : Memory) (r : ManagedReference) (value : Value)
    (h : formValue m r = .ok value) : (Value.reference r).Valid m := by
  have valid := formValue_result_valid _ _ _ h
  rw [formValue_returns_input _ _ _ h] at valid
  exact valid

/-- A static span leaves memory unchanged and pushes a span whose base is valid. -/
theorem staticSpanInstruction_contract (operation : CIL.MemoryOp) (stack values : List Value)
    (memory result : Memory)
    (constructed : staticSpanInstruction operation stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold staticSpanInstruction at constructed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at constructed
  repeat' first
    | solve |
        cases constructed
        refine InstructionContract.of_effect (.unchanged _) ?_
        intro retained
        apply ValuesValid.cons
        · first
          | exact True.intro
          | rfl
          | exact retained.tail.head
          | exact retained.head
          | apply formValue_reference_valid; assumption
        · first | exact retained | exact retained.tail | exact retained.tail.tail
    | cases constructed
    | split at constructed
#print axioms staticSpanInstruction_contract

/-- Checked memory dispatch preserves the effects and stack validity of its selected family. -/
theorem memoryInstruction_contract (operation : CIL.MemoryOp) (stack values : List Value)
    (m result : Memory) (h : memoryInstruction operation stack m = .ok (result, values)) :
    InstructionContract m result stack values := by
  unfold memoryInstruction at h
  split at h
  · cases h
  · split at h
    · exact referenceAddInstruction_contract _ _ _ _ _ _ h
    · exact pointerTransferInstruction_contract _ _ _ _ _ _ _ h
    · exact vectorUnsafeInstruction_contract _ _ _ _ _ _ _ _ h
    · exact binaryTransferInstruction_contract _ _ _ _ _ _ _ _ _ h
    · exact binaryTransferInstruction_contract _ _ _ _ _ _ _ _ _ h
    · exact singleSpanInstruction_contract _ _ _ _ _ _ h
    · exact viewObservationInstruction_contract _ _ _ _ _ h
    · exact spanCopyInstruction_contract _ _ _ _ _ _ h
    · exact spanEqualInstruction_contract _ _ _ _ _ h
    · exact spanFillInstruction_contract _ _ _ _ _ _ h
    · exact spanIndexOfAnyExceptInstruction_contract _ _ _ _ _ h
    · exact spanReverseInstruction_contract _ _ _ _ h
    · exact arrayFillInstruction_contract _ _ _ _ _ _ h
    · exact wideArithmeticInstruction_contract _ _ _ _ _ h
    · exact wideArithmeticInstruction_contract _ _ _ _ _ h
    · exact staticSpanInstruction_contract _ _ _ _ _ h
    · exact staticSpanInstruction_contract _ _ _ _ _ h
    · exact throwIfNullInstruction_contract _ _ _ _ h
    · exact zeroGuardInstruction_contract _ _ _ _ _ _ _ h
    · exact comparisonGuardInstruction_contract _ _ _ _ _ _ _ h
    · exact primitiveCompareInstruction_contract _ _ _ _ _ _ h
    · exact nullableInstruction_contract _ _ _ _ _ _ _ h
    · exact otherMemoryInstruction_contract _ _ _ _ _ h

/-- A successful nested struct read preserves memory and returns a valid field value. -/
theorem loadAggregateField_contract (offset size : Nat) (stack values : List Value)
    (memory result : Memory)
    (executed : loadAggregateField offset size stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold loadAggregateField at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms loadAggregateField_contract

/-- A nested struct write preserves checked memory effects and stack validity. -/
theorem storeAggregateField_contract (offset size : Nat) (stack values : List Value)
    (memory result : Memory)
    (executed : storeAggregateField offset size stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold storeAggregateField at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms storeAggregateField_contract

/-- The storage a struct-typed class field holds is a reference that forms. -/
theorem fieldStorage_formed {memory : Memory} {field storage : Reference} {size : Nat}
    (found : fieldStorage memory field size = .ok storage) :
    form memory storage = .ok storage := by
  unfold fieldStorage at found
  simp only [Bind.bind, Except.bind] at found
  repeat' first
    | solve
      | have formed := checkedAt_ok found
        have same := form_returns_input _ _ _ formed
        subst same
        exact formed
    | cases found
    | split at found
#print axioms fieldStorage_formed

/-- A contract for a stack derived from `stack` holds for `stack` when the derived stack is
    valid whenever `stack` is. -/
theorem InstructionContract.restack {m result : Memory} {stack other values : List Value}
    (contract : InstructionContract m result other values)
    (valid : ValuesValid m stack → ValuesValid m other) :
    InstructionContract m result stack values :=
  ⟨contract.effect, fun hm inputs => contract.values hm (valid inputs)⟩
#print axioms InstructionContract.restack

/-- A struct-typed class field load preserves checked effects and stack validity. -/
theorem classStructLoad_contract (owner : CIL.Extraction.TypeExpr) (offset size : Nat)
    (stack values : List Value) (memory result : Memory)
    (executed : classStructLoad owner offset size stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold classStructLoad at executed
  simp only [Bind.bind, Except.bind] at executed
  repeat' first
    | solve
      | exact (loadAggregateField_contract _ _ _ _ _ _ executed).restack fun inputs =>
          ValuesValid.cons (fieldStorage_formed (by assumption)) inputs.tail
    | cases executed
    | split at executed
#print axioms classStructLoad_contract

/-- A struct-typed class field store preserves checked effects and stack validity. -/
theorem classStructStore_contract (owner : CIL.Extraction.TypeExpr) (offset size : Nat)
    (stack values : List Value) (memory result : Memory)
    (executed : classStructStore owner offset size stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold classStructStore at executed
  simp only [Bind.bind, Except.bind] at executed
  repeat' first
    | solve
      | exact (storeAggregateField_contract _ _ _ _ _ _ executed).restack fun inputs =>
          ValuesValid.cons inputs.head
            (ValuesValid.cons (fieldStorage_formed (by assumption)) inputs.tail.tail)
    | cases executed
    | split at executed
#print axioms classStructStore_contract

/-- A struct-typed class field address leaves memory unchanged and pushes a reference that
    forms. -/
theorem classStructAddress_contract (owner : CIL.Extraction.TypeExpr) (offset size : Nat)
    (stack values : List Value) (memory result : Memory)
    (executed : classStructAddress owner offset size stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold classStructAddress at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve
      | cases executed
        exact InstructionContract.of_effect (.unchanged _) fun retained =>
          ValuesValid.cons (fieldStorage_formed (by assumption)) retained.tail
    | cases executed
    | split at executed
#print axioms classStructAddress_contract

/-- A successful field displacement preserves memory and returns a valid reference. -/
theorem structFieldAddress_contract (offset : Nat) (stack values : List Value) (m result : Memory)
    (h : structFieldAddress offset stack m = .ok (result, values)) :
    InstructionContract m result stack values := by
  unfold structFieldAddress at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' first
    | solve | cases h; instruction_contract_close
    | cases h
    | split at h
#print axioms structFieldAddress_contract

/-- Scalar, aggregate and vector transfers preserve memory authority and the validity of stack values. -/
theorem transferValues_contract (kind : CIL.TransferKind) (store : Bool) (stack values : List Value)
    (m result : Memory) (h : transferValues kind store stack m = .ok (result, values)) :
    InstructionContract m result stack values := by
  unfold transferValues at h
  split at h <;> try simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  all_goals repeat' first
    | solve | apply memoryInstruction_contract; assumption
    | solve | cases h; instruction_contract_close
    | cases h
    | split at h
#print axioms transferValues_contract

/-- Observing the transfer operands preserves the same contract on every successful result. -/
theorem observedTransfer_contract (kind : CIL.TransferKind) (store : Bool) (stack values : List Value)
    (m result : Memory) (h : observedTransfer kind store stack m = .ok (result, values)) :
    InstructionContract m result stack values := by
  by_cases observed : unspecifiedOperands (if store then 2 else 1) stack = true
  · simp [observedTransfer, observed] at h
  · exact transferValues_contract _ _ _ _ _ _ (by simpa [observedTransfer, observed] using h)
#print axioms observedTransfer_contract

/-- Reading a primitive or vector field preserves memory and the validity of the stack. -/
theorem loadValueField_contract (offset width : Nat) (signed : Bool) (stack values : List Value)
    (memory result : Memory)
    (executed : loadValueField offset width signed stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold loadValueField at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms loadValueField_contract

/-- Writing a primitive or vector field preserves memory authority and the validity of the stack. -/
theorem storeValueField_contract (offset width : Nat) (stack values : List Value)
    (memory result : Memory)
    (executed : storeValueField offset width stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold storeValueField at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms storeValueField_contract

/-- A span operand read through `spanFieldOperand` stays valid. -/
theorem spanFieldOperand_valid {memory : Memory} {value result : Value}
    (converted : spanFieldOperand memory value = .ok result) (valid : value.Valid memory) :
    result.Valid memory := by
  cases value
  case reference reference | readOnlyReference reference =>
    cases reference with
    | null =>
      simp only [spanFieldOperand, Pure.pure, Except.pure, Except.ok.injEq] at converted
      subst converted
      exact valid
    | address field =>
      simp only [spanFieldOperand] at converted
      cases stored : spanFieldStorage memory field with
      | error _ =>
        simp only [stored, Pure.pure, Except.pure, Except.ok.injEq] at converted
        subst converted
        exact valid
      | ok _ =>
        cases loaded : loadSpanField memory field with
        | error _ =>
          simp [stored, loaded, checkedAt, Except.mapError, Bind.bind, Except.bind] at converted
        | ok view =>
          simp only [stored, loaded, checkedAt, Except.mapError, Bind.bind, Except.bind,
            Pure.pure, Except.pure, Except.ok.injEq] at converted
          subst converted
          exact loadSpanField_validate loaded
  all_goals
    simp only [spanFieldOperand, Pure.pure, Except.pure, Except.ok.injEq] at converted
    subst converted
    exact valid
#print axioms spanFieldOperand_valid

/-- Reading span fields among a stack's top operands keeps every value valid. -/
theorem spanFieldOperands_valid {memory : Memory} :
    ∀ {count : Nat} {stack operands : List Value},
      spanFieldOperands memory count stack = .ok operands → ValuesValid memory stack →
        ValuesValid memory operands
  | 0, _, _, converted, valid => by cases converted; exact valid
  | _ + 1, [], _, converted, _ => by cases converted; intro _ member; cases member
  | count + 1, value :: rest, operands, converted, valid => by
    simp only [spanFieldOperands, Bind.bind, Except.bind, Pure.pure, Except.pure] at converted
    cases head : spanFieldOperand memory value with
    | error _ => simp [head] at converted
    | ok produced =>
      cases others : spanFieldOperands memory count rest with
      | error _ => simp [head, others] at converted
      | ok tail =>
        simp only [head, others, Except.ok.injEq] at converted
        subst converted
        exact ValuesValid.cons (spanFieldOperand_valid head (valid value (List.mem_cons_self ..)))
          (spanFieldOperands_valid others valid.tail)
#print axioms spanFieldOperands_valid

/-- Loading a span field keeps memory and pushes the valid view the field holds. -/
theorem loadSpanFieldValue_contract (offset width : Nat) (writable : Bool)
    (stack values : List Value) (memory result : Memory)
    (executed : loadSpanFieldValue offset width writable stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold loadSpanFieldValue at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve
      | cases executed
        exact InstructionContract.of_effect (.unchanged _) fun retained =>
          ValuesValid.cons (loadSpanField_validate (checkedAt_ok (by assumption))) retained.tail
    | cases executed
    | split at executed
#print axioms loadSpanFieldValue_contract

/-- A span field address keeps memory and replaces its receiver with the field's reference. -/
theorem spanFieldReference_contract (offset width : Nat) (writable : Bool)
    (stack values : List Value) (memory result : Memory)
    (executed : spanFieldReference offset width writable stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold spanFieldReference spanFieldAddress at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms spanFieldReference_contract

/-- Assigning a span field is one span field effect and pops the view and its receiver. -/
theorem storeSpanFieldValue_contract (offset width : Nat) (writable : Bool)
    (stack values : List Value) (memory result : Memory)
    (executed : storeSpanFieldValue offset width writable stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold storeSpanFieldValue at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve
      | cases executed
        exact InstructionContract.of_effect (.spanField (checkedAt_ok (by assumption)))
          fun retained => retained.tail.tail
    | cases executed
    | split at executed
#print axioms storeSpanFieldValue_contract

set_option maxHeartbeats 800000 in
theorem instruction_contract (operation : CIL.Instruction) (stack values : List Value)
    (m result : Memory)
    (h : instruction operation stack m = .ok (result, values)) :
    InstructionContract m result stack values := by
  unfold instruction at h
  split at h <;> try simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  all_goals repeat' first
    | solve | apply transferValues_contract; assumption
    | solve | apply memoryInstruction_contract; assumption
    | solve | apply elementInstruction_contract; assumption
    | solve | cases h; instruction_contract_close
    | cases h
    | split at h

/-- A successful typed copy preserves the checked memory and stack invariants. -/
theorem copyInitializedBytes_contract (size : Nat) (stack values : List Value)
    (memory result : Memory)
    (executed : copyInitializedBytes size stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold copyInitializedBytes at executed
  split at executed <;> try simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  all_goals repeat' first
    | solve | apply instruction_contract; assumption
    | solve | apply memoryInstruction_contract; assumption
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms copyInitializedBytes_contract

/-- A successful initialization preserves the checked memory and stack invariants. -/
theorem initializeBytes_contract (size : Nat) (stack values : List Value)
    (memory result : Memory)
    (executed : initializeBytes size stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold initializeBytes at executed
  split at executed <;> try simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  all_goals repeat' first
    | solve | apply instruction_contract; assumption
    | solve | apply memoryInstruction_contract; assumption
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms initializeBytes_contract

/-- A successful object transfer preserves the checked memory and stack invariants. -/
theorem transferHolder_contract (size : Nat) (field : SpanField) (stack values : List Value)
    (memory result : Memory)
    (executed : transferHolder size field stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold transferHolder at executed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  repeat' first
    | solve
      | cases executed
        exact InstructionContract.of_effect (.unchanged _) fun retained =>
          ValuesValid.cons (loadHolder_valid (by assumption)).1 retained.tail
    | cases executed
    | split at executed
#print axioms transferHolder_contract

/-- A typed transfer validates its inputs and preserves the memory invariants. -/
theorem transferObject_contract (shape : ValueShape) (store : Bool) (stack values : List Value)
    (memory result : Memory)
    (executed : transferObject shape store stack memory = .ok (result, values)) :
    InstructionContract memory result stack values := by
  unfold transferObject at executed
  split at executed <;> try exact transferHolder_contract _ _ _ _ _ _ executed
  all_goals try simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at executed
  all_goals repeat' first
    | solve | apply observedTransfer_contract; assumption
    | solve | apply memoryInstruction_contract; assumption
    | solve | cases executed; instruction_contract_close
    | cases executed
    | split at executed
#print axioms transferObject_contract

theorem memoryInstruction_effect (operation : CIL.MemoryOp) (stack values : List Value)
    (m result : Memory) (h : memoryInstruction operation stack m = .ok (result, values)) :
    InstructionEffect m result := (memoryInstruction_contract _ _ _ _ _ h).effect

theorem instruction_effect (operation : CIL.Instruction) (stack values : List Value)
    (m result : Memory)
    (h : instruction operation stack m = .ok (result, values)) : InstructionEffect m result :=
  (instruction_contract _ _ _ _ _ h).effect

theorem storeValue_preserves_wellFormed (m result : Memory) (reference : ManagedReference)
    (value : CIL.Value) (hm : m.WellFormed)
    (h : storeValue m reference value = .ok result) : result.WellFormed := by
  exact (storeValue_effect _ _ _ _ h).wellFormed hm

#print axioms storeValue_preserves_wellFormed

set_option maxHeartbeats 800000 in
theorem memoryInstruction_preserves_wellFormed (operation : CIL.MemoryOp)
    (stack values : List Value)
    (m result : Memory) (hm : m.WellFormed)
    (h : memoryInstruction operation stack m = .ok (result, values)) : result.WellFormed := by
  exact (memoryInstruction_effect _ _ _ _ _ h).wellFormed hm

#print axioms memoryInstruction_preserves_wellFormed

set_option maxHeartbeats 800000 in
theorem instruction_preserves_wellFormed (operation : CIL.Instruction) (stack values : List Value)
    (m result : Memory) (hm : m.WellFormed)
    (h : instruction operation stack m = .ok (result, values)) : result.WellFormed := by
  exact (instruction_effect _ _ _ _ _ h).wellFormed hm

#print axioms instruction_preserves_wellFormed

end CIL.Safety
