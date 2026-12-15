import CIL.Safety.ResolutionFacts
import CIL.Safety.StepComposition
import CIL.Safety.FuelLemmas
import CIL.Extraction.ReferenceContentModels
import CIL.Extraction.LayoutUses
import CIL.Safety.StackAllocation

/-!
# Span fields of byref-like structs

Pins the checked layout, shapes and steps of a `ReadOnlySpan<byte>` field of a byref-like struct.
The field takes sixteen bytes at eight-byte alignment; its reference lives in the memory slot at
its offset and its length in the four bytes after the slot. `ldfld` and `stfld` reach it through
a reference to the struct, and `ldflda` of it names the field, which a call reads as the view it
then holds. A span holder, a struct holding exactly one span field directly, moves by value with
its bytes and that field's view: `ldloc`, `stloc`, `ldobj` and construction carry both. A struct
holding a span field through a nested struct has no whole-value shape. The layout states whether
a struct holds a span field and the check refuses a misstatement.
-/

namespace Tests.SpanFields

open CIL CIL.Extraction

/-- `ReadOnlySpan<byte>`. -/
private def bytes : TypeExpr := .apply (.constructor runtimeScope "System.ReadOnlySpan`1")
  (.primitive .byte)

/-- `T::Reader`, a byref-like struct with a `ReadOnlySpan<byte>` and an `int32`; `T::Outer`, a
    byref-like struct holding a `Reader` and an `int32`. -/
def rawLayouts : List RawLayout := [
  { identity := "T::Reader", explicit := false, packing := 0, declaredSize := 0,
    byRefLike := true, spanFields := true,
    fields := [{ type := .span 1 false }, { type := .signed32 }] },
  { identity := "T::Outer", explicit := false, packing := 0, declaredSize := 0,
    byRefLike := true, spanFields := true,
    fields := [{ type := .aggregate 0 }, { type := .signed32 }] }]

/-- The layouts CoreCLR computes for `rawLayouts`. -/
def computedLayouts : Array ComputedLayout := #[
  ⟨{ size := 24, fields := [{ offset := 0, width := 16 }, { offset := 16, width := 4 }] }, 8⟩,
  ⟨{ size := 32, fields := [{ offset := 0, width := 24, aggregate := true },
    { offset := 24, width := 4 }] }, 8⟩]

theorem layouts_valid : LayoutsValid rawLayouts computedLayouts .x64 := by decide +kernel
#print axioms layouts_valid

/-- `T::Reader` alone, with `spanFields`, `byRefLike` or packing changed. -/
private def readerWith (spanFields byRefLike : Bool) (packing : Int) : List RawLayout :=
  [{ identity := "T::Reader", explicit := false, packing, declaredSize := 0, byRefLike,
     spanFields, fields := [{ type := .span 1 false }, { type := .signed32 }] }]

/-- The layout CoreCLR computes for `T::Reader` alone. -/
private def readerComputed : Array ComputedLayout :=
  #[⟨{ size := 24, fields := [{ offset := 0, width := 16 }, { offset := 16, width := 4 }] }, 8⟩]

/-- The layout of `T::Reader` packed at four bytes. -/
private def packedComputed : Array ComputedLayout :=
  #[⟨{ size := 20, fields := [{ offset := 0, width := 16 }, { offset := 16, width := 4 }] }, 4⟩]

/-- `rawLayouts` with `T::Outer` not stating the span field it holds. -/
private def unstatedOuter : List RawLayout := [
  { identity := "T::Reader", explicit := false, packing := 0, declaredSize := 0,
    byRefLike := true, spanFields := true,
    fields := [{ type := .span 1 false }, { type := .signed32 }] },
  { identity := "T::Outer", explicit := false, packing := 0, declaredSize := 0,
    byRefLike := true, spanFields := false,
    fields := [{ type := .aggregate 0 }, { type := .signed32 }] }]

-- A layout must state that it holds a span field, only a byref-like struct may hold one, and
-- packing below eight bytes would misalign its reference.
theorem refuses_misstated_span_layouts :
    ¬ LayoutsValid (readerWith false true 0) readerComputed .x64 ∧
      ¬ LayoutsValid (readerWith true false 0) readerComputed .x64 ∧
      ¬ LayoutsValid (readerWith true true 4) packedComputed .x64 := by
  decide +kernel
#print axioms refuses_misstated_span_layouts

-- A nested struct holding a span field makes its holder hold one too.
theorem refuses_an_unstated_nested_span :
    ¬ LayoutsValid unstatedOuter computedLayouts .x64 := by
  decide +kernel
#print axioms refuses_an_unstated_nested_span

/-- `rawLayouts` with `T::Outer` explicit or packed at `packing`, its `Reader` at offset 0. -/
private def outerWith (explicit : Bool) (packing : Int) : List RawLayout := [
  { identity := "T::Reader", explicit := false, packing := 0, declaredSize := 0,
    byRefLike := true, spanFields := true,
    fields := [{ type := .span 1 false }, { type := .signed32 }] },
  { identity := "T::Outer", explicit, packing, declaredSize := if explicit then 32 else 0,
    byRefLike := true, spanFields := true,
    fields := [{ type := .aggregate 0, offset := if explicit then some 0 else none },
      { type := .signed32, offset := if explicit then some 24 else none }] }]

-- The layout rule holds for every enclosing struct, so a nested span's slot stays aligned.
theorem refuses_misplaced_nested_spans :
    computeLayouts (outerWith false 1) .x64 = none ∧
      computeLayouts (outerWith false 4) .x64 = none ∧
      computeLayouts (outerWith true 0) .x64 = none := by
  decide +kernel
#print axioms refuses_misplaced_nested_spans

/-- The environment every method of the test shares. -/
@[cil_code] def environment : LayoutEnvironment :=
  { rawLayouts := rawLayouts, layouts := computedLayouts }

private def reader : TypeExpr := .aggregate "T::Reader" 0
private def outer : TypeExpr := .aggregate "T::Outer" 1

/-- `Reader._data`, the span at offset 0. -/
def dataField : FieldRef := { owner := reader, index := 0, type := bytes, name := name!"_data" }
/-- `Reader._position`, the `int32` at offset 16. -/
def positionField : FieldRef :=
  { owner := reader, index := 1, type := .primitive .int32, name := name!"_position" }
/-- `Outer._reader`, the nested `Reader`. -/
def readerField : FieldRef := { owner := outer, index := 0, type := reader, name := name!"_reader" }

cil_field_shape environment dataField
cil_field_shape environment positionField

-- The span field sits at its checked offset; a plain field beside it keeps its value shape.
theorem data_is_a_span_field (body : Method) (shared : body.environment = environment) :
    body.fieldShape dataField = .span 0 1 false := dataField_shape shared
#print axioms data_is_a_span_field

theorem position_is_a_value_field (body : Method) (shared : body.environment = environment) :
    body.fieldShape positionField = .value 16 4 false := positionField_shape shared
#print axioms position_is_a_value_field

/-- The holder shape of `T::Reader`: 24 bytes, a read-only byte span at offset 0. -/
def readerShape : SpanHolder := { size := 24, offset := 0, width := 1, writable := false }

-- `T::Reader` is a span holder and moves as one. `T::Outer`, which holds its span through a
-- nested struct, moves only by address, and so does a `Reader` field of it.
theorem only_direct_holders_have_a_value_shape :
    spanHolderAt rawLayouts computedLayouts 0 = some readerShape ∧
      spanHolderAt rawLayouts computedLayouts 1 = none ∧
      environment.valueShape reader = .holder readerShape ∧
      environment.fieldShape readerField = .unsupported spanFieldsTransfer ∧
      environment.valueShape outer = .unsupported spanFieldsTransfer := by
  decide +kernel
#print axioms only_direct_holders_have_a_value_shape

-- Unsafe reinterpretations see that the struct keeps references outside its bytes.
theorem reader_holds_spans :
    environment.callLayouts.spanFields reader = true ∧
      environment.callLayouts.spanFields (.primitive .int32) = false := by
  decide +kernel
#print axioms reader_holds_spans

/-- `RuntimeHelpers.IsReferenceOrContainsReferences<type>()`. -/
def referenceQuery (type : TypeExpr) : CallSite := {
  declared := { convention := 0x10, returnType := .primitive .boolean },
  method := {
    owner := .atom runtimeScope "System.Runtime.CompilerServices.RuntimeHelpers" .classType,
    name := name!"IsReferenceOrContainsReferences", hasThis := false, genericArity := 1,
    returnType := .primitive .boolean, parameters := [],
    methodArguments := [type] },
  name := "IsReferenceOrContainsReferences",
  target := .external (runtimeScope ++
    "::System.Boolean System.Runtime.CompilerServices.RuntimeHelpers::" ++
    "IsReferenceOrContainsReferences()"), parameterCount := 0, returnsValue := true,
  typeArguments := [type] }

-- A struct holding a span field contains a byref, so the query is not answered `false`.
theorem span_holders_contain_references :
    referenceContentFact rawLayouts.toArray (referenceQuery reader) = none ∧
      referenceContentFact rawLayouts.toArray (referenceQuery outer) = none := by
  decide +kernel
#print axioms span_holders_contain_references

/-- A method with one `Reader` local that it only addresses. -/
def addressed : Method :=
  { code := [.ldloca 0], locals := [.aggregate (List.replicate 24 0)],
    localKinds := [.aggregate 24], returnsValue := false, environment }

-- A `Reader` local stays in place; loading or storing it whole, or homing one by value, is
-- refused.
theorem span_holders_stay_in_place :
    validateLayoutUse rawLayouts computedLayouts addressed (.local 0 0) = true ∧
      validateLayoutUse rawLayouts computedLayouts { addressed with code := [.ldloc 0] }
        (.local 0 0) = false ∧
      validateLayoutUse rawLayouts computedLayouts { addressed with code := [.stloc 0] }
        (.local 0 0) = false ∧
      validateLayoutUse rawLayouts computedLayouts
        { addressed with parameterHomes := [(0, .aggregate 24)] } (.parameter 0 0) = false := by
  decide +kernel
#print axioms span_holders_stay_in_place

/-- A method that moves a `Reader` local whole, with that local's holder kind. -/
def moved (shape : SpanHolder) : Method :=
  { addressed with code := [.ldloc 0, .stloc 0], localKinds := [.holder shape] }

/-- A method constructing a struct at pc 0 under `link`. -/
def constructs (link : Link) : Method :=
  { addressed with code := [.newobj (.arity 0)], links := [(0, link)] }

-- A holder local and a holder construction must state the holder's exact shape, and only a
-- direct holder has one: a forged offset, width or size, or a holder of `T::Outer`, is refused,
-- as is building a holder into plain bytes.
theorem holder_uses_state_the_shape :
    validateLayoutUse rawLayouts computedLayouts (moved readerShape) (.local 0 0) = true ∧
      validateLayoutUse rawLayouts computedLayouts (moved { readerShape with offset := 8 })
        (.local 0 0) = false ∧
      validateLayoutUse rawLayouts computedLayouts (moved { readerShape with width := 2 })
        (.local 0 0) = false ∧
      validateLayoutUse rawLayouts computedLayouts (moved readerShape) (.local 0 1) = false ∧
      validateLayoutUse rawLayouts computedLayouts (constructs (.holder 1 readerShape))
        (.size 0 0) = true ∧
      validateLayoutUse rawLayouts computedLayouts
        (constructs (.holder 1 { readerShape with size := 32 })) (.size 0 0) = false ∧
      validateLayoutUse rawLayouts computedLayouts (constructs (.holder 1 readerShape))
        (.size 0 1) = false ∧
      validateLayoutUse rawLayouts computedLayouts (constructs (.aggregate 1 24))
        (.size 0 0) = false := by
  decide +kernel
#print axioms holder_uses_state_the_shape

open CIL.Safety

/-- The test's one method, which shares the environment. -/
def body : Method := { code := [], locals := [], returnsValue := false, environment }

/-- Loading the span field through a struct reference reads the view kept at offset 0. -/
theorem data_load_reads_the_slot (frame : Safety.Frame) (memory : Safety.Memory)
    (receiver : Safety.Reference) (rest : List Safety.Value) :
    step body (.ldfld dataField) 0 [] frame (.reference (.address receiver) :: rest) memory =
      (do let (after, values) ← loadSpanField 0 1 false
            (.reference (.address receiver) :: rest) memory
          return .next 1 values frame after) :=
  step_ldfld_span_eq body 0 [] frame memory dataField 0 1 false
    (dataField_shape (body := body) rfl) (.reference (.address receiver) :: rest) rfl
#print axioms data_load_reads_the_slot

/-- Storing the span field through a struct reference keeps the view at offset 0. -/
theorem data_store_keeps_the_view (frame : Safety.Frame) (memory : Safety.Memory)
    (view : Safety.SpanView) (receiver : Safety.Reference) (rest : List Safety.Value) :
    step body (.stfld dataField) 0 [] frame
        (.bufferSpan view :: .reference (.address receiver) :: rest) memory =
      (do let (after, values) ← storeSpanField 0 1 false
            (.bufferSpan view :: .reference (.address receiver) :: rest) memory
          return .next 1 values frame after) :=
  step_stfld_span_eq body 0 [] frame memory dataField 0 1 false
    (dataField_shape (body := body) rfl)
    (.bufferSpan view :: .reference (.address receiver) :: rest) rfl
#print axioms data_store_keeps_the_view

-- A null receiver dereferences null, a read-only one is not written, and a view of another
-- element width or a read-only view for a writable field is an ill-typed state.
theorem span_field_faults (memory : Safety.Memory) (view : Safety.SpanView)
    (receiver : Safety.Reference) (held : Safety.ManagedReference) (length : Nat) :
    loadSpanField 0 1 false [.readOnlyReference .null] memory =
        .error (.memory .nullDereference .null 0) ∧
      storeSpanField 0 1 false [.bufferSpan view, .readOnlyReference (.address receiver)]
        memory = .error (.memory .unwritable (.address receiver) 16) ∧
      storeSpanField 0 1 false [.bufferSpan ⟨held, length, 2, false⟩,
        .reference (.address receiver)] memory = .error .invalidState ∧
      storeSpanField 0 1 true [.bufferSpan ⟨held, length, 1, false⟩,
        .reference (.address receiver)] memory = .error .invalidState :=
  ⟨rfl, rfl, rfl, rfl⟩
#print axioms span_field_faults

/-- Taking the span field's address through a struct reference names the field at offset 0. -/
theorem data_address_names_the_field (frame : Safety.Frame) (memory : Safety.Memory)
    (receiver : Safety.Reference) (rest : List Safety.Value) :
    step body (.ldflda dataField) 0 [] frame (.reference (.address receiver) :: rest) memory =
      (do let (after, values) ← spanFieldAddress 0 1 false
            (.reference (.address receiver) :: rest) memory
          return .next 1 values frame after) := by
  rw [step_ldflda_eq]
  simp only [fieldReference, dataField_shape (body := body) rfl, unspecifiedOperands, List.take,
    List.any, Safety.Value.hasUnspecified, Bool.false_or, Bool.false_eq_true, ite_false]
  all_goals rfl
#print axioms data_address_names_the_field

-- A call reads a field address as the view the field holds when the call runs. The address names
-- one frame's struct, so it never crosses a frame by value, and a null receiver dereferences null.
theorem field_addresses_stay_in_their_frame (frame : Safety.Frame) (memory : Safety.Memory)
    (field : Safety.Reference) :
    spanView frame memory (.spanField field 1 false) =
        (do return .bufferSpan (← loadSpanSlot memory field 1 false)) ∧
      checkedValue memory (.spanField field 1 false) = .error .invalidState ∧
      spanFieldAddress 0 1 false [.readOnlyReference .null] memory =
        .error (.memory .nullDereference .null 0) :=
  ⟨rfl, rfl, rfl⟩
#print axioms field_addresses_stay_in_their_frame

-- A holder store checks its value against the home's shape: the wrong byte count, a view of
-- another element width, or a read-only view for a writable field is an ill-typed state.
theorem forged_holders_are_refused (memory : Safety.Memory) (home : Safety.Reference)
    (view : Safety.SpanView) (held : Safety.ManagedReference) (length : Nat) :
    storeLocal memory (.bytes (.holder readerShape) home) (.holder [] view) =
        .error .invalidState ∧
      storeLocal memory (.bytes (.holder readerShape) home)
        (.holder (List.replicate 24 0) ⟨held, length, 2, false⟩) = .error .invalidState ∧
      storeLocal memory (.bytes (.holder { readerShape with writable := true }) home)
        (.holder (List.replicate 24 0) ⟨held, length, 1, false⟩) = .error .invalidState ∧
      storeLocal memory (.bytes (.aggregate 24) home) (.holder (List.replicate 24 0) view) =
        .error .invalidState :=
  ⟨rfl, rfl, rfl, rfl⟩
#print axioms forged_holders_are_refused

/-- A four-byte buffer and two `Reader` homes in fresh memory. -/
def homes : ExecutionResult (Safety.Reference × Safety.Reference × Safety.Reference ×
    Safety.Memory) := do
  let (buffer, memory) ← allocateHome Safety.Memory.empty 0 4
  let (first, memory) ← allocateHome memory 0 24
  let (second, memory) ← allocateHome memory 0 24
  return (buffer, first, second, memory)

/-- Stores a `Reader` viewing `length` bytes of the buffer in the first home, moves it to the
    second, and forms element `index` of the view the second home then holds. -/
def movedElement (length index : Nat) : ExecutionResult Safety.Reference := do
  let (buffer, first, second, memory) ← homes
  let memory ← storeHolder memory first readerShape (List.replicate 24 0)
    ⟨.address buffer, length, 1, false⟩
  let held ← loadLocal memory (.bytes (.holder readerShape) first)
  let (_, memory) ← storeLocal memory (.bytes (.holder readerShape) second) held
  let .holder _ view ← loadLocal memory (.bytes (.holder readerShape) second)
    | .error .invalidState
  checkedAt view.reference 0 (view.element memory index)

-- A moved view keeps its bounds: its last element forms and the one past it faults. A view
-- longer than its buffer is refused when stored, so a holder never carries one.
theorem moved_views_keep_their_bounds :
    (movedElement 4 3).toBool = true ∧ (movedElement 4 4).toBool = false ∧
      (movedElement 5 0).toBool = false := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl
#print axioms moved_views_keep_their_bounds

/-- Makes a `Reader` local from `initial` in fresh memory and loads it whole. -/
def loadedLocal (initial : CIL.Value) : ExecutionResult Safety.Value := do
  let (slot, _, memory) ← makeLocal 0 (.holder readerShape) initial Safety.Memory.empty
  loadLocal memory slot

-- With InitLocals a holder local starts as zero bytes and the empty view, so a copy before any
-- store reads it whole; without InitLocals it is unread and loading it faults.
theorem holder_locals_start_zeroed :
    loadedLocal .nullRef = .ok (.holder (List.replicate 24 0) ⟨.null, 0, 1, false⟩) ∧
      (match loadedLocal .unmodeled with
        | .error (.memory .uninitialized _ _) => true
        | _ => false) = true := by
  refine ⟨?_, ?_⟩ <;> rfl
#print axioms holder_locals_start_zeroed

/-- A program whose method 0 constructs a `Reader` through method 1, moves it into a local and
    out again, and returns it. -/
def constructAndMove : Program := [
  { code := [.newobj (.arity 0), .stloc 0, .ldloc 0, .ret], locals := [.unmodeled],
    localKinds := [.holder readerShape], returnsValue := true, environment,
    links := [(0, .holder 1 readerShape)] },
  { code := [.ret], locals := [], returnsValue := false, environment }]

-- Construction zeroes the holder's bytes and gives its field the empty view, and both survive
-- a move through a local.
theorem constructed_holders_move_whole :
    (invoke constructAndMove 8 0 [] Safety.Memory.empty).map Prod.snd =
      .ok [.holder (List.replicate 24 0) ⟨.null, 0, 1, false⟩] := rfl
#print axioms constructed_holders_move_whole

/-- A callee stores a view of its own `stackalloc` buffer into its caller's span field and
    returns; the caller's `ldfld` then faults on the expired buffer. -/
private def callerLoadAfterCalleeReturns : CIL.Safety.ExecutionResult Bool := do
  let holder : CIL.Method :=
    { code := [], locals := [.aggregate (List.replicate 16 0)],
      localKinds := [.aggregate 16], returnsValue := false }
  let (caller, memory) ←
    CIL.Safety.enterFrame holder [] { CIL.Safety.Memory.empty with stackLimit := 16 }
  let some (CIL.Safety.LocalSlot.bytes _ field) := caller.locals[0]? | .error .invalidState
  let (callee, memory) ←
    CIL.Safety.enterFrame { code := [], locals := [], returnsValue := false } [] memory
  let (buffer, callee, memory) ← CIL.Safety.allocateStack memory callee 1 true
  let (memory, _) ← storeSpanField 0 1 false
    [.bufferSpan ⟨buffer, 1, 1, false⟩, .reference (.address field)] memory
  return match loadSpanField 0 1 false [.reference (.address field)]
      (CIL.Safety.leaveFrame callee memory) with
    | .error (.memory .expiredLifetime _ _) => true
    | _ => false

example : callerLoadAfterCalleeReturns = .ok true := rfl

end Tests.SpanFields
