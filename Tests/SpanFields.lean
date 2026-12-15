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
a reference to the struct, and `ldflda` of it is refused. A struct holding a span field, directly
or through a nested struct, has no whole-value shape: no `ldobj`, `stobj`, `initobj`, `ldloc` or
`stloc` of it, no construction pushing it and no parameter homed by value. The layout states
whether a struct holds a span field and the check refuses a misstatement.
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

-- A struct holding a span field moves only by address, as a field or as a value.
theorem span_holders_have_no_value_shape :
    environment.fieldShape readerField = .unsupported spanFieldsTransfer ∧
      environment.valueShape reader = .unsupported spanFieldsTransfer ∧
      environment.valueShape outer = .unsupported spanFieldsTransfer := by
  decide +kernel
#print axioms span_holders_have_no_value_shape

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

-- The model forms no address of a span field, and that fault is not definite.
theorem data_address_faults (frame : Safety.Frame) (memory : Safety.Memory)
    (receiver : Safety.Reference) :
    step body (.ldflda dataField) 0 [] frame [.reference (.address receiver)] memory =
      .error (.unsupported "Span field address") ∧
    (ExecutionFault.unsupported "Span field address").definite = false := by
  refine ⟨?_, rfl⟩
  rw [step_ldflda_eq]
  simp only [fieldReference, dataField_shape (body := body) rfl, unspecifiedOperands, List.take,
    List.any, Safety.Value.hasUnspecified, Bool.false_or, Bool.false_eq_true, ite_false]
  all_goals rfl
#print axioms data_address_faults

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
