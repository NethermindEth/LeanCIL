import CIL.Safety.ExecutionInvariants
import CIL.Safety.SymbolicExecution
import CIL.Extraction.GateComparison
import Tests.Support

/-! # Span fields of byref-like structs

A `Holder` local reserves its read-only byte span field `Buffer` in the struct home. These programs
pin what the interpreter does with it: `stfld` keeps the assigned view, `ldflda` hands the field to
`get_Length`, which reads the view the field holds, and `ldfld` loads it as a span value for
`SequenceEqual`, so a copied field keeps its view when the original is reassigned. A zeroed home
holds the default view. A callee's `localloc` buffer dies before its caller's struct, so assigning
it to the caller's field fails at the store, while the callee may keep it in a struct of its own.
Checks on the model functions pin that a load faults once the buffer or the home expires, that an
assignment needs write authority, a writable receiver and a view of the field's type, and that span
operands given as field addresses each read their own field.
Reinterpreting the struct through `Unsafe.As` or a block operation reaches the reserved bytes and
faults, and so does `ldflda` through a struct reinterpreted as one whose span field has another
type or offset, and `Slice` given a struct home or span local holding a span of another element
width or access; symbolic stepping of `ldflda` reaches the field's address. Gate comparison keeps
every span marker. A struct with span fields has no byte value, so its unaligned transfers and
casts have no model. A single-field holder can move by value with the view kept separate from
its ordinary bytes. Constructor links must specify the exact field. -/

namespace Tests.SpanFields
open CIL CIL.Extraction CIL.Safety

set_option maxRecDepth 8192

/-- `System.ReadOnlySpan<byte>`, the type of `Holder.Buffer`. -/
private def byteSpan : TypeExpr :=
  .apply (.constructor runtimeScope "System.ReadOnlySpan`1") (.primitive .byte)

/-- `ReadOnlySpan<byte>(void*, int)`. -/
private def bytePointerConstructor : MethodRef := {
  owner := byteSpan, name := name!".ctor", hasThis := true, genericArity := 0,
  returnType := .void, parameters := [.pointer .void, .primitive .int32] }

/-- `ReadOnlySpan<byte>.get_Length`. -/
private def byteLength : MethodRef := {
  owner := byteSpan, name := name!"get_Length", hasThis := true, genericArity := 0,
  returnType := .primitive .int32, parameters := [] }

/-- `ref struct Holder { ReadOnlySpan<byte> Buffer; int Tag; }`: the span at offset 0 and the int
    at offset 16 in 24 bytes. -/
private def holder : RawLayout := {
  identity := "Tests::Holder", explicit := false, byRefLike := true, packing := 0,
  declaredSize := 0, fields := [{ type := .span 1 false }, { type := .signed32 }] }

/-- `ref struct Pair { ReadOnlySpan<byte> Left; ReadOnlySpan<byte> Right; }`: spans at offsets 0
    and 16 in 32 bytes. -/
private def pair : RawLayout := {
  identity := "Tests::Pair", explicit := false, byRefLike := true, packing := 0,
  declaredSize := 0, fields := [{ type := .span 1 false }, { type := .span 1 false }] }

/-- `ref struct WordHolder { ReadOnlySpan<int> Words; int Tag; }`: `Holder`'s layout with a span
    of 4-byte elements. -/
private def wordHolder : RawLayout :=
  { holder with identity := "Tests::WordHolder", fields := [{ type := .span 4 false },
    { type := .signed32 }] }

/-- `ref struct WritableHolder { Span<byte> Buffer; int Tag; }`: `Holder`'s layout with a
    writable span. -/
private def writableHolder : RawLayout :=
  { holder with identity := "Tests::WritableHolder", fields := [{ type := .span 1 true },
    { type := .signed32 }] }

/-- The layouts every method below shares. -/
private def environment : LayoutEnvironment := {
  rawLayouts := [holder, pair, wordHolder, writableHolder],
  layouts := #[⟨⟨24, [⟨0, 16, false⟩, ⟨16, 4, false⟩]⟩, 8, [⟨0, 1, false⟩]⟩,
    ⟨⟨32, [⟨0, 16, false⟩, ⟨16, 16, false⟩]⟩, 8, [⟨0, 1, false⟩, ⟨16, 1, false⟩]⟩,
    ⟨⟨24, [⟨0, 16, false⟩, ⟨16, 4, false⟩]⟩, 8, [⟨0, 4, false⟩]⟩,
    ⟨⟨24, [⟨0, 16, false⟩, ⟨16, 4, false⟩]⟩, 8, [⟨0, 1, true⟩]⟩] }

/-- The extractor's layout table for these structs is the one `computeLayouts` derives. -/
example : LayoutsValid [holder, pair, wordHolder, writableHolder] environment.layouts .scalar := by
  decide

/-- An outer aggregate cannot copy a nested span slot as ordinary bytes. -/
theorem rejects_nested_span_holder :
    computeLayouts [holder, { holder with
      identity := "Tests::Outer"
      fields := [{ type := .aggregate 0 }] }] .scalar = none := by decide
#print axioms rejects_nested_span_holder

/-- Explicit overlap cannot overlay an integer with a reserved span slot. -/
theorem rejects_explicit_span_field :
    computeLayouts [{ holder with
      explicit := true, declaredSize := 16
      fields := [{ type := .span 1 false, offset := some 0 },
        { type := .signed32, offset := some 0 }] }] .scalar = none := by decide
#print axioms rejects_explicit_span_field

/-- `Tests::Holder` as a type argument. -/
private def holderType : TypeExpr := .aggregate "Tests::Holder" 0

/-- `Holder.Buffer`. -/
private def buffer : FieldRef :=
  { owner := holderType, index := 0, type := byteSpan, name := name!"Buffer" }

/-- The local kind of a `Holder`. -/
private def holderKind : LocalKind := .structWithSpans 24 [⟨0, 1, false⟩]

/-- `Pair.Left`. -/
private def left : FieldRef :=
  { owner := .aggregate "Tests::Pair" 1, index := 0, type := byteSpan, name := name!"Left" }

/-- `Pair.Right`. -/
private def right : FieldRef :=
  { owner := .aggregate "Tests::Pair" 1, index := 1, type := byteSpan, name := name!"Right" }

/-- The local kind of a `Pair`. -/
private def pairKind : LocalKind := .structWithSpans 32 [⟨0, 1, false⟩, ⟨16, 1, false⟩]

/-- Each span field resolves to its reserved slot, not to bytes. -/
example : environment.fieldShape buffer = .span 0 1 false ∧
    environment.fieldShape left = .span 0 1 false ∧
    environment.fieldShape right = .span 16 1 false := by decide

/-- One live 8-byte caller allocation holding the bytes an argument view names. -/
private def memory : Safety.Memory := { Memory.empty with
  allocations := fun identity => if identity == 0 then
    some ⟨.callerStack, ⟨8, 1, []⟩, true, [8]⟩ else none
  nextIdentity := 1
  stackLimit := 64 }

/-- `memory` with readable bytes `0, 1, 2, 3, 0, 1, 2, 3` in allocation 0, so the ranges at
    offsets 0 and 4 are equal and the one at offset 1 differs from both. -/
private def repeating : Safety.Memory := { memory with
  cells := fun identity offset =>
    if identity == 0 then ⟨BitVec.ofNat 8 (offset % 4), true⟩ else memory.cells identity offset
  views := [⟨0, 0, 8, true, false⟩] }

/-- A read-only view of `length` bytes of allocation 0 from `offset`. -/
private def view (length : Nat) (offset : Nat := 0) : Safety.Value :=
  .bufferSpan ⟨.address ⟨0, offset⟩, length, 1, false⟩

/-- A method of `Holder` locals over `environment`, each starting as `initial`. -/
private def method (code : List Instruction) (locals : Nat := 1)
    (links : List (Nat × Link) := []) (returnsValue : Bool := true)
    (initial : CIL.Value := .unmodeled) : Method := {
  code, environment, links, returnsValue,
  locals := List.replicate locals initial, localKinds := List.replicate locals holderKind }

/-- `holder.Buffer = argument; return holder.Buffer.Length`, read through `ldflda`. -/
private def keeps : Method :=
  method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0, .ldflda buffer, .call byteLength {}, .ret]

/-- The field keeps the assigned view, and a second assignment replaces it. -/
theorem stores_and_reads :
    (invoke [keeps] 16 0 [view 3] memory).map Prod.snd = .ok [.scalar (.i32 3)] ∧
    (invoke [method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0, .ldarg 1, .stfld buffer,
        .ldloca 0, .ldflda buffer, .call byteLength {}, .ret]] 16 0 [view 3, view 5]
        memory).map Prod.snd = .ok [.scalar (.i32 5)] := by
  decide +kernel
#print axioms stores_and_reads

/-- `ldfld` loads the view the field holds. -/
theorem loads_view :
    (invoke [method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0, .ldfld buffer, .ret]] 16 0
      [view 5] memory).map Prod.snd = .ok [view 5] := by
  decide +kernel
#print axioms loads_view

/-- Without `InitLocals` an unassigned field's length is uninitialized, so reading it faults
    rather than inventing a view. -/
theorem unassigned_faults :
    (invoke [method [.ldloca 0, .ldflda buffer, .call byteLength {}, .ret]] 16 0 [view 3]
      memory).map Prod.snd =
      .error ⟨0, 2, .memory .uninitialized (.address ⟨2, 0⟩) spanFieldSize⟩ := by
  decide +kernel
#print axioms unassigned_faults

/-- With `InitLocals` the home starts zeroed, and a zeroed field holds the default view: null
    and empty. -/
theorem zeroed_field_default :
    (invoke [method [.ldloca 0, .ldfld buffer, .ret] (initial := .aggregate (List.replicate 24 0))]
      16 0 [] memory).map Prod.snd = .ok [.bufferSpan ⟨.null, 0, 1, false⟩] ∧
    (invoke [method [.ldloca 0, .ldflda buffer, .call byteLength {}, .ret]
      (initial := .aggregate (List.replicate 24 0))] 16 0 [] memory).map Prod.snd =
      .ok [.scalar (.i32 0)] := by
  decide +kernel
#print axioms zeroed_field_default

/-- `copy.Buffer = holder.Buffer; holder.Buffer = second`, then `copy.Buffer` when `readCopy`
    holds and `holder.Buffer` otherwise. -/
private def copies (readCopy : Bool) : Method :=
  method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 1, .ldloca 0, .ldfld buffer, .stfld buffer,
    .ldloca 0, .ldarg 1, .stfld buffer, .ldloca (if readCopy then 1 else 0), .ldfld buffer, .ret]
    (locals := 2)

/-- A copied field keeps the view it was given, reference and length, when the original field is
    reassigned. -/
theorem copy_and_reassign :
    (invoke [copies true] 16 0 [view 3, view 5 1] memory).map Prod.snd = .ok [view 3] ∧
    (invoke [copies false] 16 0 [view 3, view 5 1] memory).map Prod.snd = .ok [view 5 1] := by
  decide +kernel
#print axioms copy_and_reassign

/-- The callee writes through the struct address and reads through the aliased span address. -/
private def replaceAndRead : Method := {
  code := [.ldarg 1, .ldarg 2, .stfld buffer, .ldarg 0, .call byteLength {}, .ret]
  environment, locals := [], localKinds := [], returnsValue := true }

/-- Passing a span field by reference keeps a live alias to subsequent stores by the callee. -/
theorem aliased_field_argument :
    let caller := method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0, .ldflda buffer,
      .ldloca 0, .ldarg 1, .call (Tests.callee 3), .ret] (links := [(7, .direct 1)])
    (invoke [caller, replaceAndRead] 32 0 [view 3, view 2 1] memory).map Prod.snd =
      .ok [.scalar (.i32 2)] := by
  decide +kernel
#print axioms aliased_field_argument

/-- A moved holder has its own field, initially empty only when the local was zeroed. -/
theorem holder_moves :
    let zero := CIL.Value.aggregate (List.replicate 24 0)
    (invoke [method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloc 0, .stloc 1,
        .ldloca 0, .ldarg 1, .stfld buffer, .ldloca 1, .ldfld buffer, .ret]
        (locals := 2) (initial := zero)] 24 0 [view 3, view 5 1] memory).map Prod.snd =
      .ok [view 3] ∧
    (invoke [method [.ldloc 0, .ret] (initial := zero)] 8 0 [] memory).map Prod.snd =
      .ok [.holder ([], List.replicate 8 (0, true)) ⟨.null, 0, 1, false⟩] ∧
    (invoke [method [.ldloc 0, .ret]] 8 0 [] memory).map Prod.snd =
      .error ⟨0, 0, .memory .uninitialized (.address ⟨2, 0⟩) spanFieldSize⟩ := by
  decide +kernel
#print axioms holder_moves

/-- `Holder.Tag` occupies four bytes after the view and leaves four bytes of padding. -/
private def holderTag : FieldRef :=
  { owner := holderType, index := 1, type := .primitive .int32, name := name!"Tag" }

/-- A caller that assigns only the declared fields may pass the holder to a managed callee. -/
theorem holder_padding_copy :
    let caller := method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0, .ldc_i4 7,
      .stfld holderTag, .ldloc 0, .call (Tests.callee 1), .ret] (links := [(7, .direct 1)])
    let callee : Method := {
      code := [.ldarga 0, .ldfld holderTag, .ret]
      environment, locals := [], parameterHomes := [(0, holderKind)], returnsValue := true }
    (invoke [caller, callee] 24 0 [view 3] memory).map Prod.snd = .ok [.scalar (.i32 7)] := by
  decide +kernel
#print axioms holder_padding_copy

/-- Copying over a zeroed home preserves each unknown byte, even when it contains nonzero bits. -/
theorem holder_unknown_bytes :
    let run := fun code bytes =>
      let copy := method ([.ldarg 0, .stloc 0] ++ code)
        (initial := .aggregate (List.replicate 24 0))
      (invoke [copy] 16 0 [.holder ([], bytes) ⟨.null, 0, 1, false⟩] memory).map Prod.snd
    let padding := List.replicate 4 ((97 : BitVec 8), false)
    let suffix := List.replicate 4 ((0 : BitVec 8), true) ++ padding
    run [.ldloc 0, .ret] suffix = .ok [.holder ([], suffix) ⟨.null, 0, 1, false⟩] ∧
      run [.ldloca 0, .ldfld holderTag, .ret] (padding ++ padding) =
        .error ⟨0, 3, .memory .uninitialized (.address ⟨2, 16⟩) 4⟩ := by
  decide +kernel
#print axioms holder_unknown_bytes

/-- Replace the view in the parameter's home and return its new length. -/
private def replaceParameter : Method := {
  code := [.ldarga 0, .ldarg 1, .stfld buffer, .ldarga 0, .ldflda buffer,
    .call byteLength {}, .ret]
  environment, locals := [], parameterHomes := [(0, holderKind)], returnsValue := true }

/-- Reassigning the callee's parameter leaves the caller's field unchanged. -/
theorem holder_parameter_is_private :
    let caller := method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloc 0, .ldarg 1,
        .call (Tests.callee 2), .ldloca 0, .ldflda buffer, .call byteLength {}, .add, .ret]
      (links := [(5, .direct 1)]) (initial := .aggregate (List.replicate 24 0))
    (invoke [caller, replaceParameter] 40 0 [view 3, view 2 1] memory).map Prod.snd =
      .ok [.scalar (.i32 5)] := by
  decide +kernel
#print axioms holder_parameter_is_private

/-- A parameter cannot change the field type, skip padding or revive expired storage. -/
theorem holder_parameter_checks :
    let run := fun backing bytes field =>
      (invoke [replaceParameter] 16 0 [.holder ([], bytes) field, view 2] backing).map Prod.snd
    let bytes := List.replicate 8 ((0 : BitVec 8), true)
    let field : SpanView := ⟨.address ⟨0, 0⟩, 1, 1, false⟩
    run memory bytes field = .ok [.scalar (.i32 2)] ∧
      run memory bytes { field with width := 4 } = .error ⟨0, 0, .invalidState⟩ ∧
      run memory bytes { field with writable := true } = .error ⟨0, 0, .invalidState⟩ ∧
      run memory [] field = .error ⟨0, 0, .invalidState⟩ ∧
      run (expire memory 0) bytes field =
        .error ⟨0, 0, .memory .expiredLifetime (.address ⟨0, 0⟩) 0⟩ := by
  decide +kernel
#print axioms holder_parameter_checks

/-- `Fill(ref Holder holder) { byte* pointer = stackalloc byte[2];
    holder.Buffer = new ReadOnlySpan<byte>(pointer, 2); }`. `localloc` needs an otherwise empty
    stack, so the pointer waits in a local. -/
private def fill : Method := {
  code := [.ldc_i4 2, .localloc, .stloc 0, .ldarg 0, .ldloc 0, .ldc_i4 2,
    .newobj bytePointerConstructor, .stfld buffer, .ret]
  environment, locals := [.nullRef], localKinds := [.reference], returnsValue := false }

/-- The caller assigns its argument, lets `fill`, method 1, replace it, and reads the length. -/
private def escapes : Method :=
  method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0, .call (Tests.callee 1),
    .ldloca 0, .ldflda buffer, .call byteLength {}, .ret] (links := [(4, .direct 1)])

/-- The callee's buffer would outlive its frame in the caller's struct, so `stfld` in `fill`, at
    its pc 7, fails with an expired lifetime at the caller's field. -/
theorem rejects_callee_buffer :
    (invoke [escapes, fill] 32 0 [view 3] memory).map Prod.snd =
      .error ⟨1, 7, .memory .expiredLifetime (.address ⟨2, 0⟩) spanFieldSize⟩ := by
  decide +kernel
#print axioms rejects_callee_buffer

/-- `stackalloc` into a span local, then into a `Holder` of the same frame. -/
private def ownBuffer : Method := {
  code := [.ldc_i4 2, .localloc, .ldc_i4 2, .newobj bytePointerConstructor, .stloc 1,
    .ldloca 0, .ldloc 1, .stfld buffer, .ldloca 0, .ldflda buffer, .call byteLength {}, .ret]
  environment, locals := [.unmodeled, .nullRef], localKinds := [holderKind, .span 1 false],
  returnsValue := true }

/-- The same buffer assigned to a struct of the frame that allocated it stays readable there. -/
theorem keeps_own_buffer :
    (invoke [ownBuffer] 16 0 [] memory).map Prod.snd = .ok [.scalar (.i32 2)] := by
  decide +kernel
#print axioms keeps_own_buffer

/-- A view produced by CreateSpan can be stored in a read-only field and loaded again. -/
theorem stores_static_span :
    (invoke [keeps] 16 0 [.span (.address ⟨0, 0⟩) 5] memory).map Prod.snd =
      .ok [.scalar (.i32 5)] := by decide +kernel
#print axioms stores_static_span

/-- `MemoryExtensions.SequenceEqual<byte>(ReadOnlySpan<byte>, ReadOnlySpan<byte>)`. -/
private def sequenceEqual : MethodRef := {
  owner := .atom spanMemoryScope "System.MemoryExtensions" .classType,
  name := name!"SequenceEqual", hasThis := false, genericArity := 1,
  returnType := .primitive .boolean, parameters := [byteSpan, byteSpan],
  methodArguments := [.primitive .byte] }

/-- The call resolves to the byte comparison. -/
example : runtimeModel {} .call sequenceEqual = some (.memory (.spanEqual 1)) := by decide

/-- `pair.Left = left; pair.Right = right; return pair.Left.SequenceEqual(pair.Right)`, which
    passes both operands by value, loaded with `ldfld` as the C# compiler emits. -/
private def compares : Method := {
  code := [.ldloca 0, .ldarg 0, .stfld left, .ldloca 0, .ldarg 1, .stfld right,
    .ldloca 0, .ldfld left, .ldloca 0, .ldfld right, .call sequenceEqual {}, .ret]
  environment, locals := [.unmodeled], localKinds := [pairKind], returnsValue := true }

/-- SequenceEqual reads each operand from its own field: views of different bytes compare
    unequal, and views of equal bytes at different addresses compare equal. -/
theorem sequence_equal_reads_both_fields :
    (invoke [compares] 16 0 [view 2, view 2 1] repeating).map Prod.snd =
      .ok [.scalar (.i32 0)] ∧
    (invoke [compares] 16 0 [view 2, view 2 4] repeating).map Prod.snd =
      .ok [.scalar (.i32 1)] := by
  decide +kernel
#print axioms sequence_equal_reads_both_fields

/-- A method that returns at once, whose frames only label the storage the checks below create. -/
private def emptyMethod : Method := { code := [.ret], locals := [], returnsValue := false }

/-- The address of the `Buffer` field of an unassigned `Holder` home owned by the frame
    labelled `activation`, and the memory holding the home. -/
private def holderHome (activation : Nat) (memory : Safety.Memory) :
    ExecutionResult (Reference × Safety.Memory) := do
  let (.structWithSpans _ _ field, _, home) ← makeLocal activation holderKind .unmodeled memory
    | .error .invalidState
  return (field, home)

/-- `inspect` applied to a four-byte zeroed `stackalloc` buffer of a fresh frame, the address of
    the `Buffer` field of an unassigned `Holder` home of the same frame, and the memory. -/
private def withField {α : Type}
    (inspect : ManagedReference → Reference → Safety.Memory → α) : ExecutionResult α := do
  let (frame, entered) ← enterFrame emptyMethod [] { Memory.empty with stackLimit := 16 }
  let (backing, frame, allocated) ← allocateStack entered frame 4 true
  let (field, home) ← holderHome frame.activation allocated
  return inspect backing field home

/-- The first three bytes of `backing` as a read-only byte view. -/
private def bufferView (backing : ManagedReference) : SpanView := ⟨backing, 3, 1, false⟩

/-- A load revalidates the stored view and the field's home, so it faults once either expires. -/
theorem expired_storage :
    withField (fun backing field home => do
      let after ← storeSpanField home field (bufferView backing)
      let .address buffer := backing | .error .nullDereference
      return (loadSpanField after field, loadSpanField (expire after buffer.allocation) field,
        loadSpanField (expire after field.allocation) field)) =
      .ok (.ok (.ok ⟨.address ⟨1, 0⟩, 3, 1, false⟩, .error .expiredLifetime,
        .error .expiredLifetime)) := by
  rfl
#print axioms expired_storage

/-- The field's bytes refuse raw byte access, and an assignment needs write authority over the
    field and a writable receiver. -/
theorem protected_storage :
    withField (fun backing field home =>
      let readOnly := { home with views := home.views.map ({ · with writable := false }) }
      ((read home field 1 1).map fun _ => (), (write home field [0] 1).map fun _ => (),
        (storeSpanField readOnly field (bufferView backing)).map fun _ => (),
        (storeSpanFieldValue 0 1 false [.bufferSpan (bufferView backing),
          .readOnlyReference (.address field)] home).map fun _ => ())) =
      .ok (.error .unsupportedLayout, .error .unsupportedLayout, .error .unwritable,
        .error (.memory .unwritable (.address ⟨2, 0⟩) spanFieldSize)) := by
  rfl
#print axioms protected_storage

/-- A view of another element width or access, or one past its buffer, cannot be assigned, and
    `stfld` refuses an operand of another span type before reaching the field. -/
theorem invalid_values :
    withField (fun backing field home =>
      let view := bufferView backing
      ((storeSpanField home field { view with width := 2 }).map fun _ => (),
        (storeSpanField home field { view with writable := true }).map fun _ => (),
        (storeSpanField home field { view with length := 5 }).map fun _ => (),
        (storeSpanFieldValue 0 1 false [.bufferSpan { view with writable := true },
          .reference (.address field)] home).map fun _ => ())) =
      .ok (.error .unsupportedLayout, .error .unsupportedLayout, .error .outsideAllocation,
        .error .invalidState) := by
  rfl
#print axioms invalid_values

/-- Allocate a buffer before creating its destination in an already suspended caller. -/
private def lateField (own : Bool) : ExecutionResult (Checked Unit) := do
  let (caller, first) ← enterFrame emptyMethod [] { Memory.empty with stackLimit := 16 }
  let (callee, second) ← enterFrame emptyMethod [] first
  let (buffer, _, allocated) ← allocateStack second callee 1 true
  let owner := if own then callee else caller
  let (field, home) ← holderHome owner.activation allocated
  return (storeSpanField home field ⟨buffer, 1, 1, false⟩).map (fun _ => ())

/-- A late home follows the lifetime of its owner, regardless of allocation order. -/
theorem late_field_owner :
    lateField false = .ok (.error .expiredLifetime) ∧ lateField true = .ok (.ok ()) := by
  exact ⟨rfl, rfl⟩
#print axioms late_field_owner

/-- `inspect` applied to the addresses of `Pair.Left` and `Pair.Right` in a home of a fresh
    frame, and the memory once they hold the first and the last three bytes of a zeroed four-byte
    `stackalloc` buffer. -/
private def withPair {α : Type} (inspect : Reference → Reference → Safety.Memory → α) :
    ExecutionResult α := do
  let (frame, entered) ← enterFrame emptyMethod [] { Memory.empty with stackLimit := 16 }
  let (backing, frame, allocated) ← allocateStack entered frame 4 true
  let (.structWithSpans _ _ leftField, _, home) ← makeLocal frame.activation pairKind .unmodeled
    allocated | .error .invalidState
  let .address buffer := backing | .error .invalidState
  let rightField := { leftField with offset := leftField.offset + 16 }
  let stored ← checkedAt backing 0 (storeSpanField home leftField ⟨backing, 3, 1, false⟩)
  let stored ← checkedAt backing 0
    (storeSpanField stored rightField ⟨.address { buffer with offset := 1 }, 3, 1, false⟩)
  return inspect leftField rightField stored

/-- A span operation given field addresses reads each operand from its own field, whatever the
    access of the reference that names it. -/
theorem operands_read_their_fields :
    withPair (fun left right memory => spanFieldOperands memory 2
      [.readOnlyReference (.address right), .reference (.address left)]) =
      .ok (.ok [.bufferSpan ⟨.address ⟨1, 1⟩, 3, 1, false⟩,
        .bufferSpan ⟨.address ⟨1, 0⟩, 3, 1, false⟩]) := by
  rfl
#print axioms operands_read_their_fields

/-- `Unsafe.As<Holder, long>(ref holder)`, which names the span field's first 8 bytes as a word. -/
private def asWord : MethodRef := {
  owner := unsafeOwner, name := name!"As", hasThis := false, genericArity := 2,
  returnType := .byref (.primitive .int64), parameters := [.byref holderType],
  methodArguments := [holderType, .primitive .int64] }

/-- `Unsafe.As<Holder, byte>(ref holder)`, the address of the struct's first byte. -/
private def asByte : MethodRef := {
  owner := unsafeOwner, name := name!"As", hasThis := false, genericArity := 2,
  returnType := .byref (.primitive .byte), parameters := [.byref holderType],
  methodArguments := [holderType, .primitive .byte] }

/-- An `Unsafe` block operation on byte references and a 32-bit count. -/
private def blockOperation (name : MetadataName) (parameters : List TypeExpr) : MethodRef := {
  owner := unsafeOwner, name, hasThis := false, genericArity := 0, returnType := .void,
  parameters := parameters ++ [.primitive .uint32] }

/-- A word load or store through `Unsafe.As<Holder, long>` at the span field's reserved bytes
    faults as an unsupported layout, where the CLR would read or overwrite the view's
    reference. -/
theorem reinterpreted_field_faults :
    (invoke [method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0, .call asWord {}, .ldind .i8,
        .ret]] 16 0 [view 3] memory).map Prod.snd =
      .error ⟨0, 5, .memory .unsupportedLayout (.address ⟨2, 0⟩) 8⟩ ∧
    (invoke [method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0, .call asWord {}, .ldc_i8 0,
        .stind .i8, .ldloca 0, .ldflda buffer, .call byteLength {}, .ret]] 16 0 [view 3]
        memory).map Prod.snd =
      .error ⟨0, 6, .memory .unsupportedLayout (.address ⟨2, 0⟩) 8⟩ := by
  decide +kernel
#print axioms reinterpreted_field_faults

/-- `Unsafe.InitBlockUnaligned(ref byte, byte, uint)`. -/
private def initBlock : MethodRef :=
  blockOperation name!"InitBlockUnaligned" [.byref (.primitive .byte), .primitive .byte]

/-- `Unsafe.CopyBlockUnaligned(ref byte, ref byte, uint)`. -/
private def copyBlock : MethodRef :=
  blockOperation name!"CopyBlockUnaligned" [.byref (.primitive .byte), .byref (.primitive .byte)]

/-- Zeroing a span field's bytes through `Unsafe.As<Holder, byte>`, or copying the struct over
    another one, faults as an unsupported layout, where the CLR would clear or copy the view's
    reference. -/
theorem block_operations_fault :
    (invoke [method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0, .call asByte {}, .ldc_i4 0,
        .ldc_i4 16, .call initBlock {}, .ldloca 0, .ldflda buffer, .call byteLength {}, .ret]]
        16 0 [view 3] memory).map Prod.snd =
      .error ⟨0, 7, .memory .unsupportedLayout (.address ⟨2, 0⟩) 16⟩ ∧
    (invoke [method (locals := 2) [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 1, .ldarg 0,
        .stfld buffer, .ldloca 1, .call asByte {}, .ldloca 0, .call asByte {}, .ldc_i4 24,
        .call copyBlock {}, .ldloca 1, .ldflda buffer, .call byteLength {}, .ret]]
        16 0 [view 3] memory).map Prod.snd =
      .error ⟨0, 11, .memory .unsupportedLayout (.address ⟨2, 0⟩) 24⟩ := by
  decide +kernel
#print axioms block_operations_fault

/-- `Tests::WritableHolder` as a type argument. -/
private def writableHolderType : TypeExpr := .aggregate "Tests::WritableHolder" 3

/-- `Unsafe.As<From, To>(ref value)`, which names a struct's home as another struct type. -/
private def retype (source target : TypeExpr) : MethodRef := {
  owner := unsafeOwner, name := name!"As", hasThis := false, genericArity := 2,
  returnType := .byref target, parameters := [.byref source], methodArguments := [source, target] }

/-- `System.ReadOnlySpan<int>`, the type of `WordHolder.Words`. -/
private def wordSpan : TypeExpr :=
  .apply (.constructor runtimeScope "System.ReadOnlySpan`1") (.primitive .int32)

/-- `System.Span<byte>`, the type of `WritableHolder.Buffer`. -/
private def writableSpan : TypeExpr :=
  .apply (.constructor runtimeScope "System.Span`1") (.primitive .byte)

/-- `WordHolder.Words`. -/
private def words : FieldRef :=
  { owner := .aggregate "Tests::WordHolder" 2, index := 0, type := wordSpan,
    name := name!"Words" }

/-- `WritableHolder.Buffer`. -/
private def writableBuffer : FieldRef :=
  { owner := writableHolderType, index := 0, type := writableSpan, name := name!"Buffer" }

/-- `ReadOnlySpan<byte>.Slice(int)`. -/
private def byteSlice : MethodRef := {
  owner := byteSpan, name := name!"Slice", hasThis := true, genericArity := 0,
  returnType := byteSpan, parameters := [.primitive .int32] }

/-- `Span<byte>.Slice(int)`. -/
private def writableSlice : MethodRef := {
  owner := writableSpan, name := name!"Slice", hasThis := true, genericArity := 0,
  returnType := writableSpan, parameters := [.primitive .int32] }

/-- `Span<byte>.get_Length`. -/
private def writableLength : MethodRef := {
  owner := writableSpan, name := name!"get_Length", hasThis := true, genericArity := 0,
  returnType := .primitive .int32, parameters := [] }

/-- Reassigning a holder changes the target of writes without granting write permission. -/
theorem holder_parameter_writes :
    let item : MethodRef := {
      owner := writableSpan, name := name!"get_Item", hasThis := true, genericArity := 0,
      returnType := .byref (.primitive .byte), parameters := [.primitive .int32] }
    let write : Method := {
      code := [.ldarg 1, .starg 0, .ldarga 0, .ldflda writableBuffer, .ldc_i4 0,
        .call item {}, .ldc_i4 42, .stind .i1, .ldarg 0, .ret]
      environment, locals := [], returnsValue := true
      parameterHomes := [(0, .structWithSpans 24 [⟨0, 1, true⟩])] }
    let value := fun offset => Safety.Value.holder ([], List.replicate 8 (0, true))
      ⟨.address ⟨0, offset⟩, 1, 1, true⟩
    let run := fun backing => (invoke [write] 16 0 [value 0, value 1] backing).map
      fun (after, result) => (read after ⟨0, 0⟩ 2 1, result)
    run { repeating with views := [⟨0, 0, 8, true, true⟩] } = .ok (.ok [0, 42], [value 1]) ∧
      run repeating = .error ⟨0, 7, .memory .unwritable (.address ⟨0, 1⟩) 1⟩ := by
  constructor <;> rfl
#print axioms holder_parameter_writes

/-- The casts and span members below resolve to their models. -/
example : runtimeModel environment .call
      (retype (.aggregate "Tests::WordHolder" 2) holderType) = some (.memory .asRef) ∧
    runtimeModel environment .call byteSlice = some (.memory (.spanSlice 1 false false)) ∧
    runtimeModel environment .call writableLength = some (.memory .spanLength) := by decide

/-- `Unsafe.As<WordHolder, Holder>(ref holder).Buffer.Slice(1)` over a holder of two `int`s. The
    CLR reads the 4-byte span as a byte span and slices one byte. -/
private def wordsAsBytes : Method := {
  code := [.ldloca 0, .ldarg 0, .stfld words, .ldloca 0,
    .call (retype (.aggregate "Tests::WordHolder" 2) holderType) {}, .ldflda buffer, .ldc_i4 1,
    .call byteSlice {}, .ret]
  environment, locals := [.unmodeled], localKinds := [.structWithSpans 24 [⟨0, 4, false⟩]],
  returnsValue := true }

/-- `Unsafe.As<Holder, WritableHolder>(ref holder).Buffer.Length`, a read-only field named
    writable. -/
private def readOnlyAsWritable : Method :=
  method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0,
    .call (retype holderType writableHolderType) {}, .ldflda writableBuffer,
    .call writableLength {}, .ret]

/-- `Unsafe.As<Holder, Pair>(ref holder).Right.Length`, a field where the home has none. -/
private def holderAsPair : Method :=
  method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0,
    .call (retype holderType (.aggregate "Tests::Pair" 1)) {}, .ldflda right, .call byteLength {},
    .ret]

/-- `ldflda` through a struct reinterpreted as another faults when the home's span field has
    another element width or access, or the home has no span field at the declared offset. A span
    operation given the address would read the view at the home's width, so `wordsAsBytes` would
    slice 4 bytes where the CLR slices 1. -/
theorem retyped_field_address_faults :
    (invoke [wordsAsBytes] 16 0 [.bufferSpan ⟨.address ⟨0, 0⟩, 2, 4, false⟩] memory).map
      Prod.snd = .error ⟨0, 5, .memory .unsupportedLayout (.address ⟨2, 0⟩) spanFieldSize⟩ ∧
    (invoke [readOnlyAsWritable] 16 0 [view 3] memory).map Prod.snd =
      .error ⟨0, 5, .memory .unsupportedLayout (.address ⟨2, 0⟩) spanFieldSize⟩ ∧
    (invoke [holderAsPair] 16 0 [view 3] memory).map Prod.snd =
      .error ⟨0, 5, .memory .unsupportedLayout (.address ⟨2, 16⟩) spanFieldSize⟩ := by
  decide +kernel
#print axioms retyped_field_address_faults

/-- `WordHolder`'s address passed straight to `ReadOnlySpan<byte>.Slice(1)`, as hand-written IL
    may do; the CLR reads the holder's span as a byte span and slices one byte. -/
private def holderAsByteSpan : Method := {
  code := [.ldloca 0, .ldarg 0, .stfld words, .ldloca 0, .ldc_i4 1, .call byteSlice {}, .ret]
  environment, locals := [.unmodeled], localKinds := [.structWithSpans 24 [⟨0, 4, false⟩]],
  returnsValue := true }

/-- A `ReadOnlySpan<int>` local's address passed to `ReadOnlySpan<byte>.Slice(1)`. -/
private def wordLocalAsByteSpan : Method := {
  code := [.ldarg 0, .stloc 0, .ldloca 0, .ldc_i4 1, .call byteSlice {}, .ret]
  environment, locals := [.nullRef], localKinds := [.span 4 false], returnsValue := true }

/-- `Slice` faults when its receiver, a struct home's span field or a span local, holds a view of
    another element width or access than the call's span type, since the slice would advance by
    the wrong width or grant writes; the same receivers of the call's own type slice by one byte. -/
theorem retyped_slice_receiver_faults :
    (invoke [holderAsByteSpan] 16 0 [.bufferSpan ⟨.address ⟨0, 0⟩, 2, 4, false⟩] memory).map
      Prod.snd = .error ⟨0, 5, .invalidState⟩ ∧
    (invoke [wordLocalAsByteSpan] 16 0 [.bufferSpan ⟨.address ⟨0, 0⟩, 2, 4, false⟩] memory).map
      Prod.snd = .error ⟨0, 4, .invalidState⟩ ∧
    (invoke [method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0, .ldc_i4 1,
      .call writableSlice {}, .ret]] 16 0 [view 3] memory).map Prod.snd =
      .error ⟨0, 5, .invalidState⟩ ∧
    (invoke [method [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0, .ldc_i4 1, .call byteSlice {},
      .ret]] 16 0 [view 3] memory).map Prod.snd = .ok [view 2 1] ∧
    (invoke [{ wordLocalAsByteSpan with localKinds := [.span 1 false] }] 16 0 [view 3]
      memory).map Prod.snd = .ok [view 2 1] := by
  decide +kernel
#print axioms retyped_slice_receiver_faults

/-- Gate comparison keeps each span field's element width and access, its place among the
    struct's fields and the span marker of a local, so two programs that differ only there do
    not compare equal. -/
theorem gate_keeps_span_fields :
    let normalized := fun (fields : List RawField) =>
      (GateComparison.normLayoutEnvironment []
        { rawLayouts := [{ holder with fields }], layouts := environment.layouts }).rawLayouts
    normalized holder.fields ≠ normalized [{ type := .span 1 true }, { type := .signed32 }] ∧
    normalized holder.fields ≠
      normalized [{ type := .signed64 }, { type := .signed64 }, { type := .signed32 }] ∧
    GateComparison.normMethod [] [] 1 (method [.ret]) ≠
      GateComparison.normMethod [] [] 1 { method [.ret] with localKinds := [.aggregate 24] } := by
  decide +kernel
#print axioms gate_keeps_span_fields

/-- A callee stores its own `stackalloc` buffer into the caller's home labelled `label`, built in
    memory whose counter is still 1, the activation the callee then receives. -/
private def calleeStoresIntoCaller (label : Nat) :
    ExecutionResult (Checked Unit × Safety.Memory) := do
  let empty : Method := { code := [.ret], locals := [], returnsValue := false }
  let (.structWithSpans _ _ field, _, home) ← makeLocal label holderKind .unmodeled
    { Memory.empty with stackLimit := 16 } | .error .invalidState
  let (callee, entered) ← enterFrame empty [] home
  let (buffer, _, allocated) ← allocateStack entered callee 1 true
  return ((storeSpanField allocated field ⟨buffer, 1, 1, false⟩).map (fun _ => ()), home)

/-- A caller home labelled 1 at counter 1 accepts the callee's buffer, which expires when the
    callee returns; a home labelled 0 rejects it. -/
theorem callee_store_follows_home_label :
    (calleeStoresIntoCaller 1).map Prod.fst = .ok (.ok ()) ∧
      (calleeStoresIntoCaller 0).map Prod.fst = .ok (.error .expiredLifetime) :=
  ⟨rfl, rfl⟩
#print axioms callee_store_follows_home_label

/-- The caller memory that accepts the dangling store is not well formed: its home carries a
    label the counter has not passed. -/
theorem unissued_caller_home_unformed {memory : Safety.Memory}
    (built : (calleeStoresIntoCaller 1).map Prod.snd = .ok memory) : ¬ memory.WellFormed := by
  intro formed
  cases built
  exact absurd (formed.frameLabels 0 1 rfl) (by decide)
#print axioms unissued_caller_home_unformed

/-- A callee's frame buffer is newer than every frame home of a well-formed caller, so the
    store that would leave a caller's span field dangling after the callee returns faults. -/
theorem callee_buffer_rejected_by_caller_home {caller later entered : Safety.Memory}
    {body : CIL.Method} {args : List Safety.Value} {frame : Safety.Frame}
    (formed : caller.WellFormed)
    (entry : enterFrame body args caller = .ok (frame, entered))
    {id : AllocationId} {home backing : Allocation} {owner : Nat}
    (found : caller.allocations id = some home) (owned : home.kind = .frame owner)
    {view : SpanView} {reference : Reference} (validated : view.validate later = .ok ())
    (address : view.reference = .address reference)
    (live : liveAllocation later reference.allocation = .ok backing)
    (calleeOwned : backing.kind = .frame frame.activation) :
    spanFieldLifetime home later view = .error .expiredLifetime := by
  have older : owner < frame.activation := by
    rw [enterFrame_activation entry]
    exact formed.frameLabels id owner (Safety.Memory.frameLabel_eq_some.mpr ⟨home, found, owned⟩)
  simp [spanFieldLifetime, validated, address, live, calleeOwned, owned,
    Nat.not_le.mpr older, Bind.bind, Except.bind]
#print axioms callee_buffer_rejected_by_caller_home

/-- `struct Raw { ulong A, B, C; }`: 24 reference-free bytes, the size of a `Holder`. -/
private def raw : RawLayout := {
  identity := "Tests::Raw", explicit := false, packing := 0, declaredSize := 0,
  fields := [{ type := .unsigned64 }, { type := .unsigned64 }, { type := .unsigned64 }] }

/-- `environment` with `Raw` as layout 4. -/
private def withRaw : LayoutEnvironment := {
  rawLayouts := environment.rawLayouts ++ [raw],
  layouts :=
    environment.layouts.push ⟨⟨24, [⟨0, 8, false⟩, ⟨8, 8, false⟩, ⟨16, 8, false⟩]⟩, 8, []⟩ }

/-- The extractor's layout table for these structs and `Raw` is the one `computeLayouts`
    derives. -/
example : LayoutsValid withRaw.rawLayouts withRaw.layouts .scalar := by decide

/-- `Tests::Raw` as a type argument. -/
private def rawType : TypeExpr := .aggregate "Tests::Raw" 4

/-- `Unsafe.ReadUnaligned<T>(ref byte)`. -/
private def readUnaligned (element : TypeExpr) : MethodRef := {
  owner := unsafeOwner, name := name!"ReadUnaligned", hasThis := false, genericArity := 1,
  returnType := element, parameters := [.byref (.primitive .byte)], methodArguments := [element] }

/-- `Unsafe.WriteUnaligned<T>(ref byte, T)`. -/
private def writeUnaligned (element : TypeExpr) : MethodRef := {
  owner := unsafeOwner, name := name!"WriteUnaligned", hasThis := false, genericArity := 1,
  returnType := .void, parameters := [.byref (.primitive .byte), element],
  methodArguments := [element] }

/-- `Unsafe.BitCast<TFrom, TTo>(TFrom)`. -/
private def bitCast (source target : TypeExpr) : MethodRef := {
  owner := unsafeOwner, name := name!"BitCast", hasThis := false, genericArity := 2,
  returnType := target, parameters := [source], methodArguments := [source, target] }

/-- `MemoryMarshal.Read<T>(ReadOnlySpan<byte>)`. -/
private def marshalRead (element : TypeExpr) : MethodRef := {
  owner := .atom runtimeScope "System.Runtime.InteropServices.MemoryMarshal" .classType,
  name := name!"Read", hasThis := false, genericArity := 1, returnType := element,
  parameters := [.apply (.constructor runtimeScope "System.ReadOnlySpan`1") (.primitive .byte)],
  methodArguments := [element] }

/-- A `Holder` read from or written to ordinary bytes, or cast to or from them, would carry a
    span reference as plain bytes, so none of these calls has a model; `Raw` keeps its
    transfers and casts. -/
theorem holder_snapshots_refused :
    runtimeModel withRaw .call (readUnaligned holderType) = none ∧
    runtimeModel withRaw .call (marshalRead holderType) = none ∧
    runtimeModel withRaw .call (marshalRead rawType) =
      some (.memory (.marshalRead (.snapshot (.aggregate 24)) false)) ∧
    runtimeModel withRaw .call (writeUnaligned holderType) = none ∧
    runtimeModel withRaw .call (bitCast holderType rawType) = none ∧
    runtimeModel withRaw .call (bitCast rawType holderType) = none ∧
    runtimeModel withRaw .call (readUnaligned rawType) =
      some (.typedTransfer (.snapshot (.aggregate 24)) false) ∧
    runtimeModel withRaw .call (bitCast rawType rawType) =
      some (.memory (.bitcastValue (.aggregate 24) (.aggregate 24))) := by
  decide
#print axioms holder_snapshots_refused

/-- One live, writable 24-byte caller allocation of initialized bytes `1, 2, ..., 24`. -/
private def rawBytes : Safety.Memory := { Memory.empty with
  allocations := fun identity => if identity == 0 then
    some ⟨.callerStack, ⟨24, 1, []⟩, true, [24]⟩ else none
  nextIdentity := 1
  stackLimit := 64
  cells := fun identity offset =>
    if identity == 0 then ⟨BitVec.ofNat 8 (offset + 1), true⟩ else ⟨0, false⟩
  views := [⟨0, 0, 24, true, true⟩] }

/-- `return Unsafe.BitCast<Holder, Raw>(Unsafe.ReadUnaligned<Holder>(ref bytes))`. -/
private def forgingCode : List Instruction :=
  [.ldarg 0, .call (readUnaligned holderType) {}, .call (bitCast holderType rawType) {}, .ret]

/-- Reading a `Holder` out of ordinary bytes stops at the unmodelled call. -/
theorem forged_holder_faults :
    (invoke [{ code := forgingCode, environment := withRaw, locals := [], localKinds := [],
               returnsValue := true }] 16 0 [.reference (.address ⟨0, 0⟩)] rawBytes).map
      Prod.snd = .error ⟨0, 1, unlinkedCall⟩ := by
  decide +kernel
#print axioms forged_holder_faults

/-- `Holder(int)` and `Raw(int)`. -/
private def constructor (owner : TypeExpr) : MethodRef := {
  owner, name := name!".ctor", hasThis := true, genericArity := 0, returnType := .void,
  parameters := [.primitive .int32] }

/-- `return new T(5)`, whose `newobj` links constructor 1 and a 24-byte temporary. -/
private def constructs (owner : TypeExpr) : Method := {
  code := [.ldc_i4 5, .newobj (constructor owner), .ret], environment := withRaw,
  links := [(1, .aggregate 1 24)], locals := [], localKinds := [], returnsValue := true }

/-- A `newobj` temporary is an ordinary byte home that the constructor may fill through
    `Unsafe.As` and that is returned by value, so the layout check refuses the link for
    `Holder` and keeps it for the reference-free `Raw` of the same size. -/
theorem rejects_constructed_holder :
    validateLayoutUse withRaw.rawLayouts withRaw.layouts (constructs holderType) (.size 1 0) =
      false ∧
    validateLayoutUse withRaw.rawLayouts withRaw.layouts (constructs rawType) (.size 1 4) =
      true := by
  decide
#print axioms rejects_constructed_holder

/-- The emitted local and constructor link must agree with the same computed field. -/
theorem checked_holder_links :
    let valid := fun field =>
      let body := { constructs holderType with links := [(1, .holder 1 24 field)] }
      validateLayoutUse withRaw.rawLayouts withRaw.layouts body (.size 1 0)
    let single := method [.ldloc 0, .ret]
    let multiple := { single with localKinds := [pairKind] }
    storageKind withRaw.layouts (.field (.aggregate 0)) = some holderKind ∧
    validateLayoutUse withRaw.rawLayouts withRaw.layouts single (.local 0 0) = true ∧
    validateLayoutUse withRaw.rawLayouts withRaw.layouts multiple (.local 0 1) = false ∧
    valid ⟨0, 1, false⟩ = true ∧ valid ⟨8, 1, false⟩ = false ∧
    valid ⟨0, 4, false⟩ = false ∧ valid ⟨0, 1, true⟩ = false := by
  decide
#print axioms checked_holder_links

/-- A parameter home must reserve the exact field and size of a single-span layout. -/
theorem checked_holder_parameters :
    let valid := fun kind layout =>
      let body := { replaceParameter with parameterHomes := [(0, kind)] }
      validateLayoutUse environment.rawLayouts environment.layouts body (.parameter 0 layout)
    valid holderKind 0 ∧ ¬ valid pairKind 1 ∧ ¬ valid (.aggregate 24) 0 ∧
      ¬ valid holderKind 2 ∧ ¬ valid holderKind 3 ∧
      ¬ valid (.structWithSpans 24 [⟨8, 1, false⟩]) 0 ∧
      ¬ valid (.structWithSpans 32 [⟨0, 1, false⟩]) 0 := by
  decide +kernel
#print axioms checked_holder_parameters

/-- A static method whose only instruction is the object opcode `opcode` over `type`. -/
private def objectSite (opcode : Nat) (type : TypeExpr) : RawMethod :=
  { token := 0, owner := "", hasThis := false, explicitThis := false, callingConvention := 0,
    attributes := 0, implementation := 0, returnType := .void, parameters := [], locals := [],
    initLocals := true, maxStack := 2, genericParameters := [],
    code := [⟨0, opcode, .type type⟩] }

/-- One instruction against `withRaw`; object admission reads only the raw site and the
    layouts. -/
private def objectMethod : Method :=
  { code := [.nop], environment := withRaw, locals := [], localKinds := [],
    returnsValue := false }

/-- A holder supports a typed load and a size query. Clearing or copying the reference bytes
    with object instructions is refused. -/
theorem holder_object_operands :
    let admitted := fun opcode type =>
      decide (ObjectOperandsValid (objectSite opcode type) [true] objectMethod)
    [0x70, 0x81, 0xfe15].all (fun opcode => !admitted opcode holderType) &&
      admitted 0x71 holderType &&
      [0x70, 0x71, 0x81, 0xfe15, 0xfe1c].all (fun opcode => admitted opcode rawType) &&
      admitted 0xfe1c holderType := by
  decide +kernel
#print axioms holder_object_operands

section
open CIL.Safety

/-- Symbolic stepping of `ldflda` of a span field forms the field's address once the home
    records the field's declared type, and keeps a writable receiver writable. -/
theorem span_address_steps (frame : Safety.Frame) (memory : Safety.Memory)
    (source field : Reference) (rest : List Safety.Value)
    (added : add memory source 1 0 = .ok field)
    (typed : spanFieldTyped memory field 1 false = .ok ()) :
    step (method []) (.ldflda buffer) 0 [] frame (.reference (.address source) :: rest) memory =
      .ok (.next 1 (.reference (.address field) :: rest) frame memory) := by
  have shape : (method []).fieldShape buffer = .span 0 1 false := by decide
  cil_checked_step [shape, spanFieldReference, spanFieldAddress, added, typed]
#print axioms span_address_steps

/-- A read-only receiver yields a read-only span field address. -/
theorem span_address_readonly (frame : Safety.Frame) (memory : Safety.Memory)
    (source field : Reference) (rest : List Safety.Value)
    (added : add memory source 1 0 = .ok field)
    (typed : spanFieldTyped memory field 1 false = .ok ()) :
    step (method []) (.ldflda buffer) 0 [] frame (.readOnlyReference (.address source) :: rest)
        memory =
      .ok (.next 1 (.readOnlyReference (.address field) :: rest) frame memory) := by
  have shape : (method []).fieldShape buffer = .span 0 1 false := by decide
  cil_checked_step [shape, spanFieldReference, spanFieldAddress, added, typed]
#print axioms span_address_readonly
end

end Tests.SpanFields
