import CIL.Safety.ExecutionInvariants
import Tests.Support

/-! # Span fields of byref-like structs

A `Holder` local reserves its read-only byte span field `Buffer` in the struct home. These programs
pin what the interpreter does with it: `stfld` keeps the assigned view, `ldflda` hands the field to
`get_Length`, which reads the view the field holds, and `ldfld` loads it as a span value. A
callee's `localloc` buffer dies before its caller's struct, so assigning it to the caller's field
fails at the store, while the callee may keep it in a struct of its own. -/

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

/-- The layouts every method below shares. -/
private def environment : LayoutEnvironment := {
  rawLayouts := [holder],
  layouts := #[⟨⟨24, [⟨0, 16, false⟩, ⟨16, 4, false⟩]⟩, 8, [⟨0, 1, false⟩]⟩] }

/-- The extractor's layout table for `Holder` is the one `computeLayouts` derives. -/
example : LayoutsValid [holder] environment.layouts .scalar := by decide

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

/-- `Holder.Buffer`. -/
private def buffer : FieldRef :=
  { owner := .aggregate "Tests::Holder" 0, index := 0, type := byteSpan, name := name!"Buffer" }

/-- The local kind of a `Holder`. -/
private def holderKind : LocalKind := .structWithSpans 24 [⟨0, 1, false⟩]

/-- `Buffer` resolves to its reserved slot, not to bytes. -/
example : environment.fieldShape buffer = .span 0 1 false := by decide

/-- One live 8-byte caller allocation holding the bytes an argument view names. -/
private def memory : Safety.Memory := { Memory.empty with
  allocations := fun identity => if identity == 0 then
    some ⟨.callerStack, ⟨8, 1, []⟩, true, [8]⟩ else none
  nextIdentity := 1
  stackLimit := 64 }

/-- A read-only view of the first `length` bytes of allocation 0. -/
private def view (length : Nat) : Safety.Value :=
  .bufferSpan ⟨.address ⟨0, 0⟩, length, 1, false⟩

/-- A method of `Holder` locals over `environment`. -/
private def method (code : List Instruction) (locals : Nat := 1)
    (links : List (Nat × Link) := []) (returnsValue : Bool := true) : Method := {
  code, environment, links, returnsValue,
  locals := List.replicate locals .unmodeled, localKinds := List.replicate locals holderKind }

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
    ((invoke [method [.ldloca 0, .ldflda buffer, .call byteLength {}, .ret]] 16 0 [view 3]
      memory).map Prod.snd).toOption = none := by
  decide +kernel
#print axioms unassigned_faults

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

/-- SequenceEqual reads both span operands through their field addresses. -/
theorem equal_reads_both_fields (width : Nat) : spanFieldOperandCount (.spanEqual width) = 2 := rfl
#print axioms equal_reads_both_fields

/-- Allocate a buffer before creating its destination in an already suspended caller. -/
private def lateField (own : Bool) : ExecutionResult (Checked Unit) := do
  let empty : Method := { code := [.ret], locals := [], returnsValue := false }
  let (caller, first) ← enterFrame empty [] { Memory.empty with stackLimit := 16 }
  let (callee, second) ← enterFrame empty [] first
  let (buffer, _, allocated) ← allocateStack second callee 1 true
  let owner := if own then callee else caller
  let (.structWithSpans _ _ field, _, home) ← makeLocal owner.activation holderKind
    .unmodeled allocated | .error .invalidState
  return (storeSpanField home field ⟨buffer, 1, 1, false⟩).map (fun _ => ())

/-- A late home follows the lifetime of its owner, regardless of allocation order. -/
theorem late_field_owner :
    lateField false = .ok (.error .expiredLifetime) ∧ lateField true = .ok (.ok ()) := by
  exact ⟨rfl, rfl⟩
#print axioms late_field_owner

end Tests.SpanFields
