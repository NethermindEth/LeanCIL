import CIL.Safety.SpanFieldLoads
import CIL.Safety.SymbolicExecution
import Tests.Support

/-!
# Span field steps

A `ref struct Holder { ReadOnlySpan<byte> Buffer; int Tag; }` local, over symbolic memory.
The stepping tactics take `stfld`, `ldflda` and `ldfld` of `Buffer` by the field's checked shape.
They read the field's address and the result of the checked span-field operation there.
The assignment is confined to the field's 16 bytes, and a write to `Tag` keeps the view it loads.
-/

namespace Tests.SpanFieldSteps

open CIL CIL.Extraction CIL.Safety

/-- `System.ReadOnlySpan<byte>`, the type of `Holder.Buffer`. -/
def byteSpan : TypeExpr :=
  .apply (.constructor runtimeScope "System.ReadOnlySpan`1") (.primitive .byte)

/-- `ref struct Holder { ReadOnlySpan<byte> Buffer; int Tag; }`: the span at offset 0 and the int
    at offset 16 in 24 bytes. -/
def holder : RawLayout := {
  identity := "Tests::Holder", explicit := false, byRefLike := true, packing := 0,
  declaredSize := 0, fields := [{ type := .span 1 false }, { type := .signed32 }] }

/-- The layout of `Holder`. -/
def environment : LayoutEnvironment := {
  rawLayouts := [holder],
  layouts := #[⟨⟨24, [⟨0, 16, false⟩, ⟨16, 4, false⟩]⟩, 8, [⟨0, 1, false⟩]⟩] }

/-- `Holder.Buffer`. -/
def buffer : FieldRef :=
  { owner := .aggregate "Tests::Holder" 0, index := 0, type := byteSpan, name := name!"Buffer" }

/-- `holder.Buffer = argument; ref var field = ref holder.Buffer; return holder.Buffer;` -/
def keeps : Method := {
  code := [.ldloca 0, .ldarg 0, .stfld buffer, .ldloca 0, .ldflda buffer, .pop, .ldloca 0,
    .ldfld buffer, .ret],
  environment, returnsValue := true, locals := [.unmodeled],
  localKinds := [.structWithSpans 24 [⟨0, 1, false⟩]] }

/-- `stfld` assigns the view through the field's address. -/
theorem stores (frame : Frame) (memory stored : Safety.Memory) (view : SpanView)
    (receiver address : Reference) (rest : List Safety.Value) (width : view.width = 1)
    (access : view.writable = false)
    (located : add memory receiver 1 (BitVec.ofNat 64 0) = .ok address)
    (assigned : storeSpanField memory address view = .ok stored) :
    step keeps (.stfld buffer) 2 [] frame
      (.bufferSpan view :: .reference (.address receiver) :: rest) memory =
      .ok (.next 3 rest frame stored) := by
  cil_checked_step [width, access, located, assigned]
#print axioms stores

/-- `ldflda` pushes the field's address once the home records its type. -/
theorem addresses (frame : Frame) (memory : Safety.Memory) (receiver address : Reference)
    (rest : List Safety.Value)
    (located : add memory receiver 1 (BitVec.ofNat 64 0) = .ok address)
    (typed : spanFieldTyped memory address 1 false = .ok ()) :
    step keeps (.ldflda buffer) 4 [] frame (.reference (.address receiver) :: rest) memory =
      .ok (.next 5 (.reference (.address address) :: rest) frame memory) := by
  cil_checked_step [located, typed]
#print axioms addresses

/-- `ldfld` pushes the view the field holds. -/
theorem loads (frame : Frame) (memory : Safety.Memory) (view : SpanView)
    (receiver address : Reference) (rest : List Safety.Value) (width : view.width = 1)
    (access : view.writable = false)
    (located : add memory receiver 1 (BitVec.ofNat 64 0) = .ok address)
    (loaded : loadSpanField memory address = .ok view) :
    step keeps (.ldfld buffer) 7 [] frame (.reference (.address receiver) :: rest) memory =
      .ok (.next 8 (.bufferSpan view :: rest) frame memory) := by
  cil_checked_step [width, access, located, loaded]
#print axioms loads

/-- A read-only receiver also loads the stored view from the checked address. -/
theorem loads_read_only (frame : Frame) (memory : Safety.Memory) (view : SpanView)
    (receiver address : Reference) (rest : List Safety.Value) (width : view.width = 1)
    (access : view.writable = false)
    (located : add memory receiver 1 (BitVec.ofNat 64 0) = .ok address)
    (loaded : loadSpanField memory address = .ok view) :
    step keeps (.ldfld buffer) 7 [] frame (.readOnlyReference (.address receiver) :: rest) memory =
      .ok (.next 8 (.bufferSpan view :: rest) frame memory) := by
  cil_checked_step [width, access, located, loaded]
#print axioms loads_read_only

/-- The assignment changes nothing outside the field's 16 bytes. -/
theorem assignment_confined (memory stored : Safety.Memory) (view : SpanView)
    (address : Reference) (assigned : storeSpanField memory address view = .ok stored) :
    Confined [(address, spanFieldSize)] memory stored :=
  storeSpanField_confined assigned (List.mem_singleton_self _)
#print axioms assignment_confined

/-- Even the entry for the field's own allocation stays unchanged in the collection table. -/
theorem assignment_preserves_collections (memory stored : Safety.Memory) (view : SpanView)
    (address : Reference) (assigned : storeSpanField memory address view = .ok stored) :
    stored.collections = memory.collections := by
  obtain ⟨_, rfl⟩ := storeSpanField_ok assigned
  rfl
#print axioms assignment_preserves_collections

/-- A write to `Tag` keeps the view `Buffer` loads, typed at its declaration. -/
theorem buffer_survives_tag (memory written : Safety.Memory) (view : SpanView) (field : Reference)
    (loaded : loadSpanField memory field = .ok view)
    (tagged : write memory (field.element 1 16) (numberBytes 7 4) 1 = .ok written) :
    loadSpanField written field = .ok view ∧
      spanFieldTyped written field view.width view.writable = .ok () := by
  have kept := loadSpanField_after_write loaded tagged
    (Or.inr (Or.inl (by simp [spanFieldSize])))
  exact ⟨kept, (spanFieldTyped_of_load kept).2⟩
#print axioms buffer_survives_tag

end Tests.SpanFieldSteps
