import CIL.Safety.FixtureMemory
import CIL.Safety.MethodContract

/-!
# Fixture witness memory tests

Verifies `CIL/Safety/FixtureMemory.lean`: `fixtureMemory`, `bufferMemory`, `memoryOfAllocations`,
`validCall_of_check`, and `FixtureCallable` cover uniform buffers, per-buffer sizes, offsets,
alignment-8 access, read-only and write-only views, uninitialized outputs, symbolic payloads, and
concrete `MethodContract.Refuted` witnesses.
-/

namespace Tests.FixtureMemory
open CIL CIL.Safety

private def sampleWord8 : List (BitVec 8) :=
  numberBytes (0x0102030405060708#64).toNat 8

private def sampleWord32 : List (BitVec 8) :=
  (List.range 32).map (BitVec.ofNat 8)

private def shortBytes : List (BitVec 8) := [1#8, 2#8, 3#8]

private def sampleStatic : CIL.StaticDescriptor := {
  identity := 42
  field := {
    owner := .atom "Test" "Statics" .classType
    name := name!"Mask"
    index := 0
    type := .primitive .byte }
  alignment := 8
  bytes := List.replicate 8 0x55#8 }

/-- `fixtureMemory` reads exact buffers at both 8-byte and 32-byte widths, zero-pads short
    buffers, and supports zero-width sentinel access. -/
theorem fixtureMemory_widths_and_reads :
    read (fixtureMemory 8 [sampleWord8]) (fixtureRef 0) 8 1 = .ok sampleWord8 ∧
    read (fixtureMemory 32 [sampleWord32, shortBytes]) (fixtureRef 0) 32 1 = .ok sampleWord32 ∧
    read (fixtureMemory 32 [sampleWord32, shortBytes]) (fixtureRef 1) 4 1 =
      .ok [1#8, 2#8, 3#8, 0#8] ∧
    access (fixtureMemory 0 [[]]) (fixtureRef 0) 0 1 true = .ok () := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fixtureMemory_read_exact 8 [sampleWord8] 0 sampleWord8 rfl (by decide)
  · exact fixtureMemory_read_exact 32 [sampleWord32, shortBytes] 0 sampleWord32 rfl (by decide)
  · exact fixtureMemory_read 32 [sampleWord32, shortBytes] (fixtureRef 1) 4
  · exact fixtureMemory_access 0 [[]] (fixtureRef 0) 0 true

#print axioms fixtureMemory_widths_and_reads

/-- `fixtureMemory_call` builds `FixtureCallable` in one step with default decidable checks for
    concrete views and compatible static descriptors. -/
theorem fixtureMemory_call_builds_bundle :
    FixtureCallable (fixtureMemory 32 [sampleWord32, sampleWord32])
      [fixtureView 32 0, ⟨fixtureRef 0, 8⟩] [fixtureView 32 1] [sampleStatic] :=
  fixtureMemory_call 32 [sampleWord32, sampleWord32]
    [fixtureView 32 0, ⟨fixtureRef 0, 8⟩] [fixtureView 32 1] [sampleStatic]

#print axioms fixtureMemory_call_builds_bundle

/-- Safety-fixture buffer layout: read-only 32-byte view at offset 8 inside a 40-byte
    alignment-8 allocation, plus an uninitialized write-only 32-byte output buffer at
    alignment 8. -/
private abbrev safetyBuffers (inputBytes : List (BitVec 8)) : List FixtureBuffer :=
  [ { size := 40, alignment := 8, viewStart := 8, viewLength := 32,
      bytes := some inputBytes, readable := true, writable := false },
    { size := 32, alignment := 8, bytes := none, readable := false, writable := true } ]

/-- `bufferMemory` handles a read-only 32-byte view inside a 40-byte alignment-8 allocation and
    an uninitialized write-only output buffer, supporting alignment-8 access and exact reads even
    for symbolic payloads while rejecting writes to read-only views, reads of uninitialized
    outputs and misaligned accesses. -/
theorem bufferMemory_safety_fixture :
    FixtureCallable (bufferMemory (safetyBuffers sampleWord32))
      [⟨⟨0, 8⟩, 32⟩] [⟨⟨1, 0⟩, 32⟩] [sampleStatic] ∧
    read (bufferMemory (safetyBuffers sampleWord32)) ⟨0, 8⟩ 32 8 = .ok sampleWord32 ∧
    access (bufferMemory (safetyBuffers sampleWord32)) ⟨1, 0⟩ 32 8 true = .ok () ∧
    access (bufferMemory (safetyBuffers sampleWord32)) ⟨0, 8⟩ 8 8 true = .error .unwritable ∧
    access (bufferMemory (safetyBuffers sampleWord32)) ⟨0, 12⟩ 8 8 false = .error .alignment ∧
    read (bufferMemory (safetyBuffers sampleWord32)) ⟨1, 0⟩ 8 8 = .error .unreadable ∧
    read (bufferMemory
      [{ size := 32, alignment := 8, bytes := none, readable := true, writable := true }])
      ⟨0, 0⟩ 8 8 = .error .uninitialized := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bufferMemory_call (safetyBuffers sampleWord32)
      [⟨⟨0, 8⟩, 32⟩] [⟨⟨1, 0⟩, 32⟩] [sampleStatic]
  · exact bufferMemory_read_exact (safetyBuffers sampleWord32) 0
      { size := 40, alignment := 8, viewStart := 8, viewLength := 32,
        bytes := some sampleWord32, readable := true, writable := false }
      sampleWord32 8 rfl rfl (by decide)
  · exact bufferMemory_access (safetyBuffers sampleWord32) ⟨1, 0⟩ 32 8 true
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms bufferMemory_safety_fixture

/-- `bufferMemory_validCall` and `bufferMemory_read_exact` discharge automatically even when the
    input byte payload is a free variable, because metadata checks never inspect byte contents. -/
theorem bufferMemory_symbolic_payload (payload : List (BitVec 8)) (hLen : payload.length = 32) :
    ValidCall (bufferMemory (safetyBuffers payload)) [⟨⟨0, 8⟩, 32⟩] [⟨⟨1, 0⟩, 32⟩] ∧
    read (bufferMemory (safetyBuffers payload)) ⟨0, 8⟩ 32 8 = .ok payload := by
  refine ⟨?_, ?_⟩
  · exact bufferMemory_validCall (safetyBuffers payload) [⟨⟨0, 8⟩, 32⟩] [⟨⟨1, 0⟩, 32⟩]
  · exact bufferMemory_read_exact (safetyBuffers payload) 0
      { size := 40, alignment := 8, viewStart := 8, viewLength := 32,
        bytes := some payload, readable := true, writable := false }
      payload 8 rfl rfl hLen

#print axioms bufferMemory_symbolic_payload

/-- `memoryOfAllocations_call` discharges `FixtureCallable` via `validCall_of_check` for arbitrary
    allocations and multiple views sharing one allocation. -/
theorem memoryOfAllocations_shared_allocation :
    let allocs : List Allocation :=
      [ ⟨.callerStack, ⟨64, 8, []⟩, true, [32, 64]⟩ ]
    let views : List View :=
      [ ⟨0, 0, 32, true, false⟩, ⟨0, 32, 32, false, true⟩ ]
    let cells : AllocationId → Nat → Cell := fun _ offset =>
      if offset < 32 then ⟨sampleWord32.getD offset 0, true⟩ else ⟨0, false⟩
    FixtureCallable (memoryOfAllocations allocs views cells)
      [⟨⟨0, 0⟩, 32⟩] [⟨⟨0, 32⟩, 32⟩] [sampleStatic] :=
  memoryOfAllocations_call
    [ ⟨.callerStack, ⟨64, 8, []⟩, true, [32, 64]⟩ ]
    [ ⟨0, 0, 32, true, false⟩, ⟨0, 32, 32, false, true⟩ ]
    (fun _ offset => if offset < 32 then ⟨sampleWord32.getD offset 0, true⟩ else ⟨0, false⟩)
    [⟨⟨0, 0⟩, 32⟩] [⟨⟨0, 32⟩, 32⟩] [sampleStatic]

#print axioms memoryOfAllocations_shared_allocation

/-- A buggy method that subtracts instead of adding two 64-bit values loaded from caller buffers. -/
@[cil_code] private def wrongAddMethod : CIL.Method := {
  code := [.ldarg 0, .ldind .i8, .ldarg 1, .ldind .i8, .sub, .ret]
  locals := [], localKinds := [], returnsValue := true }

/-- Contract expecting the sum of two 8-byte caller buffers with a valid static world. -/
private def addBuffersContract :
    MethodContract (Reference × Reference) CIL.W64 where
  args input := [.reference (.address input.1), .reference (.address input.2)]
  results out := [.scalar (.i64 out)]
  pre input memory :=
    ValidCall memory [⟨input.1, 8⟩, ⟨input.2, 8⟩] [] ∧
    StaticWorldValid [sampleStatic] memory
  footprint _ := []
  post input initial _ out :=
    ∀ a b : CIL.W64,
      read initial input.1 8 1 = .ok (numberBytes a.toNat 8) →
      read initial input.2 8 1 = .ok (numberBytes b.toNat 8) →
      out = a + b

/-- `fixtureMemory` and `fixtureMemory_call` build a concrete `MethodContract.Refuted` witness via
    `invoke_ok_observation_unique` and `decide +kernel`. -/
theorem wrongAddMethod_refuted_by_fixtureMemory :
    addBuffersContract.Refuted [wrongAddMethod] 0 := by
  let aBytes := numberBytes (5#64).toNat 8
  let bBytes := numberBytes (3#64).toNat 8
  let witnessMem := fixtureMemory 8 [aBytes, bBytes]
  let callable := fixtureMemory_call 8 [aBytes, bBytes]
    [fixtureView 8 0, fixtureView 8 1] [] [sampleStatic]
  have ran :
      (invoke [wrongAddMethod] 20 0
        (addBuffersContract.args (fixtureRef 0, fixtureRef 1)) witnessMem).map Prod.snd =
      .ok [.scalar (.i64 2#64)] := by
    decide +kernel
  cases hInvoke :
      invoke [wrongAddMethod] 20 0
        (addBuffersContract.args (fixtureRef 0, fixtureRef 1)) witnessMem with
  | error fault =>
    simp [hInvoke, Except.map] at ran
  | ok outcome =>
    obtain ⟨final, values⟩ := outcome
    have hValues : values = [.scalar (.i64 2#64)] := by
      simpa [hInvoke, Except.map] using ran
    refine MethodContract.Refuted.of_return (input := (fixtureRef 0, fixtureRef 1))
      (initial := witnessMem) ⟨callable.validCall, callable.staticWorld⟩ hInvoke ?_
    rintro ⟨_, out, hRes, hPost⟩
    have hOut : out = 2#64 := by
      simp only [addBuffersContract, hValues, List.cons.injEq, Value.scalar.injEq,
        CIL.Value.i64.injEq, and_true] at hRes
      exact hRes.symm
    have hA : read witnessMem (fixtureRef 0) 8 1 = .ok aBytes :=
      fixtureMemory_read_exact 8 [aBytes, bBytes] 0 aBytes rfl (by decide)
    have hB : read witnessMem (fixtureRef 1) 8 1 = .ok bBytes :=
      fixtureMemory_read_exact 8 [aBytes, bBytes] 1 bBytes rfl (by decide)
    have hSum := hPost 5#64 3#64 hA hB
    rw [hOut] at hSum
    exact absurd hSum (by decide)

#print axioms wrongAddMethod_refuted_by_fixtureMemory

/-- A method that divides by zero, producing a concrete definite fault witness. -/
@[cil_code] private def divZeroMethod : CIL.Method := {
  code := [.ldarg 0, .ldind .i8, .ldc_i8 0, .div_un, .ret]
  locals := [], localKinds := [], returnsValue := true }

private def safeReadContract : MethodContract Reference CIL.W64 where
  args ref := [.reference (.address ref)]
  results out := [.scalar (.i64 out)]
  pre ref memory := ValidCall memory [⟨ref, 8⟩] []
  footprint _ := []
  post _ _ _ _ := True

/-- `fixtureMemory_validCall` refutes a faulting method via `MethodContract.Refuted.of_fault`. -/
theorem divZeroMethod_refuted_by_fixtureMemory :
    safeReadContract.Refuted [divZeroMethod] 0 := by
  let witnessMem := fixtureMemory 8 [sampleWord8]
  have valid := fixtureMemory_validCall 8 [sampleWord8] [fixtureView 8 0] []
  let expectedFault : LocatedFault :=
    { method := 0, instruction := 3, fault := .arithmetic .divideByZero }
  have faulted :
      (invoke [divZeroMethod] 20 0 (safeReadContract.args (fixtureRef 0)) witnessMem).map
        (fun _ => ()) = .error expectedFault := by
    decide +kernel
  cases hInvoke :
      invoke [divZeroMethod] 20 0 (safeReadContract.args (fixtureRef 0)) witnessMem with
  | ok _ => simp [hInvoke, Except.map] at faulted
  | error located =>
    have hLocated : located = expectedFault := by
      simpa [hInvoke, Except.map] using faulted
    subst hLocated
    exact MethodContract.Refuted.of_fault (input := fixtureRef 0) (initial := witnessMem)
      valid (by decide) hInvoke

#print axioms divZeroMethod_refuted_by_fixtureMemory

/-- Four distinct 512-byte static descriptors matching x64-v3/v4 lookup tables. -/
private def largeStaticDescriptor (id : Nat) (fill : BitVec 8) :
    CIL.StaticDescriptor := {
  identity := id
  field := {
    owner := .atom "Test" "Tables" .classType
    name := name!"T"
    index := id
    type := .primitive .byte }
  alignment := 8
  bytes := List.replicate 512 fill }

private def largeStaticDescriptors : List CIL.StaticDescriptor :=
  [ largeStaticDescriptor 100 0x11#8,
    largeStaticDescriptor 101 0x22#8,
    largeStaticDescriptor 102 0x33#8,
    largeStaticDescriptor 103 0x44#8 ]

/-- `staticWorld_of_empty`, `fixtureMemory_call`, and `bufferMemory_call` close `descriptorsFit`
    and `StaticDescriptorsCompatible` over multiple 512-byte descriptors at default `maxRecDepth`
    (no `set_option maxRecDepth` needed). -/
theorem large_static_descriptors_default_depth :
    StaticWorldValid largeStaticDescriptors (fixtureMemory 32 [sampleWord32]) ∧
    FixtureCallable (fixtureMemory 32 [sampleWord32])
      [fixtureView 32 0] [] largeStaticDescriptors ∧
    FixtureCallable (bufferMemory (safetyBuffers sampleWord32))
      [⟨⟨0, 8⟩, 32⟩] [⟨⟨1, 0⟩, 32⟩] largeStaticDescriptors :=
  ⟨staticWorld_of_empty _ largeStaticDescriptors,
   fixtureMemory_call 32 [sampleWord32] [fixtureView 32 0] [] largeStaticDescriptors,
   bufferMemory_call (safetyBuffers sampleWord32)
     [⟨⟨0, 8⟩, 32⟩] [⟨⟨1, 0⟩, 32⟩] largeStaticDescriptors⟩

#print axioms large_static_descriptors_default_depth

private def sparseSafetyBuffers : List FixtureBuffer :=
  [ FixtureBuffer.sparse 40 [(0, 0x11#8), (31, 0x22#8)]
      (alignment := 8) (viewStart := 8) (viewLength := 32) (writable := false),
    { size := 32, alignment := 8, bytes := none, readable := false, writable := true } ]

/-- `sparseBytes` and `FixtureBuffer.sparse` build sparse `(offset, byte)` fixtures without hand
    `List.range` conversions, with exact length and readback lemmas. -/
theorem sparseBytes_and_buffer_fixture :
    let sparse32 := sparseBytes 32 [(0, 0xAA#8), (31, 0xBB#8)]
    sparse32.length = 32 ∧
    sparse32.getD 0 0 = 0xAA#8 ∧
    sparse32.getD 15 0 = 0#8 ∧
    sparse32.getD 31 0 = 0xBB#8 ∧
    read (fixtureMemory 32 [sparse32]) (fixtureRef 0) 32 1 = .ok sparse32 ∧
    FixtureCallable (bufferMemory sparseSafetyBuffers) [⟨⟨0, 8⟩, 32⟩] [⟨⟨1, 0⟩, 32⟩]
      [sampleStatic] ∧
    read (bufferMemory sparseSafetyBuffers) ⟨0, 8⟩ 32 8 =
      .ok (sparseBytes 32 [(0, 0x11#8), (31, 0x22#8)]) := by
  refine ⟨sparseBytes_length _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fixtureMemory_read_exact 32 _ 0 _ rfl (sparseBytes_length _ _)
  · exact bufferMemory_call sparseSafetyBuffers [⟨⟨0, 8⟩, 32⟩] [⟨⟨1, 0⟩, 32⟩] [sampleStatic]
  · exact bufferMemory_read_exact sparseSafetyBuffers 0 _ _ 8 rfl rfl (sparseBytes_length _ _)

#print axioms sparseBytes_and_buffer_fixture

-- Concrete `FixtureMemory` witnesses use only the approved foundational axioms.

/--
info: 'Tests.FixtureMemory.fixtureMemory_call_builds_bundle' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixtureMemory_call_builds_bundle

/--
info: 'Tests.FixtureMemory.bufferMemory_safety_fixture' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bufferMemory_safety_fixture

/--
info: 'Tests.FixtureMemory.large_static_descriptors_default_depth' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms large_static_descriptors_default_depth

/--
info: 'Tests.FixtureMemory.sparseBytes_and_buffer_fixture' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sparseBytes_and_buffer_fixture

end Tests.FixtureMemory
