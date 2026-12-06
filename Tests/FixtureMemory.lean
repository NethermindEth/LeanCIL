import CIL.Safety.FixtureMemory
import CIL.Safety.MethodContract

/-!
# Fixture witness memory tests

Verifies `CIL/Safety/FixtureMemory.lean`: `fixtureMemory` satisfies `Memory.WellFormed`,
`ValidCall`, `StaticWorldValid` and `FixtureCallable` at arbitrary native-sized widths, reads
back exact and zero-padded byte buffers, and builds concrete `MethodContract.Refuted` witnesses
without per-consumer memory boilerplate.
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
    FixtureCallable 32 [sampleWord32, sampleWord32]
      [fixtureView 32 0, ⟨fixtureRef 0, 8⟩] [fixtureView 32 1] [sampleStatic] :=
  fixtureMemory_call 32 [sampleWord32, sampleWord32]
    [fixtureView 32 0, ⟨fixtureRef 0, 8⟩] [fixtureView 32 1] [sampleStatic]

#print axioms fixtureMemory_call_builds_bundle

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

end Tests.FixtureMemory
