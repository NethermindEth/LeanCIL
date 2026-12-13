import Extracted
import CIL.Safety.MethodContract
import CIL.Safety.BufferContents

/-! # Functional contracts for compiled span helpers -/

namespace Tests.MemorySpanContracts
open CIL CIL.Safety

/-- A logical sequence and the index and value selected by a caller. -/
structure ReadInput where
  base : Reference
  values : List W32
  index : W32
  expected : W32

/-- The readonly view of the complete input sequence. -/
def ReadInput.view (input : ReadInput) : SpanView :=
  ⟨.address input.base, input.values.length, 4, false⟩

/-- Reading a span returns its mathematical sequence element without changing memory. -/
def readContract : MethodContract ReadInput W32 where
  args input := [.bufferSpan input.view, .scalar (.i32 input.index)]
  results value := [.scalar (.i32 value)]
  pre input memory := input.view.validate memory = .ok () ∧
    Contents memory input.base 4 input.values ∧
    input.values[input.index.toNat]? = some input.expected
  footprint _ := []
  post input before after value := after = before.enterActivation ∧ value = input.expected

theorem read_holds : readContract.Holds Extracted.program 1 := by
  intro input memory permitted
  obtain ⟨valid, contents, selected⟩ := permitted
  have bound : input.index.toNat < input.values.length :=
    List.getElem?_eq_some_iff.mp selected |>.1
  have loaded := contents.enterActivation input.index.toNat input.expected selected
  have formed := access_reference_valid _ _ _ _ _ (read_access loaded)
  have element : input.view.element memory.enterActivation input.index.toNat =
      .ok (input.base.element 4 input.index.toNat) := by
    unfold SpanView.element
    rw [SpanView.validate_enterActivation, valid]
    simpa [ReadInput.view, bound, Reference.element, Nat.mul_comm,
      Bind.bind, Except.bind] using formed
  have scalar := Contents.load contents.enterActivation (by decide : ScalarWidth 4) selected
  have item (rest : List Safety.Value) :
      memoryInstruction (.spanItem 4) (.scalar (.i32 input.index) :: .bufferSpan input.view :: rest)
        memory.enterActivation = .ok (memory.enterActivation, .readOnlyReference
          (.address (input.base.element 4 input.index.toNat)) :: rest) := by
    simp only [memoryInstruction, otherMemoryInstruction]
    simp only [ReadInput.view] at element ⊢
    simp [bound, element, checkedAt, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure, unspecifiedOperands, MemoryOp.argumentCount,
      Safety.Value.hasUnspecified, CIL.Value.hasUnspecified]
  have entered : enterFrame Extracted.method1
      [.bufferSpan input.view, .scalar (.i32 input.index)] memory =
      .ok (⟨memory.nextIdentity, [.span 4 false (some input.view)], [], 0, []⟩,
        memory.enterActivation) := by
    have checked := valid
    dsimp only [ReadInput.view] at checked
    simp [enterFrame, Extracted.method1, makeLocals, makeParameterHomes,
      makeLocal, storeLocal, Safety.Value.hasUnspecified, ReadInput.view, checked,
      checkedAt, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  refine MethodContract.Holds.intro (c := readContract) (input := input)
    memory.enterActivation input.expected ?_ (Confined.enterActivation _ _) ⟨rfl, rfl⟩
  cil_supply_fuel
  dsimp only [readContract]
  simp only [Safety.invoke_eq, Extracted.program_method1]
  simp [checkedValue, numericValue, valid, entered, checkedAt, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure, List.mapM_cons, List.mapM_nil]
  cil_checked_steps [readContract, ReadInput.view, makeParameterHomes, makeLocal, storeLocal,
    loadLocal, valid, element, scalar, bound, numericOfWidth, formed, item]

#print axioms read_holds

/-- The compiled caller composes a slice read through any implementation of the helper contract. -/
theorem slice_read_composes (program : Program)
    (caller : program[0]? = some Extracted.method0)
    (helper : readContract.Holds program 1)
    (input : ReadInput) (memory : Safety.Memory) (source : SpanView) (start length index : W32)
    (sourceValid : source.validate memory = .ok ())
    (sourceWidth : source.width = 4) (sourceReadonly : source.writable = false)
    (startBound : start.toNat ≤ source.length)
    (lengthBound : length.toNat ≤ source.length - start.toNat)
    (sliced : source.slice memory start.toNat length.toNat = .ok input.view)
    (selectedIndex : index = input.index) (permitted : readContract.pre input memory) :
    ∃ fuel final returned,
      Safety.invoke program fuel 0
        [.bufferSpan source, .scalar (.i32 start), .scalar (.i32 length), .scalar (.i32 index)]
        memory = .ok (final, returned) ∧
      final = memory.enterActivation.enterActivation ∧ returned =
        [.scalar (.i32 (input.expected + BitVec.ofNat 32 input.values.length))] := by
  subst index
  have valid := permitted.1
  let args : List Safety.Value :=
    [.bufferSpan source, .scalar (.i32 start), .scalar (.i32 length), .scalar (.i32 input.index)]
  let frame : Frame := ⟨memory.nextIdentity,
    [.span 4 false (some ⟨.null, 0, 4, false⟩), .span 4 false (some source)], [], 0, []⟩
  have entered : enterFrame Extracted.method0 args memory =
      .ok (frame, memory.enterActivation) := by
    simp [enterFrame, Extracted.method0, args, frame, makeLocals,
      makeParameterHomes, makeLocal, storeLocal, sourceWidth, sourceReadonly, sourceValid,
      Safety.Value.hasUnspecified, checkedAt, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  apply WP.exists_execution
  refine WP.enter caller (by
    simp [checkedValue, numericValue, sourceValid, checkedAt, Except.mapError,
      Bind.bind, Except.bind, Pure.pure, Except.pure]) entered ?_
  cil_contract_steps [caller, args, frame, loadLocal, storeLocal, sourceValid, sourceWidth,
    sourceReadonly, valid, sliced, startBound, lengthBound, ReadInput.view]
  apply WP.exists_execution
  apply WP.call (by cil_lookup [caller]) (by cil_lookup [caller])
    (by cil_checked_step [caller, args, ReadInput.view, sourceValid, valid])
    (helper input memory.enterActivation
      ⟨permitted.1, permitted.2.1.enterActivation, permitted.2.2⟩)
  rintro final values ⟨framed, output, rfl, rfl, rfl⟩
  cil_contract_steps [caller, args, loadLocal, valid, ReadInput.view]
  exact ⟨rfl, rfl⟩
#print axioms slice_read_composes
end Tests.MemorySpanContracts
