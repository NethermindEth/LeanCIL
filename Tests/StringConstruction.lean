import CIL.Safety.StringSteps
import CIL.Safety.LiteralImage
import CIL.Safety.StepComposition
import CIL.Extraction.RuntimeModels

/-!
# String construction

`new string(char, int)` runs as .NET 11's `String.Ctor(char, int)`.
A negative count throws `ArgumentOutOfRangeException`, and zero loads the interned empty literal.
A count above `CORINFO_String_MaxLength` throws `OutOfMemoryException`.
Any other count creates a fresh string.
Only the exact System.Runtime constructor under `newobj` selects the model.
A load of `String.Empty` and each filling constructor make the literal image intern `""`.
-/

namespace Tests.StringConstruction
open CIL CIL.Extraction CIL.Safety

/-- Only the exact constructor of System.Runtime's `System.String` under `newobj` is modelled. -/
theorem fill_entry :
    runtimeModel {} .newobj stringFillMethod = some .stringFill ∧
    runtimeModel {} .call stringFillMethod = none ∧
    runtimeModel {} .newobj
      { stringFillMethod with parameters := [.primitive .char, .primitive .int64] } = none ∧
    runtimeModel {} .newobj
      { stringFillMethod with owner := .object coreLibraryScope "System.String" } = none ∧
    runtimeModel {} .newobj
      { stringFillMethod with owner := .object runtimeScope "System.Object" } = none := by
  decide +kernel

#print axioms fill_entry

/-- Memory with the interned empty literal at allocation 0. -/
private def interned : Safety.Memory :=
  match LiteralImage.intern Safety.Memory.empty "" with
  | .ok (_, memory) => memory
  | .error _ => Safety.Memory.empty

/-- A negative count throws `ArgumentOutOfRangeException`. -/
example : stringFillInstruction [.scalar (.i32 (-1)), .scalar (.i32 42)] interned =
    .error (.thrown .argumentOutOfRange) := rfl

/-- A zero count loads the interned empty literal and leaves memory as it was. -/
example : stringFillInstruction [.scalar (.i32 0), .scalar (.i32 42)] interned =
    .ok (interned, [.object (.address ⟨0, 0⟩)]) := rfl

/-- A zero count with no empty literal bound is unsupported, not a fresh string. -/
example : stringFillInstruction [.scalar (.i32 0), .scalar (.i32 42)] Safety.Memory.empty =
    .error (.unsupported "String literal is not bound by the caller") := rfl

/-- A count above `CORINFO_String_MaxLength` throws `OutOfMemoryException`. -/
example : stringFillInstruction [.scalar (.i32 0x3FFFFFE0), .scalar (.i32 42)] interned =
    .error (.thrown .outOfMemory) := rfl

/-- Any other count creates a fresh string at the next identity, after the interned literal. -/
example : (stringFillInstruction [.scalar (.i32 3), .scalar (.i32 42)] interned).toOption.map
    (fun (_, values) => values) = some [.object (.address ⟨1, 0⟩)] := by decide +kernel

/-- The fresh string holds the length three and three copies of `*` after four bytes of padding. -/
example : (stringFillInstruction [.scalar (.i32 3), .scalar (.i32 42)] interned).toOption.bind
    (fun (memory, _) => some ((List.range 16).map fun offset => (memory.cells 1 offset).bits)) =
      some [3, 0, 0, 0, 0, 0, 0, 0, 42, 0, 42, 0, 42, 0, 0, 0] := by decide +kernel

/-- Only the high bits of the character are dropped: `char` is 16 bits wide. -/
example : (stringFillInstruction [.scalar (.i32 1), .scalar (.i32 0x10041)] interned).toOption.bind
    (fun (memory, _) => (read memory ⟨1, 8⟩ 2 1).toOption) = some [0x41, 0] := by decide +kernel

/-- A string's bytes exceeding the heap budget are an allocation failure, not a CLR exception. -/
example : stringFillInstruction [.scalar (.i32 3), .scalar (.i32 42)]
    { interned with heapBudget := some 15 } = .error (.allocationFailure 16 15) := rfl

/-- A zero count is `ldstr ""` on the remaining stack, for every character and memory. -/
theorem zero_is_literal (character : BitVec 32) (rest : List Safety.Value)
    (memory : Safety.Memory) :
    stringFillInstruction (.scalar (.i32 0) :: .scalar (.i32 character) :: rest) memory =
      stringLiteralInstruction "" rest memory :=
  stringFillInstruction_zero character rest memory

#print axioms zero_is_literal

/-- A claim that a zero count creates a fresh string is false.
    It loads the interned literal, which was allocated before the call. -/
theorem zero_not_fresh :
    stringFillInstruction [.scalar (.i32 0), .scalar (.i32 42)] interned ≠
      .ok (interned, [.object (.address ⟨interned.nextIdentity, 0⟩)]) := by
  intro same
  have values := congrArg (fun result => result.toOption.map (·.2)) same
  revert values
  decide

#print axioms zero_not_fresh

/-- An `ldsfld` of a static field as the extractor emits it. -/
private def staticLoad (field : FieldRef) : RawInstruction :=
  let operand := RawOperand.field field.owner field.index field.type field.name true
  { offset := 0, opcode := 126, operand }

/-- A constructed object carries the declared instance signature of its constructor. -/
private def construction (method : MethodRef) : RawInstruction :=
  let site : CallSite :=
    { method, declared := method.signature 0x20, target := .external "", typeArguments := [],
      parameterCount := method.parameters.length, returnsValue := false }
  { offset := 0, opcode := 115, operand := .call site }

/-- A load of `String.Empty` and a filling constructor intern the empty literal.
    A load of any other static field and any other constructor intern nothing. -/
theorem empty_sites :
    let empty := staticLoad emptyStringField
    let fill := construction stringFillMethod
    emptyStringLoad empty ∧ yieldsEmptyString empty ∧
      !emptyStringLoad { empty with opcode := 127 } ∧
      !emptyStringLoad (staticLoad littleEndianField) ∧
      !yieldsEmptyString (staticLoad littleEndianField) ∧
      yieldsEmptyString fill ∧
      !yieldsEmptyString { fill with opcode := 40 } ∧
      !yieldsEmptyString (construction
        { stringFillMethod with owner := .object runtimeScope "System.Object" }) := by
  decide +kernel

#print axioms empty_sites

end Tests.StringConstruction
