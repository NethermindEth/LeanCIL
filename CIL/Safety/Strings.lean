import CIL.Safety.InstructionMemory
import CIL.Safety.HeapObjects

/-!
# Strings a body creates

A string is an instance of CoreLib's `System.String` on the checked heap, laid out as a
loader-owned literal is (`CIL/Safety/LiteralImage.lean`): its UTF-16 length in four bytes, four
bytes of padding, two bytes per code unit and a two-byte terminator. `allocateString` creates one
as `newobj` creates an instance, charged to the heap budget, and then writes its bytes. An object
reference carries no byte position, so code reaches no byte of a string through it.
`stringFillInstruction` runs `new string(char, int)`, which `CIL/Safety/Execution.lean` calls for
the `stringFill` runtime model.
-/

namespace CIL.Safety

/-- The runtime type of every string: CoreLib's `System.String`, whose only base is
    `System.Object`. -/
def stringType : RuntimeType := ⟨.object CIL.Extraction.coreLibraryScope "System.String", []⟩

/-- CoreCLR's longest string, `CORINFO_String_MaxLength`: `AllocateString` throws
    `OutOfMemoryException` for a longer one. -/
def maxStringLength : Nat := 0x3FFFFFDF

/-- The bytes of a string of the UTF-16 code `units`: its length, four bytes of padding, two bytes
    per code unit and a zero terminator. -/
def stringBytes (units : List Nat) : List (BitVec 8) :=
  numberBytes units.length 4 ++ [0, 0, 0, 0] ++ units.flatMap (fun unit => numberBytes unit 2) ++
    [0, 0]

/-- The length field, padding and terminator take ten bytes besides two per code unit. -/
theorem stringBytes_length (units : List Nat) :
    (stringBytes units).length = 10 + 2 * units.length := by
  have payload (units : List Nat) :
      (units.flatMap fun unit => numberBytes unit 2).length = 2 * units.length := by
    induction units with
    | nil => rfl
    | cons _ rest ih => simp [List.flatMap_cons, numberBytes] at ih ⊢; omega
  unfold stringBytes
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [payload]
  simp only [numberBytes, List.length_map, List.length_range]
  omega

#print axioms stringBytes_length

/-- A fresh string of the code `units`: an instance of `stringType` that holds `stringBytes units`,
    or `allocationFailure` when its bytes exceed the heap budget, which it otherwise consumes. -/
def allocateString (memory : Memory) (units : List Nat) :
    ExecutionResult (Reference × Memory) := do
  let bytes := stringBytes units
  let (string, memory) ← allocateObject memory stringType bytes.length
  let memory ← checkedAt (.address string) bytes.length (write memory string bytes 1)
  return (string, memory)

/-- `new string(char c, int count)` with the count on top of the stack, as .NET 11's
    `String.Ctor(char, int)` runs it: a negative count throws `ArgumentOutOfRangeException`, zero
    gives the interned empty literal as `ldstr ""` does, a count above `maxStringLength` throws
    `OutOfMemoryException`, and any other count gives a fresh string of `count` copies of the
    character's 16 bits. -/
def stringFillInstruction (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) :=
  match stack with
  | .scalar (.i32 count) :: .scalar (.i32 character) :: rest =>
    if count.toInt < 0 then .error (.thrown .argumentOutOfRange)
    else if count = 0 then stringLiteralInstruction "" rest memory
    else if count.toNat > maxStringLength then .error (.thrown .outOfMemory)
    else do
      let units := List.replicate count.toNat (character.setWidth 16).toNat
      let (string, memory) ← allocateString memory units
      return (memory, .object (.address string) :: rest)
  | _ => .error .invalidState

end CIL.Safety
