import CIL.Safety.InstructionMemory
import CIL.Safety.HeapObjects
import CIL.StringLimits

/-!
# Strings a body creates

A string is an instance of CoreLib's `System.String` on the checked heap.
It is laid out as a loader-owned literal is (`CIL/Safety/LiteralImage.lean`).
Its UTF-16 length takes four bytes, followed by four bytes of padding.
Two bytes per code unit and a two-byte terminator follow.
`allocateString` charges the heap budget and writes the string's bytes.
Code may access the code units alone, since the layout around them is the model's.
`newString` models an interpolation whose result has an unknown size and opaque contents.
An object reference carries no byte position, so code reaches no byte of a string through it.
`stringFillInstruction` runs `new string(char, int)`.
`CIL/Safety/Execution.lean` calls it for the `stringFill` runtime model.
`String.Create` allocates a string of zero code units (`stringCreateStep`).
It passes its callback a writable span of those code units.
-/

namespace CIL.Safety

/-- The runtime type of every string: CoreLib's `System.String`, whose base is `System.Object`. -/
def stringType : RuntimeType := ⟨.object CIL.Extraction.coreLibraryScope "System.String", []⟩

/-- A fresh opaque string has no modelled bytes. A finite heap budget requires its real size. -/
def newString (memory : Memory) : ExecutionResult (Reference × Memory) :=
  match memory.heapBudget with
  | some _ => .error (.unsupported "Unmodelled string size under a heap budget")
  | none => allocateObject memory stringType 0

/-- The bytes of a string of the UTF-16 code `units`.
    They are its length, four bytes of padding, two bytes per code unit and a zero terminator. -/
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

/-- The offset of a string's first code unit, after its length and padding. -/
def stringCharacterOffset : Nat := 8

/-- A fresh string of the code `units`: an instance of `stringType` that holds `stringBytes units`.
    Its bytes are charged to the heap budget, and exceeding it is `allocationFailure`.
    Only the code units may be read or written through a reference into the string. -/
def allocateString (memory : Memory) (units : List Nat) :
    ExecutionResult (Reference × Memory) := do
  let bytes := stringBytes units
  let (string, memory) ← allocateObject memory stringType bytes.length
  let memory ← checkedAt (.address string) bytes.length (write memory string bytes 1)
  return (string,
    limitAuthority memory string.allocation stringCharacterOffset (2 * units.length))

/-- `new string(char c, int count)` with the count on top, as .NET 11's `String.Ctor` runs it.
    A negative count throws `ArgumentOutOfRangeException`.
    Zero gives the interned empty literal as `ldstr ""` does.
    A count above `maxStringLength` throws `OutOfMemoryException`.
    Any other count gives a fresh string of `count` copies of the character's 16 bits. -/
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
