import CIL.Extraction.ModelTable

/-!
# Strings a body creates

`new string(char c, int count)` creates a string of `count` copies of `c`.
The `stringFill` runtime model runs it (`CIL.Safety.stringFillInstruction`).
The entry stands for exactly that constructor of System.Runtime's `System.String` under `newobj`.
`ldsfld String.Empty` decodes to `ldstr ""`, since CoreCLR's field holds the interned literal.
`emptyStringLoad` recognizes the raw load.
Code that names either may observe the interned empty string.
The literal image therefore interns it for them (`yieldsEmptyString`).
`String.Create` gives the interned empty string for a length of zero (`stringCreateCallback?`).
-/

namespace CIL.Extraction

/-- `instance void [System.Runtime]System.String::.ctor(char, int32)`. -/
def stringFillMethod : MethodRef :=
  { owner := .object runtimeScope "System.String", name := name!".ctor", hasThis := true,
    genericArity := 0, returnType := .void, parameters := [.primitive .char, .primitive .int32] }

/-- A `newobj` of the filling string constructor creates the string its model describes. -/
def stringFillEntry : ModelEntry :=
  .exact .newobj stringFillMethod (stringFillMethod.signature 0x20) .stringFill

/-- `ldsfld` of System.Runtime's static `String.Empty`. -/
def emptyStringLoad (instruction : RawInstruction) : Bool :=
  instruction.opcode == 126 && instruction.operand == .field emptyStringField.owner
    emptyStringField.index emptyStringField.type emptyStringField.name true

/-- Whether a raw site may push the interned empty string.
    A load of `String.Empty` does, and so does a filling string constructor for a zero count.
    So does `String.Create` for a zero length. -/
def yieldsEmptyString (instruction : RawInstruction) : Bool :=
  emptyStringLoad instruction || match instruction.opcode, instruction.operand with
    | 115, .call site => site.method == stringFillMethod
    | 40, .call site => (stringCreateCallback? site.method).isSome
    | _, _ => false

end CIL.Extraction
