import CIL.Extraction.ModelTable

/-!
# Strings a body creates

`new string(char c, int count)` creates a string of `count` copies of `c`; the `stringFill`
runtime model runs it (`CIL.Safety.stringFillInstruction`). The entry stands for exactly that
constructor of System.Runtime's `System.String` under `newobj`. `ldsfld String.Empty` decodes to
`ldstr ""`, since CoreCLR's `String.Empty` holds the interned empty literal; `emptyStringLoad`
recognizes the raw load. Code that names either may observe the interned empty string, so the
literal image interns it for them (`yieldsEmptyString`).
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

/-- Whether a raw site may push the interned empty string: a load of `String.Empty` or a filling
    string constructor, which returns it for a zero count. -/
def yieldsEmptyString (instruction : RawInstruction) : Bool :=
  emptyStringLoad instruction || instruction.opcode == 115 && match instruction.operand with
    | .call site => site.method == stringFillMethod
    | _ => false

end CIL.Extraction
