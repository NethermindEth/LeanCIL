import CIL.Extraction.BodyDiagnostics
import Tests.BodyEncoding
import Tests.MetadataWorld

/-!
# Method body decoding tests

Hand-made ECMA-335 bodies with tiny and fat headers, short and long branches, a switch,
two-byte opcodes, token operands and float constants must decode to the expected `RawMethod`
fields, with every token operand, the locals and the method definition checked against the
metadata of a hand-built assembly. Each rejection changes one fact about a body that matches and
asserts the error or mismatch it causes. Exception sections with typed catch and finally clauses
decode to instruction-index clauses, and malformed or misplaced clauses are refused by kind.
The opcode table is compared in
`operand_kinds_agree_with_cecil` with a static list generated once from `Mono.Cecil.Cil.OpCodes`;
no test reads Cecil at run time.
-/

namespace Tests.BodyDecoding

open CIL CIL.Extraction Tests.BodyEncoding Tests.MetadataBuilder Tests.MetadataWorld

/-- The assembly whose metadata the bodies are checked against. -/
def pin : AssemblyPin := ⟨ownAssembly⟩

/-- A decoded method with the given body fields: the world's `Main`, a public static method
    with no parameters. -/
def method (maxStack : Nat) (initLocals : Bool) (locals : List TypeExpr)
    (code : List RawInstruction) : RawMethod :=
  { token := tokens.main, owner := ownScope ++ "::Program", hasThis := false,
    explicitThis := false, callingConvention := 0, attributes := 0x96, implementation := 0,
    returnType := .void, parameters := [], locals := locals, initLocals := initLocals,
    maxStack := maxStack, genericParameters := [], code := code }

/-- A body with the given bytes and token claims, with the metadata of the world's `Main`; its
    names are those of every test method, which all sit in `Main`'s class. -/
private def evidence (bytes : List Nat) (operands : List (Nat × RawOperand) := []) :
    BodyEvidence :=
  evidenceOf bytes operands { own := own.1, others := [lib] } (method 8 false [] []) worldPlatform

/-- One decoded instruction. -/
def instr (offset opcode : Nat) (operand : RawOperand := .none) : RawInstruction :=
  { offset := offset, opcode := opcode, operand := operand }

/-- The four little-endian bytes of a token. -/
private def token (value : Nat) : List Nat := (Tests.BodyEncoding.littleEndian 4 value)

/-! ## Bodies that decode -/

/-- Tiny body: `ldarg.0; ldarg.1; add; ret`. -/
private def tinyBytes : List Nat := [0x12, 0x02, 0x03, 0x58, 0x2A]

/-- The decoded `tinyBytes`; a tiny header fixes the stack depth at 8 and has no locals. -/
private def tinyMethod : RawMethod :=
  method 8 false [] [instr 0 0x02, instr 1 0x03, instr 2 0x58, instr 3 0x2A]

theorem tiny_header_decodes : bodyMatches (evidence tinyBytes) tinyMethod [] = true := by
  decide +kernel
#print axioms tiny_header_decodes

/-- Fat body with one local: `ldc.i4.s -3; stloc.0; ldloc.s 0; ldc.i4 1000; add; ret`. -/
private def fatBytes : List Nat :=
  [0x13, 0x30, 0x02, 0x00, 12, 0, 0, 0, 0x01, 0x00, 0x00, 0x11,
   0x1F, 0xFD, 0x0A, 0x11, 0x00, 0x20, 0xE8, 0x03, 0x00, 0x00, 0x58, 0x2A]

/-- The decoded `fatBytes`: the signed byte, the macro `stloc.0` and the short local index. -/
private def fatMethod : RawMethod :=
  method 2 true [uint64] [instr 0 0x1F (.integer (-3)), instr 2 0x0A, instr 3 0x11 (.local 0),
    instr 5 0x20 (.integer 1000), instr 10 0x58, instr 11 0x2A]

/-- `fatBytes`, whose signature token `0x11000001` names the world's one `uint64` local. -/
private def fatEvidence : BodyEvidence := evidence fatBytes

theorem fat_header_decodes : bodyMatches fatEvidence fatMethod [] = true := by decide +kernel
#print axioms fat_header_decodes

/-- Short and long branches, forward and backward; targets are instruction indices. -/
private def branchBytes : List Nat :=
  [0x3A, 0x02, 0x2C, 0x04, 0x17, 0x2A, 0x2B, 0xFD, 0x16, 0x38, 0xF3, 0xFF, 0xFF, 0xFF, 0x2A]

/-- The decoded `branchBytes`: short and long forms, with indices in place of byte offsets. -/
private def branchMethod : RawMethod :=
  method 8 false [] [instr 0 0x02, instr 1 0x2C (.target 5), instr 3 0x17, instr 4 0x2A,
    instr 5 0x2B (.target 3), instr 7 0x16, instr 8 0x38 (.target 0), instr 13 0x2A]

theorem branches_decode_to_instruction_indices :
    bodyMatches (evidence branchBytes) branchMethod [] = true := by decide +kernel
#print axioms branches_decode_to_instruction_indices

/-- A `switch` whose targets are measured from the end of its table. -/
private def switchBytes : List Nat :=
  [0x52, 0x02, 0x45, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0xEF, 0xFF, 0xFF, 0xFF, 0x2A, 0x2A]

/-- The decoded `switchBytes`: the case targets are instruction indices. -/
private def switchMethod : RawMethod :=
  method 8 false [] [instr 0 0x02, instr 1 0x45 (.targets [2, 3, 1]), instr 18 0x2A, instr 19 0x2A]

theorem switch_decodes_to_instruction_indices :
    bodyMatches (evidence switchBytes) switchMethod [] = true := by decide +kernel
#print axioms switch_decodes_to_instruction_indices

/-- Repeated destinations retain their positions in the decoded switch table. -/
theorem switch_preserves_repeated_targets :
    bodyMatches (evidence [0x52, 0x02, 0x45, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
        1, 0, 0, 0, 0x2A, 0x2A])
      (method 8 false [] [instr 0 0x02, instr 1 0x45 (.targets [3, 2, 3]),
        instr 18 0x2A, instr 19 0x2A]) [] = true := by decide +kernel
#print axioms switch_preserves_repeated_targets

/-- Two-byte opcodes `0xFE nn`: `ceq`, a long local and the unsigned `unaligned.` prefix. -/
private def twoByteBytes : List Nat :=
  [0x36, 0x02, 0x03, 0xFE, 0x01, 0xFE, 0x0D, 0x05, 0x00, 0xFE, 0x12, 0xFF, 0x2A, 0x2A]

/-- The decoded `twoByteBytes`. -/
private def twoByteMethod : RawMethod :=
  method 8 false [] [instr 0 0x02, instr 1 0x03, instr 2 0xFE01, instr 4 0xFE0D (.local 5),
    instr 8 0xFE12 (.integer 255), instr 11 0x2A, instr 12 0x2A]

theorem two_byte_opcodes_decode :
    bodyMatches (evidence twoByteBytes) twoByteMethod [] = true := by decide +kernel
#print axioms two_byte_opcodes_decode

/-- A method token, a user string, a type token, and float constants of both widths:
    `throw; call; ldstr; ldtoken; ldc.r4; ldc.r8; ret`. -/
private def tokenBytes : List Nat :=
  [0x7A, 0x28] ++ token tokens.writeLine ++ [0x72] ++ token tokens.hello ++ [0xD0] ++
    token tokens.objectRef ++ [0x22, 0x00, 0x00, 0x80, 0xBF, 0x23, 0, 0, 0, 0, 0, 0, 0, 0xC0, 0x2A]

/-- The system type `ldtoken` names in `tokenBytes`. -/
def objectType : TypeExpr := .atom runtimeScope "System.Object" .classType

/-- The token table of `tokenBytes`: a method, a user string and a type. -/
private def tokenOperands : List (Nat × RawOperand) :=
  [(tokens.writeLine, .call writeLineSite), (tokens.hello, .text "hi"),
   (tokens.objectRef, .type objectType)]

/-- The decoded `tokenBytes`; float constants are the bit patterns of the encoded values. -/
private def tokenMethod : RawMethod :=
  method 8 false [] [instr 0 0x28 (.call writeLineSite), instr 5 0x72 (.text "hi"),
    instr 10 0xD0 (.type objectType), instr 15 0x22 (.text "float:-1082130432"),
    instr 20 0x23 (.text "double:-4611686018427387904"),
    instr 29 0x2A]

theorem token_operands_resolve_through_the_table :
    bodyMatches (evidence tokenBytes tokenOperands) tokenMethod [] = true := by decide +kernel
#print axioms token_operands_resolve_through_the_table

/-- The other operand encodings: long argument, `ldc.i8`, `no.`, `calli`, an instance field and
    `ldtoken` of a method and of a static field. -/
private def formsBytes : List Nat :=
  [0x9E, 0xFE, 0x09, 0x03, 0x00, 0x0E, 0x02, 0x21, 0xFE, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
   0xFE, 0x19, 0x07, 0x29] ++ token tokens.indirect ++ [0x7B] ++ token tokens.countField ++
    [0xD0] ++ token tokens.writeLine ++ [0xD0] ++ token tokens.totalField ++ [0x2A]

/-- The instance field `ldfld` names in `formsBytes`. -/
private def someField : RawOperand := countOperand

/-- The static field `ldtoken` names in `formsBytes`. -/
private def staticField : RawOperand :=
  .field (.atom ownScope "Program" .classType) 1 int32 name!"total" true

/-- The signature `calli` names in `formsBytes`. -/
private def someSignature : RawOperand := .indirectCall .void [int32] false false 0

/-- The token table of `formsBytes`. -/
private def formsOperands : List (Nat × RawOperand) :=
  [(tokens.indirect, someSignature), (tokens.countField, someField),
   (tokens.writeLine, .call writeLineSite), (tokens.totalField, staticField)]

/-- The decoded `formsBytes`. -/
private def formsMethod : RawMethod :=
  method 8 false [] [instr 0 0xFE09 (.argument 3), instr 4 0x0E (.argument 2),
    instr 6 0x21 (.integer (-2)), instr 15 0xFE19 (.integer 7), instr 18 0x29 someSignature,
    instr 23 0x7B someField, instr 28 0xD0 (.call writeLineSite), instr 33 0xD0 staticField,
    instr 38 0x2A]

/-- The forms decode with the static field `ldtoken` recorded at its index, and not without it. -/
theorem other_operand_forms_decode :
    bodyMatches { evidence formsBytes formsOperands with statics := [(7, tokens.totalField)] }
      formsMethod [] = true ∧
    bodyMatches (evidence formsBytes formsOperands) formsMethod [] = false := by decide +kernel
#print axioms other_operand_forms_decode

/-- A branch to a `volatile.` prefix enters the prefixed instruction at its first prefix. -/
theorem branch_to_a_prefix_decodes :
    bodyMatches (evidence [0x1A, 0x2B, 0x00, 0xFE, 0x13, 0x4A, 0x2A])
      (method 8 false [] [instr 0 0x2B (.target 1), instr 2 0xFE13, instr 4 0x4A,
        instr 5 0x2A]) [] = true := by decide +kernel
#print axioms branch_to_a_prefix_decodes

/-! ## An unreachable readonly. call to a rectangular array's Address method -/

/-- The TypeSpec, MemberRef and claimed operand of one array Address token. -/
private structure AddressRows where
  shape : List Nat := [0x14, 8, 2, 0, 2, 0, 0]
  signature : List Nat := [0x20, 2, 0x10, 8, 8, 8]
  name : String := "Address"
  typeRef : Bool := false
  linked : Bool := false
  operand : RawOperand := .arrayAddress 8 2

/-- A declared element and rank with one explicit zero lower bound. -/
private def primitiveAddress (element rank : Nat) : AddressRows :=
  { shape := [0x14, element, rank, 0, 1, 0]
    signature := [0x20, rank, 0x10, element] ++ List.replicate rank 8
    operand := .arrayAddress element rank }

/-- The MemberRef belongs to an array TypeSpec. A runtime-provided method has no MethodDef link. -/
private def addressMember (rows : AddressRows) : Step Nat := do
  let parent ← row Table.typeSpec [← blob rows.shape]
  let encoded := (parent - 0x1B000000) * 8 + 4
  let member ← row Table.memberRef
    [if rows.typeRef then 9 else encoded, ← string rows.name, ← blob rows.signature]
  if rows.linked then link linkDefinition member 0 tokens.main
  return member

/-- Decode the unreachable suffix against all declared array Address tokens. -/
private def decodeAddresses (slice : MetadataSlice) (operands : List (Nat × RawOperand))
    (suffix : List Nat) : Bool :=
  let bytes := (4 * (suffix.length + 1) + 2) :: 0x2A :: suffix
  let main := method 8 false [] []
  let metadata : MethodMetadata := { own := slice, others := [lib] }
  let body := evidenceOf bytes operands metadata main worldPlatform
  (checkBody body main []).toOption.isSome

/-- Each instruction sequence ends in the same MemberRef token. -/
private def addressUses (rows : AddressRows := {})
    (sites : List (List Nat) := [[0xFE, 0x1E, 0x28]]) : Bool :=
  let (slice, member) := build (do
    let _ ← ownWorld
    addressMember rows) (bytesOf "T")
  let suffix := sites.flatMap fun site => site ++ token member
  decodeAddresses slice [(member, rows.operand)] suffix

/-- A valid Int32[,] Address call precedes the uses of a second MemberRef. -/
private def addressPair (rows : AddressRows)
    (sites : List (List Nat) := [[0xFE, 0x1E, 0x28]]) : Bool :=
  let (slice, (first, second)) := build (do
    let _ ← ownWorld
    let first ← addressMember {}
    return (first, ← addressMember rows)) (bytesOf "T")
  let suffix := sites.flatMap fun site => site ++ token second
  decodeAddresses slice [(first, .arrayAddress 8 2), (second, rows.operand)]
    ([0xFE, 0x1E, 0x28] ++ token first ++ suffix)

/-- Distinct tokens bind independently, even when their claims would both be valid shapes. -/
theorem address_binds_each_shape :
    let wide := primitiveAddress 10 3
    addressPair wide && addressUses (primitiveAddress 0x1C 32) &&
      !addressPair { wide with operand := .arrayAddress 8 2 } &&
      !addressPair wide [] && !addressPair wide [[0x28]] &&
      !addressUses (primitiveAddress 8 1) && !addressUses (primitiveAddress 8 33) &&
      !addressUses (primitiveAddress 1 2) && !addressUses (primitiveAddress 0x16 2) = true := by
  decide +kernel
#print axioms address_binds_each_shape

/-- Every occurrence must be a readonly. call, even if a valid use precedes the forgery. -/
theorem address_needs_every_prefix :
    let call := [0xFE, 0x1E, 0x28]
    addressUses && addressUses (sites := [call, call]) && !addressUses (sites := []) &&
      [[0x28], [0xFE, 0x1E, 0x6F], [0xFE, 0x1E, 0x73], [0xFE, 0x1E, 0xD0]].all
        (fun site => !addressUses (sites := [call, site])) = true := by decide +kernel
#print axioms address_needs_every_prefix

/-- Only the exact array element, shape, name, instance signature and index types bind. -/
theorem address_rejects_forged_rows :
    addressUses { shape := [0x14, 8, 2, 0, 0] } &&
    ([{ shape := [0x14, 9, 2, 0, 0] }, { shape := [0x14, 8, 3, 0, 0] },
      { shape := [0x14, 8, 2, 1, 3, 0] }, { shape := [0x14, 8, 2, 0, 1, 2] },
      { shape := [0x14, 8, 2, 0, 3, 0, 0, 0] }, { shape := [0x14, 8, 2, 0, 0, 0] },
      { name := "Get" }, { typeRef := true }, { linked := true },
      { signature := [0, 2, 0x10, 8, 8, 8] }, { signature := [0x20, 2, 8, 8, 8] },
      { signature := [0x20, 2, 0x10, 9, 8, 8] }, { signature := [0x20, 2, 0x10, 8, 8, 9] },
      { signature := [0x20, 2, 0x10, 8, 8, 8, 0] }] : List AddressRows).all
      (fun rows => !addressUses rows) = true := by decide +kernel
#print axioms address_rejects_forged_rows

/-- Both sites require their exact holes. A branch may not bypass the modifier. -/
theorem address_requires_holes :
    let pair := [instr 0 0xFE1E, instr 2 0x28 (.arrayAddress 8 2)]
    let holes : List Instruction := [.unadmitted 0xFE1E, .unadmitted 0x28]
    let branch := fun target =>
      [instr 0 0x2B (.target target), instr 2 0xFE1E, instr 4 0x28 (.arrayAddress 8 2)]
    rawPrefixesValid .void pair holes &&
    !rawPrefixesValid .void pair [.nop, .unadmitted 0x28] &&
    !rawPrefixesValid .void pair [.unadmitted 0xFE1E, .nop] &&
    !rawPrefixesValid .void pair [.unadmitted 0xFE1E, .unadmitted 0x6F] &&
    rawPrefixesValid .void (branch 1) (.unadmitted 0x2B :: holes) &&
    !rawPrefixesValid .void (branch 2) (.unadmitted 0x2B :: holes) =
      true := by decide +kernel
#print axioms address_requires_holes

/-! ## A static volatile Int32 FieldDef -/

/-- The field and the TypeRef of its required modifier. TypeRef 2 has coded index 9. -/
private structure SignalRows where
  flags : Nat := 0x16
  signature : List Nat := [0x06, 0x1F, 9, 0x08]
  space : String := "System.Runtime.CompilerServices"
  marker : String := "IsVolatile"
  scope : Nat := 6

/-- Program.Signal in T, with a second System.Runtime reference carrying a different key. -/
private def signalWorld (rows : SignalRows) : Step Nat := do
  let runtime ← string "System.Runtime"
  let key ← blob [0xB0, 0x3F, 0x5F, 0x7F, 0x11, 0xD5, 0x0A, 0x3A]
  let _ ← row Table.assemblyRef [11, 0, 0, 0, 0, key, runtime, 0, 0]
  let _ ← row Table.assemblyRef [11, 0, 0, 0, 0, 0, runtime, 0, 0]
  modify fun builder => { builder with corlib := 1 }
  let _ ← row Table.typeRef [6, ← string "Object", ← string "System"]
  let _ ← row Table.typeRef [rows.scope, ← string rows.marker, ← string rows.space]
  let _ ← row Table.typeDef [0, ← string "<Module>", 0, 0, 1, 1]
  let owner ← row Table.typeDef [1, ← string "Program", 0, 5, 1, 1]
  let field ← row Table.field [rows.flags, ← string "Signal", ← blob rows.signature]
  link linkDeclaring field 0 owner
  let main ← row Table.methodDef [0x2050, 0, 0x96, ← string "Main", ← blob [0, 0, 1], 1]
  link linkDeclaring main 0 owner
  return field

/-- The operand preserves the modifier independently of the field's own name and owner. -/
private def signal (held : TypeExpr := .modified true runtimeScope
    "System.Runtime.CompilerServices.IsVolatile" int32) (index : Nat := 0)
    (name : MetadataName := name!"Signal") : RawOperand :=
  .field (.atom ownScope "Program" .classType) index held name true

/-- Decode the actual IL bytes, including each occurrence of the same field token. -/
private def signalUses (rows : SignalRows := {}) (operand : RawOperand := signal)
    (code : List Nat := [0xFE, 0x13, 0x7E, 1, 0, 0, 4, 0xFE, 0x13, 0x80, 1, 0, 0, 4]) :
    Option (List (Nat × Nat)) :=
  let (slice, field) := build (signalWorld rows) (bytesOf "T")
  let bytes := (4 * (code.length + 1) + 2) :: 0x2A :: code
  let main := method 8 false [] []
  let body := evidenceOf bytes [(field, operand)] { own := slice, others := [] } main
  (checkBody body main []).toOption.map (·.statics)

/-- The decoder records both accesses, and refuses a bare use even after a valid one. -/
theorem volatile_field_needs_every_prefix :
    signalUses = some [(2, 0x04000001), (4, 0x04000001)] ∧
    signalUses (code := []) = none ∧
    [0x7E, 0x80, 0x7F, 0xD0].all (fun opcode =>
      (signalUses (code := [0xFE, 0x13, 0x7E, 1, 0, 0, 4, opcode, 1, 0, 0, 4])).isNone) = true ∧
    signalUses (code := [0xFE, 0x13, 0x7F, 1, 0, 0, 4]) = none := by decide +kernel
#print axioms volatile_field_needs_every_prefix

/-- Flags, modifier shape, name columns and assembly identity are read from the physical rows. -/
theorem volatile_field_rejects_forged_rows :
    ([{ flags := 6 }, { flags := 0x36 }, { flags := 0x56 }, { flags := 0x17 },
      { signature := [0x06, 0x20, 9, 0x08] }, { signature := [0x06, 0x1F, 9, 0x0A] },
      { signature := [0x06, 0x1F, 0x80, 9, 0x08] }, { signature := [0x06, 0x1F, 9, 0x08, 0] },
      { signature := [0x06, 0x1F, 9, 0x1F, 9, 0x08] }, { signature := [0x06, 0x08] },
      { signature := [0x06, 0x1F, 8, 0x08] }, { scope := 7 }, { scope := 2 },
      { space := "", marker := "System.Runtime.CompilerServices.IsVolatile" },
      { marker := "Other" }, { scope := 10 }] : List SignalRows).all
      (fun rows => (signalUses rows).isNone) = true := by decide +kernel
#print axioms volatile_field_rejects_forged_rows

/-- The held type and the name and position of the field cannot be replaced in the operand. -/
theorem volatile_field_rejects_forged_operand :
    [signal int32, signal (index := 1), signal (name := name!"Other"),
      signal (.modified false runtimeScope "System.Runtime.CompilerServices.IsVolatile" int32),
      signal (.modified true ownScope "System.Runtime.CompilerServices.IsVolatile" int32),
      signal (.spelledModified runtimeScope
        "System.Int32 modreq(System.Runtime.CompilerServices.IsVolatile)")].all
      (fun operand => (signalUses (operand := operand)).isNone) = true := by decide +kernel
#print axioms volatile_field_rejects_forged_operand

/-- The required modifier on the in-parameter of a function pointer belongs to the parameter.
    A load of the field containing that pointer needs no volatile prefix. -/
theorem callback_field_with_in_parameter :
    signalUses
      { signature := [6, 0x1B, 0, 1, 1, 0x1F, 9, 0x10, 8],
        space := "System.Runtime.InteropServices", marker := "InAttribute" }
      (signal (.functionPointer .void (.signatureParameter (.spelledModified runtimeScope
        "System.Int32& modreq(System.Runtime.InteropServices.InAttribute)") .void) 0 false false))
      [0x7E, 1, 0, 0, 4, 0x26] = some [(1, 0x04000001)] := by decide +kernel
#print axioms callback_field_with_in_parameter

/-! ## The test encoder agrees with the hand-written bytes -/

/-- The encoder writes the bytes written out by hand above, and the metadata it writes makes the
    body decode to the method. -/
theorem encoder_reproduces_the_hand_written_bodies :
    (encodeBody pin tinyMethod).map (·.bytes) = some tinyBytes ∧
    (encodeBody pin fatMethod).map (·.bytes) = some fatBytes ∧
    (encodeBody pin branchMethod).map (·.bytes) = some branchBytes ∧
    (encodeBody pin switchMethod).map (·.bytes) = some switchBytes ∧
    (encodeBody pin twoByteMethod).map (·.bytes) = some twoByteBytes ∧
    (encodeBody pin tinyMethod).any (bodyMatches · tinyMethod []) = true ∧
    (encodeBody pin fatMethod).any (bodyMatches · fatMethod []) = true ∧
    (encodeBody pin twoByteMethod).any (bodyMatches · twoByteMethod []) = true := by
  decide +kernel
#print axioms encoder_reproduces_the_hand_written_bodies

/-! ## Bodies that must not match -/

/-- A method that every test body is checked against unless the test names another. -/
private def plain : RawMethod := method 8 false [] []

/-- Whether the body fails to decode with exactly this error. -/
private def failsWith (body : BodyEvidence) (error : BodyError) (method : RawMethod := plain) :
    Bool :=
  match checkBody body method [] with
  | .error found => found == error
  | .ok _ => false

/-- A decoded mismatch, optionally with the precise field named by the extraction tactic. -/
private def mismatches (body : BodyEvidence) (method : RawMethod)
    (part : Option String := none) : Bool :=
  match checkBody body method [] with
  | .ok decoded => !bodyMatches body method [] &&
      part.all (fun field => bodyDifference decoded body method == some field)
  | .error _ => false

/-- One opcode byte changed: `sub` where the decoded method says `add`. -/
theorem rejects_changed_opcode_byte :
    mismatches (evidence [0x12, 0x02, 0x03, 0x59, 0x2A]) tinyMethod
      (some "the opcodes at pc 2") = true := by decide +kernel
#print axioms rejects_changed_opcode_byte

/-- One operand byte changed: the signed byte is -4 where the decoded method says -3. -/
theorem rejects_changed_operand_byte :
    mismatches (evidence (fatBytes.set 13 0xFC)) fatMethod
      (some "the operands at pc 0") = true := by decide +kernel
#print axioms rejects_changed_operand_byte

/-- The same instruction with a different opcode keeps its signed operand. -/
theorem distinguishes_opcode_from_operand :
    mismatches fatEvidence
      { fatMethod with code := fatMethod.code.set 0 (instr 0 0x20 (.integer (-3))) }
      (some "the opcodes at pc 0") = true := by decide +kernel
#print axioms distinguishes_opcode_from_operand

/-- A decoded instruction with a wrong byte offset. -/
theorem rejects_wrong_instruction_offset :
    mismatches (evidence tinyBytes)
      (method 8 false [] [instr 0 0x02, instr 1 0x03, instr 3 0x58, instr 3 0x2A])
      (some "the byte offsets at pc 2") = true := by
  decide +kernel
#print axioms rejects_wrong_instruction_offset

/-- A missing return is reported at the first position only one method contains. -/
theorem rejects_truncated_code :
    mismatches (evidence tinyBytes) { tinyMethod with code := tinyMethod.code.take 3 }
      (some "the instruction counts (first missing pc 3)") = true := by decide +kernel
#print axioms rejects_truncated_code

/-- A decoded branch naming another instruction index than its bytes reach. -/
theorem rejects_wrong_branch_index :
    mismatches (evidence branchBytes)
      (method 8 false [] [instr 0 0x02, instr 1 0x2C (.target 6), instr 3 0x17, instr 4 0x2A,
        instr 5 0x2B (.target 3), instr 7 0x16, instr 8 0x38 (.target 0), instr 13 0x2A])
      (some "the branch target indices at pc 1") = true := by
  decide +kernel
#print axioms rejects_wrong_branch_index

/-- `brfalse.s` to byte 1, its own operand: no instruction starts there. -/
private def midInstructionBytes : List Nat := [0x0E, 0x2C, 0xFF, 0x2A]

theorem rejects_branch_into_an_instruction :
    failsWith (evidence midInstructionBytes) (.branchIntoInstruction 0 1) = true := by
  decide +kernel
#print axioms rejects_branch_into_an_instruction

/-- The check is `false` for the same body, whatever instructions the method claims. -/
theorem branch_into_an_instruction_does_not_match :
    bodyMatches (evidence midInstructionBytes)
      (method 8 false [] [instr 0 0x2C (.target 1), instr 2 0x2A]) [] = false := by
  decide +kernel
#print axioms branch_into_an_instruction_does_not_match

/-- A branch to the end of the code reaches no instruction. -/
theorem rejects_branch_to_the_end_of_the_body :
    failsWith (evidence [0x0E, 0x2B, 0x01, 0x2A]) (.branchOutsideBody 0) = true := by
  decide +kernel
#print axioms rejects_branch_to_the_end_of_the_body

/-- A branch past the end of the code. -/
theorem rejects_branch_past_the_body :
    failsWith (evidence [0x0E, 0x2B, 0x05, 0x2A]) (.branchOutsideBody 0) = true := by
  decide +kernel
#print axioms rejects_branch_past_the_body

/-- A branch before the first byte. -/
theorem rejects_branch_before_the_body :
    failsWith (evidence [0x0A, 0x2B, 0xF0]) (.branchOutsideBody 0) = true := by decide +kernel
#print axioms rejects_branch_before_the_body

/-- A branch to the instruction after a `volatile.` prefix: control may enter a prefixed
    instruction only at its first prefix. -/
theorem rejects_branch_to_the_instruction_after_a_prefix :
    failsWith (evidence [0x1A, 0x2B, 0x02, 0xFE, 0x13, 0x4A, 0x2A]) (.branchIntoPrefixed 0 4) =
      true := by
  decide +kernel
#print axioms rejects_branch_to_the_instruction_after_a_prefix

/-- A branch after the final `ret`, which no path reaches, into the instruction after a
    `volatile.` prefix: the rule covers every branch of the body, so decoded code always
    satisfies `PrefixEntryFree`. -/
theorem rejects_unreachable_branch_after_a_prefix :
    failsWith (evidence [0x1E, 0x2A, 0xFE, 0x13, 0x4A, 0x2A, 0x2B, 0xFC])
      (.branchIntoPrefixed 5 3) = true := by
  decide +kernel
#print axioms rejects_unreachable_branch_after_a_prefix

/-- A `switch` case that reaches the instruction after a `readonly.` prefix. -/
theorem rejects_switch_target_after_a_prefix :
    failsWith (evidence [0x36, 0x45, 0x01, 0, 0, 0, 0x03, 0, 0, 0, 0x2A, 0xFE, 0x1E, 0x2A])
      (.branchIntoPrefixed 0 12) = true := by
  decide +kernel
#print axioms rejects_switch_target_after_a_prefix

/-- The table resolves a token to another operand than the metadata names: the call has a
    parameter more than the member the token names. -/
theorem rejects_token_with_different_operand :
    failsWith (evidence tokenBytes
        [(tokens.writeLine, .call { writeLineSite with parameterCount := 2 }),
         (tokens.hello, .text "hi"), (tokens.objectRef, .type objectType)])
      (.metadata (.operandMismatch tokens.writeLine)) = true := by decide +kernel
#print axioms rejects_token_with_different_operand

/-- A field operand that names another field than the row its token names: `ldfld` of the count
    field with the name `total`. -/
theorem rejects_a_field_operand_named_for_another_row :
    failsWith (evidence ([0x16, 0x7B] ++ token tokens.countField)
        [(tokens.countField,
            .field (.atom ownScope "Program" .classType) 0 int32 name!"total" false)])
      (.metadata (.operandMismatch tokens.countField)) = true := by decide +kernel
#print axioms rejects_a_field_operand_named_for_another_row

/-- A token missing from the table fails the check. -/
theorem rejects_missing_token :
    failsWith (evidence tokenBytes [(tokens.writeLine, .call writeLineSite),
      (tokens.hello, .text "hi")]) (.missingToken 10 tokens.objectRef) = true := by
  decide +kernel
#print axioms rejects_missing_token

/-- A call whose token names a type reference, which the table resolves to a type: the entry
    matches its metadata, so the failure is the table of the token. -/
theorem rejects_method_operand_from_the_wrong_table :
    failsWith (evidence ([0x16, 0x28] ++ token tokens.objectRef)
        [(tokens.objectRef, .type objectType)]) (.mismatchedToken 0 tokens.objectRef) = true := by
  decide +kernel
#print axioms rejects_method_operand_from_the_wrong_table

/-- A user-string operand whose token names a type reference. -/
theorem rejects_string_operand_from_the_wrong_table :
    failsWith (evidence ([0x16, 0x72] ++ token tokens.objectRef)
        [(tokens.objectRef, .type objectType)]) (.mismatchedToken 0 tokens.objectRef) = true := by
  decide +kernel
#print axioms rejects_string_operand_from_the_wrong_table

/-- A token the table resolves to an operand the opcode cannot take. -/
theorem rejects_token_with_the_wrong_operand_kind :
    failsWith (evidence ([0x16, 0x28] ++ token tokens.hello) [(tokens.hello, .text "hi")])
      (.mismatchedToken 0 tokens.hello) = true := by
  decide +kernel
#print axioms rejects_token_with_the_wrong_operand_kind

/-- `ldsfld` of a token that names an instance field. -/
theorem rejects_a_static_load_of_an_instance_field :
    failsWith (evidence ([0x16, 0x7E] ++ token tokens.countField)
      [(tokens.countField, someField)]) (.mismatchedToken 0 tokens.countField) = true := by
  decide +kernel
#print axioms rejects_a_static_load_of_an_instance_field

/-- A token that has two entries in the table. -/
theorem rejects_a_token_with_two_entries :
    failsWith (evidence tokenBytes (tokenOperands ++ [(tokens.hello, .text "hi")]))
      (.duplicateToken tokens.hello) = true := by decide +kernel
#print axioms rejects_a_token_with_two_entries

/-- The last operand byte is missing although the header agrees with the bytes. -/
theorem rejects_truncated_operand :
    failsWith (evidence [0x0E, 0x20, 0x01, 0x00]) (.truncatedOperand 0) = true := by
  decide +kernel
#print axioms rejects_truncated_operand

/-- A byte missing from the end leaves the declared code size unmet. -/
theorem rejects_truncated_bytes :
    failsWith (evidence [0x12, 0x02, 0x03, 0x58]) (.codeSizeMismatch 4 3) = true := by
  decide +kernel
#print axioms rejects_truncated_bytes

/-- A fat header cut short. -/
theorem rejects_truncated_header :
    failsWith (evidence [0x13, 0x30, 0x02, 0x00]) .truncatedHeader = true := by decide +kernel
#print axioms rejects_truncated_header

/-- A fat header whose size is four words. -/
theorem rejects_a_fat_header_of_four_words :
    failsWith (evidence [0x03, 0x40, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (.unsupportedHeader 3) =
      true := by
  decide +kernel
#print axioms rejects_a_fat_header_of_four_words

/-- A fat header with a reserved flag bit. -/
theorem rejects_a_reserved_header_flag :
    failsWith (evidence [0x23, 0x30, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (.unsupportedHeader 35) =
      true := by
  decide +kernel
#print axioms rejects_a_reserved_header_flag

/-- A declared code size that is not the number of code bytes. -/
theorem rejects_wrong_code_size :
    failsWith (evidence [0x16, 0x02, 0x03, 0x58, 0x2A]) (.codeSizeMismatch 5 4) = true := by
  decide +kernel
#print axioms rejects_wrong_code_size

/-- The method claims another stack depth than the header declares. -/
theorem rejects_wrong_max_stack :
    mismatches fatEvidence { fatMethod with maxStack := 3 } = true := by decide +kernel
#print axioms rejects_wrong_max_stack

/-- The header sets the init-locals flag and the method claims it clear. -/
theorem rejects_init_locals_claimed_clear :
    mismatches fatEvidence { fatMethod with initLocals := false } = true := by decide +kernel
#print axioms rejects_init_locals_claimed_clear

/-- The tiny header has no init-locals flag and the method claims it set. -/
theorem rejects_init_locals_claimed_set :
    mismatches (evidence tinyBytes) { tinyMethod with initLocals := true } = true := by
  decide +kernel
#print axioms rejects_init_locals_claimed_set

/-- A fat header whose flags announce an exception section that the body does not carry. -/
theorem rejects_a_missing_exception_section :
    failsWith (evidence (0x1B :: fatBytes.tail)) .invalidSection fatMethod = true := by
  decide +kernel
#print axioms rejects_a_missing_exception_section

/-- A branchless try still resolves the finally boundaries past a five-byte instruction. -/
theorem branchless_finally_decodes :
    let bytes := [0x0B, 0x30, 1, 0, 10, 0, 0, 0, 0, 0, 0, 0,
      0x20, 1, 0, 0, 0, 0x26, 0x14, 0x7A, 0xDC, 0x2A, 0, 0,
      1, 16, 0, 0, 2, 0, 0, 0, 8, 8, 0, 1, 0, 0, 0, 0]
    let code := [instr 0 0x20 (.integer 1), instr 5 0x26, instr 6 0x14, instr 7 0x7A,
      instr 8 0xDC, instr 9 0x2A]
    bodyMatches (evidence bytes)
      { method 1 false [] code with handlers := [⟨0, 4, 4, 5, .finally⟩] } [] = true := by
  decide +kernel
#print axioms branchless_finally_decodes

/-- The class the fixture's catch clauses name. -/
private def boxType : TypeExpr := .object libScope "Lib.Box"

/-- A body whose token table also binds the catch class token to `caught`. -/
private def catchEvidence (bytes : List Nat) (caught := boxType) : BodyEvidence :=
  evidence bytes [(tokens.boxRef, .type caught)]

/-- A six-byte body with a two-byte alignment gap before its small exception section.
    The handler pops the caught object and leaves to the return at byte offset five. -/
private def catchBytes : List Nat :=
  [0x0B, 0x30, 1, 0, 6, 0, 0, 0, 0, 0, 0, 0,
   0x14, 0x7A, 0x26, 0xDE, 0, 0x2A, 0, 0,
   1, 16, 0, 0, 0, 0, 0, 0, 2, 2, 0, 3] ++ token tokens.boxRef

/-- The decoded `catchBytes`: byte ranges become instruction indices and the leave targets the
    return at index four. -/
private def catchMethod : RawMethod :=
  { method 1 false [] [instr 0 0x14, instr 1 0x7A, instr 2 0x26, instr 3 0xDE (.target 4),
      instr 5 0x2A] with handlers := [⟨0, 2, 2, 4, .catch boxType⟩] }

/-- The body matches only the method that carries its clause, with the class its token names. -/
theorem single_catch_decodes :
    bodyMatches (catchEvidence catchBytes) catchMethod [] = true ∧
    mismatches (catchEvidence catchBytes) { catchMethod with handlers := [] }
      (some "the exception handlers") = true ∧
    mismatches (catchEvidence catchBytes)
      { catchMethod with handlers := [⟨0, 2, 2, 4, .finally⟩] } = true ∧
    mismatches (catchEvidence catchBytes)
      { catchMethod with handlers := [⟨0, 2, 2, 5, .catch boxType⟩] } = true := by
  decide +kernel
#print axioms single_catch_decodes

/-- The header flag, section kind, size, clause kind, ranges, class token and resolved type of
    the section each bind; filter and fault clauses are refused by kind. -/
theorem malformed_catch_refused :
    ([(catchBytes.set 0 3, BodyError.codeSizeMismatch 6 24),
      (catchBytes.set 20 0x81, .extraSections), (catchBytes.set 20 2, .invalidSection),
      (catchBytes.set 21 15, .invalidSection), (catchBytes.set 22 1, .invalidSection),
      (catchBytes.set 24 1, .unsupportedClause 1), (catchBytes.set 24 4, .unsupportedClause 4),
      (catchBytes.set 24 2, .invalidClause 0), (catchBytes.set 28 0, .invalidClause 0),
      (catchBytes.set 29 1, .invalidClause 0), (catchBytes.set 31 2, .invalidClause 0),
      (catchBytes.set 31 5, .invalidClause 0), (catchBytes.set 35 6, .invalidClause 0),
      (catchBytes.take 35, .invalidSection), (catchBytes ++ [0], .invalidSection)].all
        fun (bytes, error) => failsWith (catchEvidence bytes) error catchMethod) = true ∧
    failsWith (catchEvidence catchBytes (.object ownScope "Program"))
      (.metadata (.operandMismatch tokens.boxRef)) catchMethod = true := by
  decide +kernel
#print axioms malformed_catch_refused

/-- With no exception clauses, even a dead `endfinally` is invalid. The error names the
    instruction index, ignoring the same byte in a preceding `ldc.i4` operand. -/
theorem endfinally_without_handlers_refused :
    failsWith (evidence [0x0A, 0xDC, 0x2A]) (.regions (.endsOutsideFinally 0)) = true ∧
    failsWith (evidence [0x0E, 0x2A, 0xDC, 0x2A]) (.regions (.endsOutsideFinally 1)) = true ∧
    failsWith (evidence [0x26, 0x2A, 0x20, 0xDC, 0, 0, 0, 0x26, 0xDC, 0x2A])
      (.regions (.endsOutsideFinally 3)) = true := by decide +kernel
#print axioms endfinally_without_handlers_refused

/-- Clauses that decode but break a structural rule are refused: a return inside a handler, an
    `endfinally` in a catch, a branch out of a handler, a leave into the middle of a try and a
    try that falls through into code outside it. -/
theorem misplaced_control_refused :
    ([(catchBytes.set 31 4, BodyError.regions (.forbidden 4)),
      (catchBytes.set 14 0xDC, .regions (.endsOutsideFinally 2)),
      (catchBytes.set 15 0x2B, .regions (.crossesRegion 3)),
      (catchBytes.set 16 0xFC, .regions (.crossesRegion 3)),
      (catchBytes.set 28 1, .regions (.crossesRegion 0))].all
        fun (bytes, error) => failsWith (catchEvidence bytes) error catchMethod) = true := by
  decide +kernel
#print axioms misplaced_control_refused

/-- A 262-byte try requires a fat clause. The handler pops the exception and leaves to ret. -/
private def wideCatch : List Nat :=
  let code := List.replicate 260 0 ++ [0x14, 0x7A, 0x26, 0xDE, 0, 0x2A]
  [0x0B, 0x30, 1, 0] ++ token code.length ++ [0,0,0,0] ++ code ++ [0,0] ++
    [0x41,28,0,0] ++ token 0 ++ token 0 ++ token 262 ++ token 262 ++ token 3 ++
    token tokens.boxRef

/-- The decoded `wideCatch`: 260 `nop`s and the six bytes of `catchBytes`. -/
private def wideMethod : RawMethod :=
  { method 1 false [] ((List.range 260).map (instr · 0) ++ [instr 260 0x14, instr 261 0x7A,
      instr 262 0x26, instr 263 0xDE (.target 264), instr 265 0x2A]) with
    handlers := [⟨0, 262, 262, 264, .catch boxType⟩] }

set_option maxRecDepth 8192 in
/-- The upper length byte belongs to the try, and the upper offset byte to the handler; the
    section kind, size, flags and ranges each bind. -/
theorem wide_catch_decodes :
    bodyMatches (catchEvidence wideCatch) wideMethod [] = true ∧
    ([(wideCatch.set 280 0xC1, BodyError.extraSections), (wideCatch.set 281 27, .invalidSection),
      (wideCatch.set 282 1, .invalidSection), (wideCatch.set 287 1, .unsupportedClause 0x1000000),
      (wideCatch.set 294 1, .invalidClause 0), (wideCatch.set 297 0, .invalidClause 0),
      (wideCatch.take 307, .invalidSection), (wideCatch ++ [0], .invalidSection)].all
        fun (bytes, error) => failsWith (catchEvidence bytes) error wideMethod) = true := by
  decide +kernel
#print axioms wide_catch_decodes

/-- A typed catch inside a finally: the catch leaves both regions for the return, which runs the
    finally on the way out. -/
private def nestedCatchBytes : List Nat :=
  [0x0B,0x30,1,0,7,0,0,0,0,0,0,0, 0x14,0x7A,0x26,0xDE,1,0xDC,0x2A,0,
   1,28,0,0, 0,0,0,0,2,2,0,3] ++ token tokens.boxRef ++ [2,0,0,0,5,5,0,1,0,0,0,0]

/-- The decoded `nestedCatchBytes`, with the inner clause first. -/
private def nestedMethod : RawMethod :=
  { method 1 false [] [instr 0 0x14, instr 1 0x7A, instr 2 0x26, instr 3 0xDE (.target 5),
      instr 5 0xDC, instr 6 0x2A] with
    handlers := [⟨0, 2, 2, 4, .catch boxType⟩, ⟨0, 4, 4, 5, .finally⟩] }

/-- Clauses in the opposite order: the enclosing finally precedes the catch it contains. -/
private def swappedNestedBytes : List Nat :=
  nestedCatchBytes.take 24 ++ nestedCatchBytes.drop 36 ++ (nestedCatchBytes.drop 24).take 12

/-- The nested pair decodes; the finally's kind, reserved operand, range, `endfinally`, section
    length and clause order each bind. -/
theorem nested_catch_finally :
    bodyMatches (catchEvidence nestedCatchBytes) nestedMethod [] = true ∧
    ([(nestedCatchBytes.set 36 4, BodyError.unsupportedClause 4),
      (nestedCatchBytes.set 44 1, .invalidClause 1), (nestedCatchBytes.set 40 4, .invalidClause 1),
      (nestedCatchBytes.set 17 0, .regions (.crossesRegion 4)),
      (nestedCatchBytes.set 20 0x81, .extraSections), (nestedCatchBytes.take 47, .invalidSection),
      (swappedNestedBytes, .regions .misnested)].all
        fun (bytes, error) => failsWith (catchEvidence bytes) error nestedMethod) = true := by
  decide +kernel
#print axioms nested_catch_finally

/-- In `ldarg.0; volatile.; ldind.i4`, the prefix starts at byte one and the load at three.
    A protected range may start at the prefix, but cannot skip it by starting at the load. -/
private def prefixedCatchBytes : List Nat :=
  [0x0B, 0x30, 1, 0, 11, 0, 0, 0, 0, 0, 0, 0,
    2, 0xFE, 0x13, 0x4A, 0x26, 0x14, 0x7A, 0x26, 0xDE, 0, 0x2A, 0,
    1, 16, 0, 0, 0, 0, 1, 0, 6, 7, 0, 3] ++ token tokens.boxRef

/-- The decoded `prefixedCatchBytes`: the try starts at the prefix, index one. -/
private def prefixedMethod : RawMethod :=
  { method 1 false [] [instr 0 0x02, instr 1 0xFE13, instr 3 0x4A, instr 4 0x26, instr 5 0x14,
      instr 6 0x7A, instr 7 0x26, instr 8 0xDE (.target 8), instr 10 0x2A] with
    handlers := [⟨1, 6, 6, 8, .catch boxType⟩] }

/-- A protected range starts at a prefix, never between a prefix and its instruction. -/
theorem catch_boundary_respects_prefixes :
    bodyMatches (catchEvidence prefixedCatchBytes) prefixedMethod [] = true ∧
    failsWith (catchEvidence ((prefixedCatchBytes.set 30 3).set 32 4)) (.invalidClause 0)
      prefixedMethod = true := by
  decide +kernel
#print axioms catch_boundary_respects_prefixes


/-- The method's locals differ from the types the signature token names. -/
theorem rejects_wrong_locals :
    failsWith fatEvidence (.metadata (.localMismatch 0)) { fatMethod with locals := [] } = true ∧
    failsWith fatEvidence (.metadata (.localMismatch 0)) { fatMethod with locals := [uint32] } =
      true := by decide +kernel
#print axioms rejects_wrong_locals

/-- The header names a standalone signature that is not a local variable signature. -/
theorem rejects_a_local_signature_token_that_names_a_call_signature :
    failsWith (evidence (fatBytes.set 8 0x02)) (.metadata (.unsupportedSignature 0 0)) fatMethod =
      true := by
  decide +kernel
#print axioms rejects_a_local_signature_token_that_names_a_call_signature

/-- A tiny header names no locals, so a method that claims some is refused. -/
theorem rejects_locals_without_a_signature :
    failsWith (evidence tinyBytes) (.metadata (.localMismatch 0))
      { tinyMethod with locals := [int32] } = true := by
  decide +kernel
#print axioms rejects_locals_without_a_signature

/-- A method whose attributes differ from its `MethodDef` row. -/
theorem rejects_a_method_with_other_attributes :
    failsWith (evidence tinyBytes) (.metadata (.methodMismatch tokens.main))
      { tinyMethod with attributes := 0x97 } = true := by decide +kernel
#print axioms rejects_a_method_with_other_attributes

/-- A pin of another version than the method's own assembly states fails the conjunct of
    `BodyDecodes` that equates the two, so the pin the method is attributed to must be the
    assembly its rows came from. -/
theorem rejects_a_pin_of_another_version (pins : List AssemblyPin) (method : RawMethod)
    (arguments : List TypeExpr) (signature : String) :
    ¬ BodyDecodes pins {}
      ⟨unsignedAssembly name!"T" 2⟩
      (evidence tinyBytes) method arguments signature :=
  fun decodes => absurd decodes.2.2.1 (by decide)
#print axioms rejects_a_pin_of_another_version

/-- Names the metadata does not resolve to: the body check refuses an owner or base class the
    evidence lists that the rows do not give. -/
theorem rejects_names_the_metadata_does_not_give :
    failsWith { evidence tinyBytes with names := { owner := [65] } }
      (.metadata (.methodMismatch tokens.main)) tinyMethod = true ∧
    failsWith { evidence tinyBytes with
        names := { (evidence tinyBytes).names with bases := [([65], "B")] } }
      (.metadata (.methodMismatch tokens.main)) tinyMethod = true := by decide +kernel
#print axioms rejects_names_the_metadata_does_not_give

/-- The names the metadata gives are tied to the strings the method states: another owner string
    is not what the bytes spell. -/
theorem rejects_an_owner_string_the_names_do_not_spell :
    ¬ (evidence tinyBytes).names.Spell { tinyMethod with owner := ownScope ++ "::Other" } := by
  decide +kernel
#print axioms rejects_an_owner_string_the_names_do_not_spell

/-- Byte `0x24` is not an opcode. -/
theorem rejects_unknown_opcode :
    failsWith (evidence [0x06, 0x24]) (.unknownOpcode 0 0x24) = true := by decide +kernel
#print axioms rejects_unknown_opcode

/-- A prefix byte `0xFE` with nothing after it. -/
theorem rejects_dangling_prefix :
    failsWith (evidence [0x06, 0xFE]) (.truncatedOpcode 0) = true := by decide +kernel
#print axioms rejects_dangling_prefix

/-- A `switch` that declares `0xFFFFFFFF` cases and carries none. -/
theorem rejects_a_switch_without_its_cases :
    failsWith (evidence [0x16, 0x45, 0xFF, 0xFF, 0xFF, 0xFF]) (.truncatedOperand 0) = true := by
  decide +kernel
#print axioms rejects_a_switch_without_its_cases

/-- Only bytes can be body bytes. -/
theorem rejects_a_value_above_255 :
    failsWith (evidence [0x06, 0x100]) .invalidByte = true := by decide +kernel
#print axioms rejects_a_value_above_255
/-! ## The opcode table -/

/-- Every opcode of `Mono.Cecil.Cil.OpCodes`, listed once from Cecil's table, with the operand
    encoding its operand type implies: `InlineNone` is `.none`, `ShortInlineI` is `.signed8`
    for `ldc.i4.s` and `.unsigned8` for `unaligned.` and `no.`, and so on. -/
private def cecilOpcodes : List (Nat × OperandKind) := [
  (0x00, .none), (0x01, .none), (0x02, .none), (0x03, .none),
  (0x04, .none), (0x05, .none), (0x06, .none), (0x07, .none),
  (0x08, .none), (0x09, .none), (0x0A, .none), (0x0B, .none),
  (0x0C, .none), (0x0D, .none), (0x0E, .shortArgument), (0x0F, .shortArgument),
  (0x10, .shortArgument), (0x11, .shortLocal), (0x12, .shortLocal), (0x13, .shortLocal),
  (0x14, .none), (0x15, .none), (0x16, .none), (0x17, .none),
  (0x18, .none), (0x19, .none), (0x1A, .none), (0x1B, .none),
  (0x1C, .none), (0x1D, .none), (0x1E, .none), (0x1F, .signed8),
  (0x20, .signed32), (0x21, .signed64), (0x22, .float32), (0x23, .float64),
  (0x25, .none), (0x26, .none), (0x27, .method), (0x28, .method),
  (0x29, .signature), (0x2A, .none), (0x2B, .shortBranch), (0x2C, .shortBranch),
  (0x2D, .shortBranch), (0x2E, .shortBranch), (0x2F, .shortBranch), (0x30, .shortBranch),
  (0x31, .shortBranch), (0x32, .shortBranch), (0x33, .shortBranch), (0x34, .shortBranch),
  (0x35, .shortBranch), (0x36, .shortBranch), (0x37, .shortBranch), (0x38, .longBranch),
  (0x39, .longBranch), (0x3A, .longBranch), (0x3B, .longBranch), (0x3C, .longBranch),
  (0x3D, .longBranch), (0x3E, .longBranch), (0x3F, .longBranch), (0x40, .longBranch),
  (0x41, .longBranch), (0x42, .longBranch), (0x43, .longBranch), (0x44, .longBranch),
  (0x45, .switch), (0x46, .none), (0x47, .none), (0x48, .none),
  (0x49, .none), (0x4A, .none), (0x4B, .none), (0x4C, .none),
  (0x4D, .none), (0x4E, .none), (0x4F, .none), (0x50, .none),
  (0x51, .none), (0x52, .none), (0x53, .none), (0x54, .none),
  (0x55, .none), (0x56, .none), (0x57, .none), (0x58, .none),
  (0x59, .none), (0x5A, .none), (0x5B, .none), (0x5C, .none),
  (0x5D, .none), (0x5E, .none), (0x5F, .none), (0x60, .none),
  (0x61, .none), (0x62, .none), (0x63, .none), (0x64, .none),
  (0x65, .none), (0x66, .none), (0x67, .none), (0x68, .none),
  (0x69, .none), (0x6A, .none), (0x6B, .none), (0x6C, .none),
  (0x6D, .none), (0x6E, .none), (0x6F, .method), (0x70, .type),
  (0x71, .type), (0x72, .string), (0x73, .method), (0x74, .type),
  (0x75, .type), (0x76, .none), (0x79, .type), (0x7A, .none),
  (0x7B, .field), (0x7C, .field), (0x7D, .field), (0x7E, .field),
  (0x7F, .field), (0x80, .field), (0x81, .type), (0x82, .none),
  (0x83, .none), (0x84, .none), (0x85, .none), (0x86, .none),
  (0x87, .none), (0x88, .none), (0x89, .none), (0x8A, .none),
  (0x8B, .none), (0x8C, .type), (0x8D, .type), (0x8E, .none),
  (0x8F, .type), (0x90, .none), (0x91, .none), (0x92, .none),
  (0x93, .none), (0x94, .none), (0x95, .none), (0x96, .none),
  (0x97, .none), (0x98, .none), (0x99, .none), (0x9A, .none),
  (0x9B, .none), (0x9C, .none), (0x9D, .none), (0x9E, .none),
  (0x9F, .none), (0xA0, .none), (0xA1, .none), (0xA2, .none),
  (0xA3, .type), (0xA4, .type), (0xA5, .type), (0xB3, .none),
  (0xB4, .none), (0xB5, .none), (0xB6, .none), (0xB7, .none),
  (0xB8, .none), (0xB9, .none), (0xBA, .none), (0xC2, .type),
  (0xC3, .none), (0xC6, .type), (0xD0, .token), (0xD1, .none),
  (0xD2, .none), (0xD3, .none), (0xD4, .none), (0xD5, .none),
  (0xD6, .none), (0xD7, .none), (0xD8, .none), (0xD9, .none),
  (0xDA, .none), (0xDB, .none), (0xDC, .none), (0xDD, .longBranch),
  (0xDE, .shortBranch), (0xDF, .none), (0xE0, .none), (0xFE00, .none),
  (0xFE01, .none), (0xFE02, .none), (0xFE03, .none), (0xFE04, .none),
  (0xFE05, .none), (0xFE06, .method), (0xFE07, .method), (0xFE09, .longArgument),
  (0xFE0A, .longArgument), (0xFE0B, .longArgument), (0xFE0C, .longLocal), (0xFE0D, .longLocal),
  (0xFE0E, .longLocal), (0xFE0F, .none), (0xFE11, .none), (0xFE12, .unsigned8),
  (0xFE13, .none), (0xFE14, .none), (0xFE15, .type), (0xFE16, .type),
  (0xFE17, .none), (0xFE18, .none), (0xFE19, .unsigned8), (0xFE1A, .none),
  (0xFE1C, .type), (0xFE1D, .none), (0xFE1E, .none)
]

/-- The opcodes that have an operand encoding: every one-byte value and every `0xFE nn`. -/
private def candidates : List Nat := List.range 256 ++ (List.range 256).map (0xFE00 + ·)

theorem operand_kinds_agree_with_cecil :
    cecilOpcodes.all (fun (opcode, kind) => operandKind opcode == some kind) = true ∧
    (candidates.filter fun opcode => (operandKind opcode).isSome).length =
      cecilOpcodes.length := by
  decide +kernel
#print axioms operand_kinds_agree_with_cecil

/-! ## The extraction's pins -/

/-- The pinned identities a body lists fail the conjunct of `BodyDecodes` that ties them to the
    extraction's pins when they are left out or name another assembly. -/
theorem rejects_pinned_identities_other_than_the_pins (method : RawMethod)
    (arguments : List TypeExpr) (signature : String) :
    ¬ BodyDecodes [pin] {} pin (evidence tinyBytes) method arguments signature ∧
    ¬ BodyDecodes [pin] {} pin
      { evidence tinyBytes with pinned := PinnedIndex.ofIdentities [unsignedAssembly name!"U"] }
      method arguments signature :=
  ⟨fun decodes => absurd decodes.2.2.2.1 (by decide),
    fun decodes => absurd decodes.2.2.2.1 (by decide +kernel)⟩
#print axioms rejects_pinned_identities_other_than_the_pins

/-- The own slice with its reference to `Lib` at version 2, which no carried slice is. -/
private def ownWithLibVersion2 : MetadataSlice :=
  { own.1 with rows := own.1.rows.map fun (key, bytes) =>
      (key, if key == tokenOf Table.assemblyRef 2 then bytes.set 0 2 else bytes) }

/-- Whether checking an operand in the environment the body check builds, with `Lib` pinned,
    fails with exactly this error. -/
private def rejectsWithLibPinned (ownSlice : MetadataSlice) (token : Nat) (operand : RawOperand)
    (error : MetadataError) : Bool :=
  match (do
    let env ← { own := ownSlice, others := [lib] : MethodMetadata }.environment
      (PinnedIndex.ofIdentities [libAssembly])
    checkEntry env 0 token operand) with
  | .error found => found == error
  | .ok _ => false

/-- A reference to another version of a pinned assembly is refused unless that version's slice
    is carried, so it is never read as a platform type. -/
theorem rejects_another_version_of_a_pinned_assembly :
    rejectsWithLibPinned ownWithLibVersion2 tokens.boxRef
      (.type (.atom "Lib, Version=2.0.0.0, Culture=neutral, PublicKeyToken=null" "Lib.Box"
          .classType))
      (.missingSlice tokens.boxRef) = true ∧
    rejectsWithLibPinned own.1 tokens.boxRef (.type (.atom libScope "Lib.Box" .classType))
      (.missingSlice tokens.boxRef) = false := by decide +kernel
#print axioms rejects_another_version_of_a_pinned_assembly

/-- Tables that do not match the slices in number are refused before any decoding. -/
theorem rejects_tables_that_do_not_match_the_slices_in_number :
    failsWith { evidence tinyBytes with tables := [] } (.metadata .tablesMismatch) tinyMethod =
      true ∧
    failsWith { evidence tinyBytes with identities := [] } (.metadata .tablesMismatch)
      tinyMethod = true := by decide +kernel
#print axioms rejects_tables_that_do_not_match_the_slices_in_number

end Tests.BodyDecoding
