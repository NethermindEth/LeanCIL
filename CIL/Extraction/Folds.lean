import CIL.ExceptionType
import CIL.StringLimits
import CIL.Extraction.ValueDecoding
import CIL.Extraction.SpanCalls
import CIL.Extraction.SpanConstructorModels
import CIL.Extraction.RuntimeTypeModels
import CIL.Extraction.StringModels

/-!
# Folded instruction sequences

A closed `typeof(A) == typeof(B)` comparison yields its decided Boolean.
An allowlisted exception construction binds the raised type to the `throw`.
Its `ldnull` operands push the same null object reference as in ordinary code.
A lazily cached delegate passed straight to `String.Create` pushes its target's address.
A local address passed to a span pointer constructor keeps its frame-relative reference.
`foldRoles` finds these sequences from the raw body alone and gives each instruction its role.
The feature and scalar checks then enforce those roles.
-/

namespace CIL.Extraction

open scoped KernelDecisions
attribute [local instance high] numberMemDecidable conditionDecidable

/-- The type operand of `ldtoken` (208). -/
private def typeHandle : RawInstruction → Option TypeExpr
  | ⟨_, 208, .type type⟩ => some type
  | _ => none

/-- Exactly `call Type.GetTypeFromHandle`. -/
private def typeFromHandle (instruction : RawInstruction) : Bool :=
  instruction.opcode == 40 && instruction.operand == .call getTypeFromHandle

/-- Equality polarity of the exact comparison call or reference-equality branch. -/
private def typeComparison (instruction : RawInstruction) : Option Bool :=
  if instruction.opcode == 65025 then
    if instruction.operand == .none then some true else none
  else if instruction.opcode ∈ [46, 51, 59, 64] then
    match instruction.operand with
    | .target _ => some (instruction.opcode == 46 || instruction.opcode == 59)
    | _ => none
  else if instruction.opcode != 40 then none
  else if instruction.operand == .call (runtimeTypeComparison true) then
    some true
  else if instruction.operand == .call (runtimeTypeComparison false) then
    some false
  else none

/-- The exact `typeof(A) == typeof(B)` encoding and its decided result. -/
def typeTest (a b c d e : RawInstruction) : Option Bool := do
  let left ← typeHandle a
  let right ← typeHandle c
  if !typeFromHandle b || !typeFromHandle d then none
  let equality ← typeComparison e
  let same ← sameRuntimeType left right
  return same == equality

/-- Raw instructions that are admitted only as part of a decided type test. -/
def typeTestInstruction (instruction : RawInstruction) : Bool :=
  (instruction.opcode == 208 && instruction.operand matches .type _) ||
    match instruction.operand with
    | .call site => match site.declaringType with
      | .atom _ "System.Type" .classType =>
        site.name == "GetTypeFromHandle" || site.name == "op_Equality" ||
          site.name == "op_Inequality"
      | _ => false
    | _ => false

/-- `ldstr` (114) or `ldnull` (20): a message argument of a folded `throw`. -/
private def messageLoad : RawInstruction → Bool
  | ⟨_, 114, .text _⟩ | ⟨_, 20, .none⟩ => true
  | _ => false

/-- The `System.String` parameter of an exception constructor: a message or a parameter name. -/
def messageParameter : TypeExpr := .object runtimeScope "System.String"

/-- The `System.Exception` parameter of an exception constructor: the inner exception. -/
def innerParameter : TypeExpr := .atom runtimeScope "System.Exception" .classType

/-- The `System.Object` parameter of an exception constructor: the actual argument value. -/
def actualParameter : TypeExpr := .atom runtimeScope "System.Object" .classType

/-- The parameter lists of the constructors a folded `throw` may call for each member; the
    members only instructions raise admit none. -/
def admittedParameters : ExceptionType → List (List TypeExpr)
  | .baseException | .invalidOperation =>
    [[], [messageParameter], [messageParameter, innerParameter]]
  | .systemException | .applicationException | .arithmetic | .divideByZero | .overflow
  | .notSupported | .notImplemented | .indexOutOfRange | .nullReference | .format =>
    [[], [messageParameter]]
  | .argument =>
    [[], [messageParameter], [messageParameter, messageParameter],
      [messageParameter, innerParameter], [messageParameter, messageParameter, innerParameter]]
  | .argumentNull => [[], [messageParameter], [messageParameter, messageParameter]]
  | .argumentOutOfRange =>
    [[], [messageParameter], [messageParameter, messageParameter],
      [messageParameter, innerParameter], [messageParameter, actualParameter, messageParameter]]
  | .invalidCast | .arrayTypeMismatch | .outOfMemory => []

/-- Resolve an allowlisted System.Runtime exception constructor from the closed member
    and its declared MemberRef signature. Its printed target must identify the same overload. -/
def exceptionConstructor? (site : CallSite) : Option ExceptionType := do
  guard (site.declared == site.method.signature 0x20 && site.hasThis && !site.returnsValue &&
    site.returnType == .void && site.method.name == name!".ctor" && site.method.genericArity == 0 &&
    site.method.methodArguments.isEmpty && site.typeArguments.isEmpty && site.ownerArgumentCount == 0 &&
    !site.staticVirtualInterfaceSlot && site.parameterCount == site.parameterTypes.length)
  let raised ← exceptionOwner? site.declaringType
  let .external signature := site.target | none
  guard (site.parameterTypes ∈ admittedParameters raised)
  let names := site.parameterTypes.map fun type =>
    match type with
    | .primitive type => type.display
    | .atom _ name _ => name
    | .object .. => "System.String" -- The only class parameter in admittedParameters.
    | _ => ""
  guard (signature == spelled! "{runtimeScope}::System.Void {raised.ownerName}::.ctor(\
    {",".intercalate names})")
  return raised

/-- The operands of the constructor are the permitted literal or null loads at this throw. -/
private def raisedType (count : Nat) (arguments : List RawInstruction)
    (instruction : RawInstruction) : Option ExceptionType :=
  if 3 < count then none else match instruction with
  | ⟨_, 115, .call site⟩ =>
    if site.parameterCount == count && arguments.length == count &&
      (arguments.zip site.parameterTypes).all (fun (argument, parameter) =>
        parameter == messageParameter || argument.opcode == 20) then exceptionConstructor? site
    else none
  | _ => none

/-- One beyond the largest admitted message arity; reaching it rules out a throw fold. -/
private def throwMessageLimit : Nat := 4

/-- `throw new E(...)` with only string or null arguments: the argument count and raised type. -/
def throwFold (code : List RawInstruction) : Option (Nat × ExceptionType) :=
  let count := ((code.take throwMessageLimit).takeWhile messageLoad).length
  if count == throwMessageLimit then none else
  match code.drop count with
  | constructor :: ⟨_, 122, .none⟩ :: _ =>
    (count, ·) <$> raisedType count (code.take count) constructor
  | _ => none

/-- Admitted exception constructors never consume more than three literal/null arguments. -/
private theorem raisedType_large (count : Nat) (arguments : List RawInstruction)
    (instruction : RawInstruction) (large : 3 < count) :
    raisedType count arguments instruction = none := by
  simp [raisedType, large]

#print axioms raisedType_large

/-- Bounding message-prefix inspection preserves the original unrestricted fold test. -/
theorem throwFold_eq_takeWhile (code : List RawInstruction) :
    throwFold code =
      let count := (code.takeWhile messageLoad).length
      match code.drop count with
      | constructor :: ⟨_, 122, .none⟩ :: _ =>
        (count, ·) <$> raisedType count (code.take count) constructor
      | _ => none := by
  unfold throwFold throwMessageLimit
  rw [← List.take_takeWhile, List.length_take]
  by_cases short : (code.takeWhile messageLoad).length ≤ 3
  · have bound : min 4 (code.takeWhile messageLoad).length =
        (code.takeWhile messageLoad).length := by omega
    have notFour : (code.takeWhile messageLoad).length ≠ 4 := by omega
    simp only [bound, beq_iff_eq, notFour, ↓reduceIte]
  · have bound : min 4 (code.takeWhile messageLoad).length = 4 := by omega
    have large : 3 < (code.takeWhile messageLoad).length := by omega
    simp only [bound, beq_self_eq_true, ↓reduceIte]
    split <;> simp [raisedType_large _ _ _ large]

#print axioms throwFold_eq_takeWhile

/-- Replace the text at each `ldstr` site, preserving the instruction offset and operand form. -/
def RawInstruction.mapLiteral (translate : Nat → String → String) (raw : RawInstruction) :
    RawInstruction :=
  { raw with operand := match raw.opcode, raw.operand with
      | 114, .text text => .text (translate raw.offset text)
      | _, operand => operand }

/-- Translating any subset of string loads preserves the recognised exception type and the
    number of argument instructions consumed, for every body and constructor signature. -/
theorem throwFold_map_literals (translate : Nat → String → String) (code : List RawInstruction) :
    throwFold (code.map (RawInstruction.mapLiteral translate)) = throwFold code := by
  let change := RawInstruction.mapLiteral translate
  have sameLoad : messageLoad ∘ change = messageLoad := by
    funext raw
    obtain ⟨offset, opcode, operand⟩ := raw
    by_cases literal : opcode = 114
    · subst opcode
      cases operand <;> rfl
    · simp [change, RawInstruction.mapLiteral, literal]
  have sameConstructor (count : Nat) (args : List RawInstruction) (raw : RawInstruction) :
      raisedType count (args.map change) (change raw) = raisedType count args raw := by
    obtain ⟨offset, opcode, operand⟩ := raw
    by_cases literal : opcode = 114
    · subst opcode
      cases operand <;> rfl
    · by_cases constructor : opcode = 115
      · subst opcode
        cases operand <;> simp [change, RawInstruction.mapLiteral, raisedType]
        rw [List.length_map, List.zip_map_left, List.all_map]
        rfl
      · simp [change, RawInstruction.mapLiteral, literal, raisedType, constructor]
  change throwFold (code.map change) = _
  rw [throwFold_eq_takeWhile, throwFold_eq_takeWhile, List.takeWhile_map, sameLoad,
    List.length_map]
  simp only [← List.map_drop, ← List.map_take]
  generalize (code.takeWhile messageLoad).length = count
  cases code.drop count with
  | nil => rfl
  | cons ctor tail =>
    cases tail with
    | nil => rfl
    | cons next rest =>
      obtain ⟨offset, opcode, operand⟩ := next
      by_cases literal : opcode = 114
      · subst opcode
        cases operand <;> rfl
      · have fixed : change ⟨offset, opcode, operand⟩ = ⟨offset, opcode, operand⟩ := by
          simp [change, RawInstruction.mapLiteral, literal]
        simp only [List.map_cons, fixed]
        by_cases throws : opcode = 122
        · subst opcode
          cases operand <;> try rfl
          simp only [sameConstructor]
        · simp [throws]

#print axioms throwFold_map_literals

/-- The local whose address an `ldloca` (18 or 65037) takes. -/
def addressedLocal (instruction : RawInstruction) : Option Nat :=
  if instruction.opcode == 18 || instruction.opcode == 65037 then localIndex instruction
  else none

/-- The local an `ldloca` names, when its encoding carries it. -/
private def encodedAddressedLocal (instruction : RawInstruction) : Option Nat :=
  (addressedLocal instruction).filter (· < operandIndexBound instruction.opcode)

/-- The value an `ldc.i4` of any form pushes, when its operand fits its encoding. -/
def int32Constant? (instruction : RawInstruction) : Option Int :=
  match instruction.opcode, instruction.operand with
  | 31, .integer value => if -128 ≤ value ∧ value < 128 then some value else none
  | 32, .integer value => if -(2 ^ 31) ≤ value ∧ value < 2 ^ 31 then some value else none
  | opcode, .none => if 21 ≤ opcode ∧ opcode ≤ 30 then some ((opcode : Int) - 22) else none
  | _, _ => none

/-- A hole loads a constant, an argument or a local distinct from the handler. -/
private def formattedOperand (handler : Nat) (instruction : RawInstruction) : Bool :=
  (int32Constant? instruction).isSome ||
    (instruction.opcode == 33 && instruction.operand matches .integer _) ||
    (argumentOperation instruction matches some (.load _)) ||
    ([6, 7, 8, 9, 17, 65036].contains instruction.opcode &&
      (encodedLocal instruction).any (· != handler))

/-- Default formatting of these types runs no user code under the current culture premise. -/
private def formattedPrimitive : TypeExpr → Bool
  | .primitive type =>
    match type with
    | .char | .sbyte | .byte | .int16 | .uint16 | .int32 | .uint32 | .int64 | .uint64 => true
    | _ => false
  | _ => false

/-- The name a carried CoreLib signature gives a primitive or `System.String`. -/
private def coreLibraryType : TypeExpr → TypeExpr
  | .primitive type => .atom coreLibraryScope type.display .valueType
  | .object scope name => .object (if scope == runtimeScope then coreLibraryScope else scope) name
  | type => type

/-- A handler call whose MemberRef links to the carried MethodDef `definition`. Its declared
    signature keeps the caller's names, as does the closed signature of a generic method. -/
def CallSite.bindHandler (site : CallSite) (definition : Nat) : CallSite :=
  let named := if site.method.genericArity == 0 then coreLibraryType else id
  { site with
    method := { site.method with
      owner := coreInterpolationHandler, returnType := named site.returnType,
      parameters := site.parameterTypes.map named }
    target := .managed definition }

/-- The handler's name and the names in a nongeneric method's closed signature. They come from
    System.Runtime for an external member and from CoreLib for a member linked to its definition. -/
private def handlerNames : MethodId → TypeExpr × (TypeExpr → TypeExpr)
  | .external _ => (interpolationHandler, id)
  | .managed _ => (coreInterpolationHandler, coreLibraryType)

/-- A direct call to a nongeneric handler method with the required signature. -/
private def handlerCall (name : MetadataName) (parameters : List TypeExpr) (result : TypeExpr)
    (instruction : RawInstruction) : Bool :=
  match instruction.opcode, instruction.operand with
  | 40, .call site =>
    let (handler, named) := handlerNames site.target
    site.declaringType == handler && site.method.name == name && site.hasThis &&
      site.method.genericArity == 0 && site.method.methodArguments.isEmpty &&
      site.typeArguments.isEmpty && site.ownerArgumentCount == 0 &&
      !site.staticVirtualInterfaceSlot &&
      site.parameterTypes == parameters.map named && site.parameterCount == parameters.length &&
      site.returnType == named result && site.returnsValue == (result != .void) &&
      site.declared == ({ convention := 0x20, returnType := result, parameters } : OpenSignature)
  | _, _ => false

/-- A direct call of the handler's `AppendFormatted<T>(T)` for a supported primitive. -/
private def formattedCall (instruction : RawInstruction) : Bool :=
  match instruction.opcode, instruction.operand with
  | 40, .call site =>
    site.declaringType == (handlerNames site.target).1 &&
      site.method.name == name!"AppendFormatted" &&
      site.hasThis && site.method.genericArity == 1 && site.ownerArgumentCount == 0 &&
      !site.staticVirtualInterfaceSlot &&
      (match site.method.methodArguments, site.typeArguments, site.parameterTypes with
        | [argument], [type], [parameter] =>
          formattedPrimitive argument && type == argument && parameter == argument
        | _, _, _ => false) &&
      site.parameterCount == 1 && site.returnType == .void && !site.returnsValue &&
      site.declared ==
        ({ convention := 0x30, returnType := .void, parameters := [.parameter 0] } : OpenSignature)
  | _, _ => false


/-- An instruction's part in a folded sequence. -/
inductive FoldRole where
  /-- The first instruction of the sequence, which may be a branch target. -/
  | head
  /-- A later operand entered only from the preceding instruction. -/
  | interior
  /-- A live string argument may be a branch target only when it starts the throw. -/
  | parameterName (entry : Bool)
  /-- An initial type token whose identity is known at a closed comparison. -/
  | typeHead
  /-- A type token or conversion inside a closed type comparison. -/
  | typeOperand
  /-- The comparison produces this known Boolean. -/
  | result (value : Bool)
  /-- A reference-equality branch over two closed typeof values takes this decided edge. -/
  | typeBranch (taken : Bool)
  /-- The raw `throw`: raises the type bound by the exact folded operands. -/
  | raise (exception : ExceptionType)
  /-- An unchanged argument push protected from non-fallthrough entry. -/
  | argument
  /-- A direct managed call whose prefix requests frame retirement before transfer. -/
  | tailCall
  /-- A no-op in an interpolation or its direct throw. Only the first may be a branch target. -/
  | interpolation (entry : Bool)
  /-- The next handler address drops the value left by a folded `AppendFormatted`. -/
  | consumed
  /-- `ToStringAndClear` pushes a fresh string. -/
  | freshString
  /-- A branch enters this candidate after its head, so none of its roles may execute. -/
  | blocked
  deriving DecidableEq, Repr

/-- The instruction fixed by a fold role. -/
def Instruction.ofRole? (role : FoldRole) (previous : Option RawInstruction)
    (raw : RawInstruction) : Option Instruction :=
  match role with
  | .head | .interior =>
    if raw.opcode == 20 then
      if raw.operand == .none then some .ldnull else none
    else some .nop
  | .parameterName _ | .typeHead | .typeOperand | .result _ | .typeBranch _ =>
    Instruction.ofRaw? previous raw
  | .raise exception => some (.throw (some exception))
  | .argument => Instruction.ofRaw? previous raw
  | .tailCall => if raw.opcode == 40 || raw.opcode == 41 then Instruction.ofRaw? previous raw
      else none
  | .interpolation _ => some .nop
  | .consumed => if raw.opcode == 18 || raw.opcode == 65037 then some .pop else none
  | .freshString => some .newString
  | .blocked => none

/-- A successful fold decoder never emits an opcode-tagged hole. -/
theorem Instruction.ofRole?_ne_unadmitted (role : FoldRole) (previous : Option RawInstruction)
    (raw : RawInstruction) (opcode : Nat) :
    Instruction.ofRole? role previous raw ≠ some (.unadmitted opcode) := by
  intro decoded
  cases role <;> simp only [Instruction.ofRole?] at decoded
  all_goals repeat' first
    | exact Instruction.ofRaw?_ne_unadmitted _ _ _ decoded
    | split at decoded
    | cases decoded

#print axioms Instruction.ofRole?_ne_unadmitted

/-- No fold role turns a call-family opcode into `.pop`. -/
theorem Instruction.ofRole?_ne_pop_of_call {role : FoldRole} {previous : Option RawInstruction}
    {raw : RawInstruction}
    (isCall : raw.opcode = 40 ∨ raw.opcode = 41 ∨ raw.opcode = 111 ∨ raw.opcode = 115) :
    Instruction.ofRole? role previous raw ≠ some .pop := by
  intro decoded
  cases role <;> simp only [Instruction.ofRole?] at decoded
  all_goals repeat' first
    | exact Instruction.ofRaw?_ne_pop_of_call isCall decoded
    | split at decoded
    | (simp only [Bool.or_eq_true, beq_iff_eq] at *; omega)
    | cases decoded

#print axioms Instruction.ofRole?_ne_pop_of_call

/-- Calls and static field operands need the method's bindings or profile to decode. -/
def boundSite (raw : RawInstruction) : Bool :=
  methodTokenCall raw.opcode || raw.opcode == 126 || raw.opcode == 127 ||
    raw.opcode == 128 || raw.opcode == 208 && (raw.operand matches .field ..)

/-- These roles determine the entire instruction, including a call inside a fold. -/
def foldOwnsSite : Option FoldRole → Bool
  | some .head | some .interior | some (.interpolation _) | some .freshString => true
  | _ => false

/-- Bound operands outside a recognized fold use their site decoder. -/
def Instruction.withSiteDecoder (roles : Array (Option FoldRole))
    (live : Nat → Bool) (decodeSite : SiteDecoder) :
    SiteDecoder := fun pc previous raw =>
  if !live pc then .unadmitted raw.opcode
  else
    let role := (indexedRead? roles pc).join
    if boundSite raw && !foldOwnsSite role then decodeSite pc previous raw
    else match role with
    | none => Instruction.ofClosedValue previous raw
    | some .blocked =>
      if raw.opcode == 122 then .unadmitted raw.opcode else Instruction.ofClosedValue previous raw
    | some role => (Instruction.ofRole? role previous raw).getD (.unadmitted raw.opcode)

/-- Keep the string allocation even when an immediate throw observes only the exception type.
    No branch may reach the constructor or throw without going through this interpolation. -/
private def interpolationResult : List RawInstruction → List FoldRole
  | ⟨_, 115, .call site⟩ :: ⟨_, 122, .none⟩ :: _ =>
    if site.parameterTypes == [messageParameter] && exceptionConstructor? site == some .argument
    then [.freshString, .interpolation false, .raise .argument]
    else [.freshString]
  | _ => [.freshString]

/-- The segment roles, total literal length in UTF-16 units and number of formatted values.
    A pending formatted value stays on the stack until the next handler address drops it. -/
private def interpolationSegments (handler : Nat) (pending : Bool) :
    List RawInstruction → Option (List FoldRole × Nat × Nat)
  | address :: load :: call :: rest =>
    let entered := if pending then FoldRole.consumed else .interpolation false
    if encodedAddressedLocal address != some handler then none
    else if handlerCall name!"ToStringAndClear" [] messageParameter load then
      some (entered :: interpolationResult (call :: rest), 0, 0)
    else if load.opcode == 114 &&
        handlerCall name!"AppendLiteral" [messageParameter] .void call then
      (match load.operand with
        | .text text => (interpolationSegments handler false rest).map fun (roles, units, holes) =>
            (entered :: .interpolation false :: .interpolation false :: roles,
              (CIL.utf16Units text).length + units, holes)
        | _ => none)
    else if formattedOperand handler load && formattedCall call then
      (interpolationSegments handler true rest).map fun (roles, units, holes) =>
        (entered :: .argument :: .interpolation false :: roles, units, holes + 1)
    else none
  | [address, call] =>
    if encodedAddressedLocal address == some handler &&
        handlerCall name!"ToStringAndClear" [] messageParameter call then
      some ([if pending then .consumed else .interpolation false, .freshString], 0, 0)
    else none
  | _ => none

/-- A hole needs at most 20 unsigned digits or 19 digits and up to 13 UTF-16 sign units. -/
private def formattedUnitLimit : Nat := 32

/-- Even the longest permitted formatting fits a string and the handler's initial buffer
    estimate (11 code units per hole) fits an array. -/
def interpolationFits (literalUnits holes : Nat) : Bool :=
  decide (literalUnits + formattedUnitLimit * holes ≤ CIL.Safety.maxStringLength)

/-- The roles of a complete default handler sequence with matching literal and hole counts.
    At least one formatted value ensures the result is nonempty. -/
def interpolationFold : List RawInstruction → Option (List FoldRole)
  | address :: literalLength :: holeCount :: constructor :: rest => do
    let length ← int32Constant? literalLength
    let count ← int32Constant? holeCount
    let handler ← encodedAddressedLocal address
    guard (handlerCall name!".ctor" [.primitive .int32, .primitive .int32] .void constructor)
    let (roles, units, holes) ← interpolationSegments handler false rest
    guard (holes != 0 && length == Int.ofNat units && count == Int.ofNat holes &&
      interpolationFits units holes)
    return .interpolation true :: .interpolation false :: .interpolation false ::
      .interpolation false :: roles
  | _ => none

/-- `D::.ctor(object, native int)`, the constructor of the delegate type `D`. -/
def delegateConstructor (delegate : TypeExpr) : MethodRef :=
  { owner := delegate, name := name!".ctor", hasThis := true, genericArity := 0,
    returnType := .void, parameters := [actualParameter, .primitive .intPtr] }

/-- Whether the compiler's lazily cached delegate passed to `String.Create` starts at `pc`.
    The window is `ldsfld cache; dup; brtrue call; pop; ldsfld receiver; ldftn target`.
    It goes on with `newobj D::.ctor(object, native int); dup; stsfld cache`.
    The `call` at `pc + 9` is the branch's target.
    The cache and the receiver are static fields of the target's class.
    The cache holds the delegate type that `String.Create` takes. -/
def delegateCacheFold (pc : Nat) : List RawInstruction → Bool
  | ⟨_, 126, cache⟩ :: ⟨_, 37, .none⟩ :: ⟨_, branch, .target merge⟩ :: ⟨_, 38, .none⟩ ::
      ⟨_, 126, .field owner _ receiver _ true⟩ :: ⟨_, 65030, .call target⟩ ::
      ⟨_, 115, .call constructor⟩ :: ⟨_, 37, .none⟩ :: ⟨_, 128, stored⟩ ::
      ⟨_, 40, .call consumer⟩ :: _ =>
    match cache with
    | .field cacheOwner _ delegate _ true =>
      (branch == 45 || branch == 58) && merge == pc + 9 && stored == cache &&
        cacheOwner == owner && receiver == owner && target.hasThis &&
        target.method.genericArity == 0 &&
        target.declaringType == owner && constructor.method == delegateConstructor delegate &&
        (stringCreateCallback? consumer.method).isSome &&
        consumer.method.parameters.getLast? == some delegate
    | _ => false
  | _ => false

/-- The roles of a cached delegate fold: its loads, test and store are `nop`.
    Only the `ldftn` remains, so the call receives the target's address. -/
def delegateCacheRoles : List (Option FoldRole) :=
  [some .head, some .interior, some .interior, some .interior, some .interior, some .argument,
    some .interior, some .interior, some .interior]

/-- A span constructor accepting a pointer and a length, with its exact external binding. -/
def spanPointerConstructor (site : CallSite) : Bool :=
  site.name == ".ctor" && site.parameterTypes.head? == some (.pointer .void) &&
    spanConstructorEntries.any (·.bindsSite site)

/-- Only a local address followed by `conv.u`, one length push and the bound span constructor
    can keep the reference in place of an integer conversion. -/
private def localSpanPointer (address : RawInstruction) : List RawInstruction → Bool
  | ⟨_, 224, .none⟩ :: length :: ⟨_, 115, .call site⟩ :: _ =>
    (encodedAddressedLocal address).isSome &&
      ((int32Constant? length).isSome || (argumentOperation length matches some (.load _)) ||
        length.opcode ∈ [6, 7, 8, 9, 17, 65036]) && spanPointerConstructor site
  | _ => false

/-- The raw head determines which bounded instruction window can form a fold. -/
private inductive FoldHead where
  | exception | nameArgument | tailPrefix | typeHandle | localAddress | delegateCache

/-- Only these instructions can start a folded sequence. -/
private def foldHead? : Nat → Option FoldHead
  | 20 | 114 | 115 => some .exception
  | 18 | 65037 => some .localAddress
  | 65044 => some .tailPrefix
  | 208 => some .typeHandle
  | 126 => some .delegateCache
  | 14 | 65033 => some .nameArgument
  | opcode => if 2 ≤ opcode && opcode ≤ 5 then some .nameArgument else none

/-- The roles of a literal message and a parameter-name load passed to an exception constructor.
    `ArgumentException` takes the message first and `ArgumentOutOfRangeException` takes it last.
    Scalar flow checks that the load reads a declared string parameter. -/
private def namedThrow (first : RawInstruction) (tail : List RawInstruction) :
    Option (List (Option FoldRole)) := do
  let second :: ⟨_, 115, .call site⟩ :: ⟨_, 122, .none⟩ :: _ := tail | none
  guard (site.parameterTypes == [messageParameter, messageParameter])
  let raised ← exceptionConstructor? site
  let (message, name, firstRole, secondRole) ← match raised with
    | .argument => some (first, second, FoldRole.head, FoldRole.parameterName false)
    | .argumentOutOfRange => some (second, first, .parameterName true, .interior)
    | _ => none
  guard (message.opcode == 114 && (message.operand matches .text _))
  guard (argumentOperation name matches some (.load _))
  return [some firstRole, some secondRole, some .interior, some (.raise raised)]

/-- The roles of a fold starting at `a`, at `pc`. -/
private def foldAt (pc : Nat) (a : RawInstruction) (tail : List RawInstruction) :
    Option (List (Option FoldRole)) :=
  match foldHead? a.opcode with
  | some .exception =>
    match throwFold (a :: tail) with
    | some (count, raised) =>
      some (some .head :: List.replicate count (some .interior) ++ [some (.raise raised)])
    | none => if a.opcode == 114 then namedThrow a tail else none
  | some .nameArgument =>
    if tail.head?.any (·.opcode == 114) then namedThrow a tail else none
  | some .tailPrefix => match a.operand, tail with
    | .none, ⟨_, 41, .indirectCall _ _ false false 0⟩ :: ⟨_, 42, .none⟩ :: _ =>
      some [some .head, some .tailCall, some .argument]
    | .none, ⟨_, 40, .call site⟩ :: ⟨_, 42, .none⟩ :: _ => match site.target with
      | .managed _ => some [some .head, some .tailCall, some .argument]
      | _ => none
    | _, _ => none
  | some .typeHandle => match tail with
    | b :: c :: d :: e :: _ => (typeTest a b c d e).map fun value =>
      [some .typeHead, some .typeOperand, some .typeOperand, some .typeOperand,
        some (if e.opcode == 40 || e.opcode == 65025 then .result value else .typeBranch value)]
    | _ => none
  | some .localAddress =>
    if localSpanPointer a tail then some [none, some .interior]
    else (interpolationFold (a :: tail)).map (·.map some)
  | some .delegateCache =>
    if delegateCacheFold pc (a :: tail) then some delegateCacheRoles else none
  | _ => none

/-- A non-fallthrough edge may enter ordinary code or the head of a fold. -/
def foldEntry : Option (Option FoldRole) → Bool
  | some none | some (some .head) | some (some .typeHead) | some (some (.interpolation true))
  | some (some (.parameterName true)) => true
  | _ => false

/-- Assign all roles of a candidate together, using every encoded target in the body. -/
private def foldRolesFrom (targeted : Nat → Bool) :
    Nat → List (Option FoldRole) → List RawInstruction → List (Option FoldRole)
  | _, _, [] => []
  | pc, role :: pending, _ :: tail => role :: foldRolesFrom targeted (pc + 1) pending tail
  | pc, [], first :: tail =>
    match foldAt pc first tail with
    | some (head :: rest) =>
      if (rest.zipIdx (pc + 1)).all (fun (role, atPc) => !targeted atPc || foldEntry (some role))
      then head :: foldRolesFrom targeted (pc + 1) rest tail
      else some .blocked :: foldRolesFrom targeted (pc + 1)
        (List.replicate rest.length (some .blocked)) tail
    | _ => none :: foldRolesFrom targeted (pc + 1) [] tail

/-- Roles derived from raw instructions and their branch targets. -/
def foldRoles (code : List RawInstruction) : List (Option FoldRole) :=
  let targets := Std.TreeSet.ofList (branchTargets code) compare
  foldRolesFrom targets.contains 0 [] code

/-- An instruction that starts no fold, including an ordinary local address load. -/
private def plainHead (pc : Nat) (first : RawInstruction) (rest : List RawInstruction) : Bool :=
  match foldHead? first.opcode with
  | none => true
  | some .localAddress | some .nameArgument | some .delegateCache =>
    (foldAt pc first rest).isNone
  | some _ => false

/-- A plain head starts no fold. -/
private theorem foldAt_none_of_plainHead {pc : Nat} {first : RawInstruction}
    {rest : List RawInstruction} (plain : plainHead pc first rest = true) :
    foldAt pc first rest = none := by
  unfold plainHead at plain
  split at plain
  · rename_i head
    simp only [foldAt, head]
  · exact Option.isNone_iff_eq_none.mp plain
  · exact Option.isNone_iff_eq_none.mp plain
  · exact Option.isNone_iff_eq_none.mp plain
  · cases plain

#print axioms foldAt_none_of_plainHead

/-- Whether the suffix is plain at its original position, which fixes delegate branch targets. -/
private def plainBodyFrom (pc : Nat) : List RawInstruction → List Bool → Bool
  | [], _ => true
  | first :: rest, true :: live =>
    !boundSite first && plainHead pc first rest && plainBodyFrom (pc + 1) rest live
  | _, _ => false

/-- Every raw instruction is live and independent of call claims and folded sequences. -/
def plainBody : List RawInstruction → List Bool → Bool := plainBodyFrom 0

/-- At each plain site the mask is live, the role is absent, and no call claim applies. -/
theorem plainBody_at {closed : RawMethod} {reachable : List Bool}
    (plain : plainBody closed.code reachable)
    {pc : Nat} {raw : RawInstruction} (found : closed.code[pc]? = some raw) :
    reachable[pc]? = some true ∧ boundSite raw = false ∧
      (foldRoles closed.code)[pc]? = some none := by
  let targeted := (Std.TreeSet.ofList (branchTargets closed.code) compare).contains
  suffices walk : ∀ (code : List RawInstruction) (mask : List Bool) (start index : Nat),
      plainBodyFrom start code mask = true → code[index]? = some raw →
        mask[index]? = some true ∧ boundSite raw = false ∧
          (foldRolesFrom targeted start [] code)[index]? = some none by
    exact walk closed.code reachable 0 pc plain found
  intro code
  induction code with
  | nil => simp
  | cons first rest ih =>
    intro mask start index checked atIndex
    cases mask with
    | nil => cases checked
    | cons head tail =>
      cases head with
      | false => cases checked
      | true =>
        simp only [plainBodyFrom, Bool.and_eq_true, Bool.not_eq_true'] at checked
        simp only [foldRolesFrom, foldAt_none_of_plainHead checked.1.2]
        cases index with
        | zero =>
          obtain rfl := Option.some.inj atIndex
          exact ⟨rfl, checked.1.1, rfl⟩
        | succ index => exact ih tail (start + 1) index checked.2 atIndex

#print axioms plainBody_at

/-- At a live pc whose fold role fixes its instruction and whose operand the method's bindings do
    not decode, code decoded through `withSiteDecoder` holds the instruction the role fixes. -/
theorem Instruction.withSiteDecoder_role {code : List RawInstruction}
    {roles : List (Option FoldRole)} {live : Nat → Bool} {decodeSite : SiteDecoder}
    {pc : Nat} {instruction : RawInstruction} {role : FoldRole} {emitted : Instruction}
    (rawAt : code[pc]? = some instruction) (roleAt : roles[pc]? = some (some role))
    (decoded : (Instruction.ofRawCode none code
      (Instruction.withSiteDecoder roles.toArray live decodeSite))[pc]? = some emitted)
    (direct : (boundSite instruction && !foldOwnsSite (some role)) = false)
    (unblocked : role ≠ .blocked) (present : ∀ opcode, emitted ≠ .unadmitted opcode) :
    Instruction.ofRole? role (rawBefore (code[·]?) pc) instruction = some emitted := by
  rw [Instruction.ofRawCode_getElem? code pc _, Instruction.ofRawAt, rawAt] at decoded
  have same := Option.some.inj decoded
  simp only [Instruction.withSiteDecoder, indexedRead?_eq, List.getElem?_toArray, roleAt,
    Option.join_some, direct] at same
  cases active : live pc with
  | false =>
    simp only [active, Bool.not_false, ite_true] at same
    exact absurd same.symm (present _)
  | true =>
    simp only [active, Bool.not_true, Bool.false_eq_true, ite_false] at same
    cases role with
    | blocked => exact absurd rfl unblocked
    | _ =>
      cases found : Instruction.ofRole? _ (rawBefore (code[·]?) pc) instruction with
      | none => simp only [found, Option.getD_none] at same; exact absurd same.symm (present _)
      | some value => simp only [found, Option.getD_some] at same; rw [same]

#print axioms Instruction.withSiteDecoder_role
end CIL.Extraction
