import CIL.Extraction.DecodedMethod
import CIL.Safety.LiteralImage
import CIL.Safety.StepComposition

/-!
# `String.Create` and cached delegates

`String.Create(length, state, action)` runs as .NET 11 runs it.
A negative length throws `ArgumentOutOfRangeException`.
Zero loads the interned empty literal without running the callback.
A length above `CORINFO_String_MaxLength` throws `OutOfMemoryException`.
Any other length creates a string of zero code units.
It then enters the callback that the catalog names for the action's address.
The callback gets a null receiver, a writable span of the string and the state.
The string is left for the caller.
The compiler's lazily cached delegate before the call folds into the `ldftn` of its target.
-/

namespace Tests.StringCreate
open CIL CIL.Extraction CIL.Safety

/-- The assembly scope of the fixture. -/
private def owner := "Fixture, Version=1.0.0.0, Culture=neutral, PublicKeyToken=null"

/-- The compiler's class holding the fixture's lambdas. -/
private def lambdas : TypeExpr := .object owner "Fixture/<>c"

/-- The state the fixture passes, a character. -/
private def state : TypeExpr := .primitive .char

/-- `SpanAction<char, char>`. -/
private def action : TypeExpr := charSpanActionType state

/-- The cache of the delegate, `<>c.<>9__6_0`. -/
private def cache : RawOperand := .field lambdas 1 action name!"<>9__6_0" true

/-- The singleton receiver, `<>c.<>9`. -/
private def receiver : RawOperand := .field lambdas 0 lambdas name!"<>9" true

/-- The lambda `(span, value) => span.Fill(value)`, an instance method of `<>c`. -/
private def lambda : MethodRef :=
  { owner := lambdas, name := name!"<Repeat>b__6_0", hasThis := true, genericArity := 0,
    returnType := .void, parameters := [charSpanType, state] }

/-- A call operand of `method`. -/
private def operand (method : MethodRef) (target : MethodId) (arguments : List TypeExpr := []) :
    RawOperand :=
  .call {
    method := method
    declared := method.signature (if method.hasThis then 0x20 else 0)
    target := target
    typeArguments := arguments
    parameterCount := method.parameters.length
    returnsValue := method.returnType != .void }

/-- The address operand of the lambda. -/
private def address : RawOperand := operand lambda (.managed 0x06000601)

/-- The delegate constructor. -/
private def constructor : RawOperand :=
  operand (delegateConstructor action) (.external "System.Runtime::SpanAction`2::.ctor")

/-- `String.Create<char>`. -/
private def create : RawOperand :=
  operand (stringCreateMethod state) (.external "System.Runtime::System.String::Create") [state]

/-- A raw instruction without its offset. -/
private def i (opcode : Nat) (operand : RawOperand := .none) : RawInstruction :=
  ⟨0, opcode, operand⟩

/-- `Repeat(int count, char fill)` as the compiler emits it, with its parts replaceable.
    The cached delegate's test branches to `merge`.
    The window stores `stored` and calls `consumer`, and `final` follows the call. -/
private def repeatCode (merge : Nat := 11) (stored : RawOperand := cache)
    (consumer : RawOperand := create) (final : RawInstruction := i 42) : List RawInstruction :=
  [i 2, i 3, i 126 cache, i 37, i 45 (.target merge), i 38, i 126 receiver, i 65030 address,
    i 115 constructor, i 37, i 128 stored, i 40 consumer, final]

/-- The exact window folds: its loads, test and store are `nop`, and only the `ldftn` remains. -/
theorem cache_folds :
    foldRoles repeatCode = [none, none] ++ delegateCacheRoles ++ [none, none] := by
  decide +kernel

#print axioms cache_folds

/-- A test that skips past the call does not fold, nor does a store to another field.
    A call of another method does not fold, nor does a window that a branch enters. -/
theorem cache_mismatches :
    (foldRoles (repeatCode 12)).take 3 = [none, none, none] ∧
    (foldRoles (repeatCode (stored := receiver))).take 3 = [none, none, none] ∧
    (foldRoles (repeatCode (consumer := operand lambda (.managed 0x06000601)))).take 3 =
      [none, none, none] ∧
    ((foldRoles (repeatCode (final := i 43 (.target 5)))).drop 2).take 9 =
      List.replicate 9 (some .blocked) := by
  decide +kernel

#print axioms cache_mismatches

/-- The lambda class for one closed instantiation of a generic declaring type. -/
private def closure (argument : TypeExpr) : TypeExpr :=
  .apply (.objectConstructor owner "Repeat`1/<>c") argument

/-- The cache and its receiver belong to the same instantiation. -/
private def cacheOn (type : TypeExpr) : RawOperand := .field type 1 action name!"<>9__6_0" true

/-- The receiver and the target must agree with the cache even when field indices match. -/
private def genericCode (type : TypeExpr) : List RawInstruction :=
  let target := operand { lambda with owner := type } (.managed 0x06000601)
  let singleton := RawOperand.field type 0 type name!"<>9" true
  (repeatCode (stored := cacheOn type)).set 2 (i 126 (cacheOn type))
    |>.set 6 (i 126 singleton) |>.set 7 (i 65030 target)

/-- The decoder rejects a mixed window, an escape of the same token or a handler inside it. -/
theorem generic_cache_sites :
    let type := closure state
    let other := closure (.primitive .byte)
    let wrongTarget := operand { lambda with owner := other } (.managed 0x06000601)
    let code := genericCode type
    let fields := [(1, cacheOn type), (2, RawOperand.field type 0 type name!"<>9" true)]
    let sites := [(2, 1), (6, 2), (10, 1)]
    let checked := checkCacheFields fields
    (checked sites code []).isOk ∧
    !(checked sites (code.set 6 (i 126 (.field type 0 other name!"<>9" true))) []).isOk ∧
    !(checked sites (code.set 7 (i 65030 wrongTarget)) []).isOk ∧
    !(checked sites (code.set 10 (i 128 (cacheOn other))) []).isOk ∧
    !(checked (sites ++ [(13, 1)]) (code ++ [i 126 (cacheOn type)]) []).isOk ∧
    !(checked sites code [⟨0, 6, 6, 13, .finally⟩]).isOk ∧
    !(checked [] [] []).isOk := by
  decide +kernel

#print axioms generic_cache_sites

/-- Only a checked fold may consume the two raw loads without binding static storage. -/
theorem cache_load_kinds (raw : RawMethod) :
    let type := closure state
    let singleton := RawOperand.field type 0 type name!"<>9" true
    let method := { raw with returnType := .void, code := genericCode type }
    scalarTransfer method (i 126 (cacheOn type)) [] (some .head) = some [.other] ∧
    scalarTransfer method (i 126 singleton) [] (some .interior) = some [.other] ∧
    scalarTransfer method (i 126 (cacheOn type)) [] = none ∧
    scalarTransfer method (i 126 singleton) [] = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

#print axioms cache_load_kinds

/-- The constructor of a delegate over a generic struct uses that struct's layout index.
    Calling the struct's own constructor still names its declaring type. -/
theorem generic_state_constructor :
    let head := TypeExpr.constructor owner "State`1"
    let identity := owner ++ "::State`1<System.Char>"
    let layout : RawLayout := {
      identity, explicit := false, packing := 0, declaredSize := 0, fields := [],
      generic := some { owner := head, arity := 1, arguments := [state], fields := [],
                        constraints := [(0, [])] } }
    let openAction := charSpanActionType (.apply head (.parameter 0))
    let closedAction := charSpanActionType (.aggregate identity 0)
    let ctor := fun type => operand (delegateConstructor type) (.managed 0x06000602)
    substituteOperand [state] [layout] 0 (ctor openAction) = some (ctor closedAction) ∧
    closeOwnerArguments [layout] (.apply head state) = .apply head state := by
  decide +kernel

#print axioms generic_state_constructor

/-- The lambda's identity and the catalog that binds it to body 1. -/
private def identity : ManagedIdentity := ⟨owner ++ "::Fixture/<>c", 0x06000601, []⟩
private def catalog : List ManagedTarget := [⟨identity, 1⟩]

/-- The folded window decodes to `nop` around the address of the lambda. -/
theorem cache_decodes :
    let closed : RawMethod := {
      token := 1, owner := owner ++ "::Fixture", hasThis := false, explicitThis := false,
      callingConvention := 0, attributes := 0, implementation := 0, returnType := stringOwnerType,
      parameters := [.primitive .int32, state], locals := [], initLocals := true, maxStack := 8,
      genericParameters := [], code := repeatCode }
    ((methodCode .scalar {} [] (List.replicate 13 true) closed).drop 2).take 9 =
      [.nop, .nop, .nop, .nop, .nop, .ldftn identity ⟨.void, [charSpanType, state]⟩,
        .nop, .nop, .nop] := by
  decide +kernel

#print axioms cache_decodes

/-- The scalar flow admits the lambda's address only at the fold's address role.
    Anywhere else the address of an instance method is refused. -/
theorem address_outside_fold_refused (raw : RawMethod) (stack : List ScalarKind) :
    scalarTransfer raw (i 65030 address) stack = none ∧
    scalarTransfer raw (i 65030 address) stack (some .interior) = none ∧
    scalarTransfer raw (i 65030 address) stack (some .argument) =
      some (.methodPointer ⟨.void, [charSpanType, state]⟩ :: stack) := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

#print axioms address_outside_fold_refused

/-- Only System.Runtime's `String.Create` over `SpanAction<char, TState>` takes a callback. -/
theorem callback_signature :
    stringCreateCallback? (stringCreateMethod state) =
      some ⟨.void, [charSpanType, state]⟩ ∧
    stringCreateCallback? { stringCreateMethod state with
      owner := .object coreLibraryScope "System.String" } = none ∧
    stringCreateCallback? { stringCreateMethod state with
      parameters := [.primitive .int32, state, charSpanActionType (.primitive .byte)] } = none ∧
    stringCreateCallback? { stringCreateMethod state with methodArguments := [] } = none := by
  decide +kernel

#print axioms callback_signature

/-- A callback body reads its other arguments.
    No instruction of it loads, addresses or stores its receiver. -/
theorem receiver_unused :
    receiverUnused [i 15 (.argument 1), i 4, i 42] ∧
    !receiverUnused [i 2, i 42] ∧
    !receiverUnused [i 14 (.argument 0), i 42] ∧
    !receiverUnused [i 15 (.argument 0), i 42] ∧
    !receiverUnused [i 16 (.argument 0), i 42] := by
  decide +kernel

#print axioms receiver_unused

/-- Memory with the interned empty literal at allocation 0. -/
private def interned : Safety.Memory :=
  match LiteralImage.intern Safety.Memory.empty "" with
  | .ok (_, memory) => memory
  | .error _ => Safety.Memory.empty

/-- The callback signature of `String.Create<char>`. -/
private def callback : ManagedSignature := ⟨.void, [charSpanType, state]⟩


/-- The operands of `String.Create(length, 'A', action)` with the action's address on top. -/
private def operands (length : BitVec 32)
    (pointer : MethodPointer := ⟨callback, some identity⟩) : List Safety.Value :=
  [.methodPointer pointer, .scalar (.i32 65), .scalar (.i32 length)]

/-- A frame with no locals. -/
private def frame : Safety.Frame := { activation := 0, locals := [], owned := [] }

/-- The callee, arguments and caller stack of an action that enters a body. -/
private def entered :
    ExecutionResult FrameAction → Option (Nat × List Safety.Value × List Safety.Value)
  | .ok (.call callee arguments rest _) => some (callee, arguments, rest)
  | _ => none

/-- A negative length throws `ArgumentOutOfRangeException`. -/
example : stringCreateStep callback catalog 5 frame (operands (-1)) interned =
    .error (.thrown .argumentOutOfRange) := rfl

/-- A length above `CORINFO_String_MaxLength` throws `OutOfMemoryException`. -/
example : stringCreateStep callback catalog 5 frame (operands 0x3FFFFFE0) interned =
    .error (.thrown .outOfMemory) := rfl

/-- A pointer the catalog does not list is a model fault. -/
example : stringCreateStep callback [] 5 frame (operands 3) interned = .error .invalidState := rfl

/-- A zero length loads the interned literal and continues at the next pc without the callback. -/
theorem zero_length :
    (match stringCreateStep callback catalog 5 frame (operands 0) interned with
      | .ok (.next pc values _ _) => some (pc, values)
      | _ => none) = some (6, [.object (.address ⟨0, 0⟩)]) := by
  decide +kernel

#print axioms zero_length

/-- Any other length creates a string at the next identity and enters the lambda.
    The lambda gets a null receiver, a writable span of the string's code units and the state.
    The caller keeps the string. -/
theorem enters_callback :
    entered (stringCreateStep callback catalog 5 frame (operands 3) interned) =
      some (1,
        [.object .null, .bufferSpan ⟨.address ⟨1, 4⟩, 3, 2, true⟩, .scalar (.i32 65)],
        [.object (.address ⟨1, 0⟩)]) := by
  decide +kernel

#print axioms enters_callback

/-- The fresh string holds its length and zero code units. -/
example : (match stringCreateStep callback catalog 5 frame (operands 2) interned with
    | .ok (.call _ _ _ memory) =>
      some ((List.range 14).map fun offset => (memory.cells 1 offset).bits)
    | _ => none) = some [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

/-- The fault of a checked access, or `none` when it succeeds. -/
private def refusal {α : Type} : Checked α → Option Fault
  | .ok _ => none
  | .error fault => some fault

/-- The callback may read and write the string's one code unit, at offset 4.
    The length before it and the terminator and padding after it refuse both.
    On .NET 11 those bytes hold other values than the model's layout gives them. -/
theorem callback_authority :
    (match stringCreateStep callback catalog 5 frame (operands 1) interned with
      | .ok (.call _ _ _ memory) => [0, 2, 4, 6, 8].map fun offset =>
        (refusal (read memory ⟨1, offset⟩ 2 1), refusal (write memory ⟨1, offset⟩ [65, 0] 1))
      | _ => []) =
      [(some .unreadable, some .unwritable), (some .unreadable, some .unwritable), (none, none),
        (some .unreadable, some .unwritable), (some .unreadable, some .unwritable)] := by
  decide +kernel

#print axioms callback_authority

/-- The fault of `Unsafe.InitBlock(ref characters[index], 1, 8)` in a callback over six units.
    The outer option is `none` when the callback is not entered with a span. -/
private def fillFault (index : Nat) : Option (Option ExecutionFault) :=
  match stringCreateStep callback catalog 5 frame (operands 6) interned with
  | .ok (.call _ (_ :: .bufferSpan ⟨.address first, _, width, _⟩ :: _) _ memory) =>
    let target := { first with offset := first.offset + index * width }
    match initBlockBytes defaultBlockAlignment
        [.scalar (.i32 8), .scalar (.i32 1), .reference (.address target)] memory with
    | .ok _ => some none
    | .error fault => some (some fault)
  | _ => none

/-- `characters[0]` is 4 modulo 8, so an aligned block write there faults.
    Two characters later the address is a multiple of 8, and the write succeeds. -/
theorem callback_block_alignment :
    fillFault 0 = some (some (.memory .alignment (.address ⟨1, 4⟩) 8)) ∧
    fillFault 2 = some none := by
  decide +kernel

#print axioms callback_block_alignment

/-- `String.Create` under `tail.` faults, and another method under a catalog link faults. -/
example : callbackCall (stringCreateMethod state) catalog true 5 frame (operands 3) interned =
    .error unlinkedCall := rfl
example :
    callbackCall lambda catalog false 5 frame (operands 3) interned = .error unlinkedCall := by
  have untaken : stringCreateCallback? lambda = none := by decide +kernel
  simp only [callbackCall, untaken]

end Tests.StringCreate
