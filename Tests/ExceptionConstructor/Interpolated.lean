import Extracted
import CIL.Runtime.ProgramEntry
import CIL.Safety.Imports

/-! The compiled throw of an ArgumentException with an interpolated message, run through the
physical CoreLib constructor. The interpolation stays folded and supplies the message it
allocates. -/

namespace InterpolatedMessageProof
open CIL CIL.Extraction CIL.Safety

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

/-- The pc of `ToStringAndClear`, which allocates the message. -/
private def messagePc := 14
/-- The pc of the `newobj` that receives the message. -/
private def constructorPc := 15
/-- The pc of the original `throw`. -/
private def throwPc := 16

/-- The entry's caller, its CoreLib definitions and its declarations. -/
private def package? : Option ManagedPackage :=
  match Extracted.translation_valid.entry .net11WinX64 with
  | some (.range package) => some package
  | _ => none

private def package := package?.get (by cil_kernel_rfl)
private def entry := ProgramEntry.range package
private def initial := entry.initialMemory.toOption.getD .empty
private def args (character : BitVec 16) : List Safety.Value :=
  [.scalar (.i32 (character.zeroExtend 32))]
private def raised : LocatedFault := ⟨0, throwPc, .thrown .argument⟩

/-- Every UTF-16 code unit raises ArgumentException at the original throw, whatever methods follow
    the published program. -/
theorem outcome (character : BitVec 16) (tail : Program) :
    invoke (Extracted.program ++ tail) 64 0 (args character) initial = .error raised := by
  apply invoke_extend ⟨tail, rfl⟩ _ _ _ _ _ (by intro fault wrong; cases wrong; decide)
  have every : (fun character => invoke Extracted.program 64 0 (args character) initial) =
      fun _ => .error raised := by cil_kernel_rfl
  exact congrFun every character
#print axioms outcome

/-- The message is allocated before the constructor runs, so an explicit heap budget needs its
    unknown size. -/
theorem messageBudget (character : BitVec 16) (budget : Nat) :
    invoke Extracted.program 64 0 (args character) { initial with heapBudget := some budget } =
      .error ⟨0, messagePc, .unsupported "Unmodelled string size under a heap budget"⟩ := by
  have every : (fun character budget => invoke Extracted.program 64 0 (args character)
      { initial with heapBudget := some budget }) = fun _ _ =>
        .error ⟨0, messagePc, .unsupported "Unmodelled string size under a heap budget"⟩ := by
    cil_kernel_rfl
  exact congrFun (congrFun every character) budget
#print axioms messageBudget

/-- The address and owner of the field that `code` stores with its `stfld` at `pc`. -/
private def storedField? (memory : Safety.Memory) (object : Safety.Reference)
    (code : List RawInstruction) (pc : Nat) (field : MetadataName) : Option Safety.Reference := do
  let store ← code[pc]?
  let .field owner slot _ name false := store.operand | none
  guard (store.opcode == 0x7D && name == field)
  (objectFieldAddress memory (.address object) owner (objectFieldOffset slot)).toOption

/-- The raised object's type, HResult and the type of the message it holds. -/
private def raisedDetails (character : BitVec 16) :
    Option (LocatedFault × ExceptionType × W32 × TypeExpr) := do
  let .error state := invokeWithFaultState Extracted.program 64 0 (args character) initial | none
  let object ← state.exceptionObject
  let memory := state.unwoundMemory
  let type ← (runtimeTypeOf memory object).toOption
  let thrown ← runtimeException? type.identity
  let status ← storedField? memory object Runtime.Net11WinX64.Core.SetHResult.definition.code 2
    name!"_HResult"
  let .i32 result ← (loadValue memory (.address status) 4).toOption | none
  let text ← storedField? memory object
    Runtime.Net11WinX64.Core.ExceptionMessageCtor.definition.code 4 name!"_message"
  let .object (.address message) ← (loadSlot memory text).toOption | none
  return (state.location, thrown, result, (← (runtimeTypeOf memory message).toOption).identity)

/-- The constructors store the allocated message and the HResult before the caller raises the
    object. -/
theorem raisedObject (character : BitVec 16) :
    raisedDetails character = some (raised, .argument, 0x80070057, stringType.identity) := by
  have every : raisedDetails = fun _ =>
      some (raised, .argument, 0x80070057, stringType.identity) := by cil_kernel_rfl
  exact congrFun every character
#print axioms raisedObject

/-- Check the package after replacing the caller's instruction at `pc`. -/
private def acceptsReplacement (pc : Nat) (replacement : Instruction) : Bool :=
  let changed := { package.root.2 with code := package.root.2.code.set pc replacement }
  let forged := { package with root := (package.caller, changed) }
  forged.checked Extracted.environment Extracted.assemblies Extracted.platformDefinitions

/-- Check the package after pointing the construction's link at program slot `callee`, in the
    caller's evidence and its method alike. -/
private def acceptsConstructorSlot (callee : Nat) : Bool :=
  let links := package.root.2.links.map fun
    | (pc, .object _ bases size fields) => (pc, .object callee bases size fields)
    | entry => entry
  let forged := { package with
    root := ({ package.caller with links }, { package.root.2 with links }) }
  forged.checked Extracted.environment Extracted.assemblies Extracted.platformDefinitions

/-- Check the package after changing the body evidence of the ArgumentException constructor. -/
private def acceptsConstructor (change : BodyEvidence → BodyEvidence) : Bool :=
  let forged := { package with definitions := package.definitions.modify 0 fun (item, method) =>
    ({ item with body := change item.body }, method) }
  forged.checked Extracted.environment Extracted.assemblies Extracted.platformDefinitions

/-- Whether an image of the ArgumentException overload with `parameters` binds the caller's
    construction at `pc` after a change to its body. -/
private def binds (pc : Nat) (change : BodyEvidence → BodyEvidence := id)
    (parameters : List TypeExpr := [messageParameter]) : Bool :=
  ((Runtime.Net11WinX64.ConstructorImage.of? [(.argument, parameters)]).bind fun image =>
    image.bindCaller? 1 (change Extracted.method0SourceBody) Extracted.method0SourceOriginal
      [pc]).isSome

/-- Replace the handler members named `before` by `after` in the operand table. -/
private def renameMember (before after : MetadataName) (body : BodyEvidence) : BodyEvidence :=
  { body with tokens := { operands := body.tokens.operands.map fun
    | (token, .call site) => (token, .call (if site.method.name == before then
        { site with method := { site.method with name := after } } else site))
    | entry => entry } }

/-- The package check refuses an erased message allocation, an erased construction, a throw that
    names its type, a link to another CoreLib constructor and a changed HResult byte in the
    constructor's body. The image binds the original caller and refuses another site, changed body
    bytes and a handler call naming a different member. An image of another overload binds
    nothing. -/
theorem tampered :
    acceptsReplacement messagePc .newString = true ∧
    acceptsReplacement messagePc .nop = false ∧
    acceptsReplacement messagePc .ldnull = false ∧
    acceptsReplacement constructorPc .nop = false ∧
    acceptsReplacement throwPc (.throw (some .argument)) = false ∧
    acceptsConstructorSlot 1 = true ∧
    acceptsConstructorSlot 2 = false ∧
    acceptsConstructor id = true ∧
    acceptsConstructor (fun body => { body with bytes := body.bytes.set 10 0x58 }) = false ∧
    binds constructorPc = true ∧
    binds messagePc = false ∧
    binds constructorPc (fun body => { body with bytes := body.bytes.drop 1 }) = false ∧
    binds constructorPc (renameMember name!"AppendLiteral" name!"ToStringAndClear") = false ∧
    binds constructorPc (parameters := [messageParameter, messageParameter]) = false := by
  repeat' constructor
  all_goals cil_kernel_rfl
#print axioms tampered

/-- Starting from the loader's storage, every character raises the constructed object and a changed
    caller is refused. -/
theorem correctness :
    Extracted.translation_valid.entry .net11WinX64 = some entry ∧
    Extracted.translation_valid.entry .portable = none ∧
    (∀ character tail, invoke (Extracted.program ++ tail) 64 0 (args character) initial =
      .error raised) ∧
    (∀ character, raisedDetails character =
      some (raised, .argument, 0x80070057, stringType.identity)) ∧
    (∀ character budget, invoke Extracted.program 64 0 (args character)
      { initial with heapBudget := some budget } =
        .error ⟨0, messagePc, .unsupported "Unmodelled string size under a heap budget"⟩) ∧
    acceptsReplacement constructorPc .nop = false ∧ acceptsConstructorSlot 2 = false ∧
    acceptsConstructor (fun body => { body with bytes := body.bytes.set 10 0x58 }) = false :=
  ⟨by cil_kernel_rfl, by cil_kernel_rfl, outcome, raisedObject, messageBudget, by cil_kernel_rfl,
    by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms correctness

end InterpolatedMessageProof
