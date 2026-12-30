import CIL.Extraction.Generics
import CIL.Extraction.FlowIndex

/-!
# Class field operands of selected imports

An Int32 class field address survives only while the caller computes the remaining arguments
of its selected static call. A branch or handler cannot supply a different first argument.
-/

namespace CIL.Extraction

/-- The field names a class Int32 and its slot fits without wrapping a model address. -/
def atomicField (field : FieldRef) : Bool :=
  (field.owner matches .object ..) && field.type == .primitive .int32 &&
    field.name.text?.any (fun name => !name.isEmpty) && objectFieldOffset field.index < 2 ^ 64

/-- An argument expression consumes this many values above the field and leaves one result. -/
def atomicArgumentPops : Instruction → Option Nat
  | .ldarg _ | .ldloc _ | .ldc_i4 _ => some 0
  | .ldfld field => if field.type == .primitive .int32 then some 1 else none
  | .add | .sub => some 2
  | _ => none

/-- The live field address below the remaining arguments at a direct call. No intermediate
    instruction may consume it or let another path enter after it. -/
private def atomicAddress? (codeAt : Nat → Option Instruction) (entry : Nat → Bool) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | pc + 1, needed => do
    guard (!entry (pc + 1))
    let operation ← codeAt pc
    if needed == 0 then
      let .ldflda field := operation | none
      guard (atomicField field)
      return pc
    let pops ← atomicArgumentPops operation
    atomicAddress? codeAt entry pc (needed - 1 + pops)

/-- Both decoding and execution require the exact static member at the end of the field's
    argument sequence. A slot selected for another member grants no access. -/
def atomicOperand? (codeAt : Nat → Option Instruction) (entry : Nat → Bool)
    (pc : Nat) (slot : ImportSlot) : Option (MethodRef × Nat) := do
  guard slot.atomicOperation?.isSome
  let signature ← slot.signature
  let .call method prefixes ← codeAt pc | none
  guard (!prefixes.tail && prefixes.constrained.isNone && !method.hasThis &&
    method.genericArity == 0 && method.methodArguments.isEmpty &&
    method.owner == signature.owner && method.name.text? == some signature.name &&
    method.parameters == signature.parameters && method.returnType == signature.returnType)
  let address ← atomicAddress? codeAt entry pc (slot.parameterCount - 1)
  return (method, address)

/-- The only sites permitted to form symbolic field operands. Every selected atomic call
    requires its own address. An ordinary byref or an unlinked call grants no permission. -/
def atomicAddresses (raw : RawMethod) (code : List Instruction)
    (calls : List (Nat × ImportSlot)) : Option (Std.TreeSet Nat) := do
  let selected := calls.filter (fun (_, slot) => slot.atomicOperation?.isSome)
  if selected.isEmpty then return ∅
  let targets := Std.TreeSet.ofList (branchTargets raw.code) compare
  let entry := fun pc => targets.contains pc ||
    raw.handlers.any (fun clause => clause.tryStart == pc || clause.handlerStart == pc)
  let rawAt := (FlowIndex.ofList raw.code).get?
  let codeAt := (FlowIndex.ofList code).get?
  let mut addresses : Std.TreeSet Nat := ∅
  for (pc, slot) in selected do
    let ⟨_, 0x28, .call site⟩ ← rawAt pc | none
    let (method, address) ← atomicOperand? codeAt entry pc slot
    guard (method == site.method && site.declared == method.signature 0 &&
      site.ownerArgumentCount == 0 && !site.staticVirtualInterfaceSlot &&
      site.target == .external slot.identity && importSignatureMatches slot site)
    let .ldflda field ← codeAt address | none
    let ⟨_, 0x7C, operand⟩ ← rawAt address | none
    guard (operand == .field field.owner field.index field.type field.name false)
    addresses := addresses.insert address
  return addresses

end CIL.Extraction
