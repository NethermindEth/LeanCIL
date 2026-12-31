import CIL.ImportMetadata

/-!
# Import slots

A call with no extracted body uses a slot that pins its identity and calling shape.
A published contract pins its canonical closure digest. A caller may also assume a contract
for a pinned method or for every implementation of an external interface member.
The selected Monitor operations carry an object identity and, for Enter, a Boolean byref.
Selected Int32 read and exchange operations require a checked symbolic class field.
-/

namespace CIL

/-- Slot `j` is method index `program.length + j`; a call there must match this identity
    and arity. -/
structure ImportSlot where
  identity : String
  closureDigest : String
  parameterCount : Nat
  hasThis : Bool
  returnsValue : Bool
  signature : Option Extraction.ImportSignature := none
  layouts : Extraction.ImportLayoutCatalog := {}
  /-- A `callvirt` reaches this interface member after its receiver null check.
      Any contract on the member is assumed for every implementation. -/
  interfaceDispatch : Bool := false

  /-- The definition token a call site names, for a method of an extracted assembly whose
      assumed contract stands in for its body; `none` for a method of another assembly. -/
  token : Option Nat := none
  /-- The caller selected this interface member for a resumable handler. -/
  interfaceEffect : Bool := false
  deriving DecidableEq, Repr

/-- The two static Monitor operations emitted for a C# object lock. -/
inductive MonitorOperation where
  | enter
  | exit
  deriving DecidableEq, Repr

/-- The .NET 11 reference assembly declaring the selected threading operations. -/
private def threadingScope : String :=
  "System.Threading, Version=11.0.0.0, Culture=neutral, PublicKeyToken=b03f5f7f11d50a3a"

/-- A selected Monitor effect pins the full static member identity and typed signature.
    A published contract, managed body or interface slot cannot supply this permission. -/
def ImportSlot.monitorOperation? (slot : ImportSlot) : Option MonitorOperation := do
  guard (!slot.hasThis && !slot.returnsValue && !slot.interfaceDispatch && !slot.interfaceEffect &&
    slot.token.isNone && slot.closureDigest.isEmpty)
  let signature ← slot.signature
  guard (slot.layouts.published.isEmpty && slot.layouts.actual.isEmpty &&
    slot.layouts.computed.isEmpty)
  let monitor := "System.Threading.Monitor"
  guard (signature.owner == .atom threadingScope monitor .classType &&
    signature.arguments.isEmpty && signature.returnType == .void)
  let target := threadingScope ++ "::System.Void " ++ monitor ++ "::"
  let root : Extraction.TypeExpr := .object Extraction.runtimeScope "System.Object"
  if signature.name == "Enter" && slot.parameterCount == 2 &&
      signature.parameters == [root, .byref (.primitive .boolean)] &&
      slot.identity == target ++ "Enter(System.Object,System.Boolean&)" then some .enter
  else if signature.name == "Exit" && slot.parameterCount == 1 &&
      signature.parameters == [root] &&
      slot.identity == target ++ "Exit(System.Object)" then some .exit
  else none

/-- The two selected static operations that consume an Int32 class field. -/
inductive AtomicOperation where
  | read
  | compareExchange
  deriving DecidableEq, Repr

/-- A caller-selected field operation pins its full static identity and all declared types.
    Published contracts, managed bodies and interface slots grant no field authority. -/
def ImportSlot.atomicOperation? (slot : ImportSlot) : Option AtomicOperation := do
  guard (!slot.hasThis && slot.returnsValue && !slot.interfaceDispatch && !slot.interfaceEffect &&
    slot.token.isNone && slot.closureDigest.isEmpty)
  let signature ← slot.signature
  guard (slot.layouts.published.isEmpty && slot.layouts.actual.isEmpty &&
    slot.layouts.computed.isEmpty)
  let word : Extraction.TypeExpr := .primitive .int32
  guard (signature.arguments.isEmpty && signature.returnType == word)
  let target := threadingScope ++ "::System.Int32 System.Threading."
  if signature.owner == .atom threadingScope "System.Threading.Volatile" .classType &&
      signature.name == "Read" && slot.parameterCount == 1 &&
      signature.parameters == [.byref word] &&
      slot.identity == target ++ "Volatile::Read(System.Int32&)" then some .read
  else if signature.owner == .atom threadingScope "System.Threading.Interlocked" .classType &&
      signature.name == "CompareExchange" && slot.parameterCount == 3 &&
      signature.parameters == [.byref word, word, word] &&
      slot.identity == target ++
        "Interlocked::CompareExchange(System.Int32&,System.Int32,System.Int32)" then
    some .compareExchange
  else none

end CIL
