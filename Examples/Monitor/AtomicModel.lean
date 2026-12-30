import Extracted
import CIL.Safety.ResumableImports

/-!
# A handler for the compiled integer field operations

The handler serializes each read or compare-exchange in the supplied memory. Its only access
to the operand uses the checked field on the request. The examples make no ordering claim.
-/

namespace AtomicExample
open CIL CIL.Safety CIL.Safety.Resumable

/-- The selected field starts with four distinct bytes. -/
def original : W32 := 0x11223344

/-- A replacement distinguishable from either receiver's initial value. -/
def replacement : W32 := 0x87654321

/-- The same field on the other receiver. -/
def other : W32 := 0x55667788

/-- The first field of each cell differs from its second field. -/
def neighbour : W32 := 0xAABBCCDD

/-- Two live cells. Each slot holds an initialized four-byte word. -/
def initial (first : W32 := original) (writable := true) : Safety.Memory :=
  let size := objectFieldOffset 2
  let object : Allocation :=
    { kind := .object ⟨Extracted.fieldRef0.owner, []⟩, layout := ⟨size, objectFieldSlot, []⟩ }
  { Safety.Memory.empty with
    allocations := fun id => if id < 2 then some object else none
    cells := fun id offset =>
      let word := if offset < objectFieldSlot then neighbour else if id == 0 then first else other
      ⟨((numberBytes word.toNat 4)[offset % objectFieldSlot]?).getD 0, true⟩
    views := [⟨0, 0, size, true, writable⟩, ⟨1, 0, size, true, writable⟩]
    nextIdentity := 2 }

/-- The consumer checks the field name and forwards the previous value on both exchange paths. -/
def interpret (call : Request) : ExecutionResult (Safety.Memory × W32) := do
  if call.field != some Extracted.fieldRef0 || Extracted.fieldRef0.name != name!"value" ||
      Extracted.fieldRef0.index != 1 || Extracted.fieldRef0.type != .primitive .int32 then
    throw .invalidState
  let before ← call.readField
  match call.slot.atomicOperation?, call.arguments with
  | some .read, [.object _] =>
    if (call.writeField 0).isOk then throw .invalidState
    return (call.memory, before)
  | some .compareExchange, [.object _, .scalar (.i32 value), .scalar (.i32 expected)] =>
    let after ← if before == expected then call.writeField value else pure call.memory
    return (after, before)
  | _, _ => throw .invalidState

/-- Count each handled request, including an attempted access that faults. -/
def handle : Handler Nat := fun call count =>
  let answer := match interpret call with
    | .ok (updated, value) => Response.returned updated [.scalar (.i32 value)]
    | .error fault => Response.raised call.memory fault
  (count + 1, some answer)

/-- An object at the root of one allocation, distinct from any field address. -/
def cell (id : Nat) : Safety.Value := .object (.address ⟨id, 0⟩)

/-- Start the extracted method with enough fuel for its loop-free callees. -/
def start (args : List Safety.Value) (memory : Safety.Memory := initial original) : Execution :=
  Resumable.invoke Extracted.program Extracted.imports 32 0 args memory

/-- Check every byte of one integer in the model's class storage. -/
private def wordAt (memory : Safety.Memory) (receiver index : Nat) (expected : W32) : Bool :=
  match Safety.read memory ⟨receiver, objectFieldOffset index⟩ 4 ordinaryAccessAlignment with
  | .ok bytes => bytes == numberBytes expected.toNat 4
  | .error _ => false

/-- Check the returned word and both fields of each receiver after a single response. -/
def observed (result first : W32) (outcome : Nat × Execution) (second : W32 := other) : Bool :=
  match outcome with
  | (1, .done (.ok (memory, [.scalar (.i32 value)]))) =>
    value == result && wordAt memory 0 1 first && wordAt memory 1 1 second &&
      wordAt memory 0 0 neighbour && wordAt memory 1 0 neighbour
  | _ => false

end AtomicExample
