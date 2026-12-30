import Extracted
import CIL.Safety.ResumableContracts

/-!
# An ownership model for the compiled Monitor calls

The consumer supplies a thread identity and serializes operations on the lock table.
A retry keeps the original frame and flag. Another thread can change ownership while the
caller waits. These finite schedules assume neither fairness nor eventual acquisition.
-/

namespace MonitorExample
open CIL CIL.Safety CIL.Safety.Resumable

/-- Thread issuing the compiled call. -/
def actor : Nat := 1

/-- A distinct owner whose release is supplied by the schedule. -/
def rival : Nat := 2

/-- A held lock has one acquisition plus the indicated number of recursive acquisitions. -/
inductive Ownership where
  | free
  | held (thread extra : Nat)
  deriving DecidableEq, Repr

/-- Counts refer only to the caller under test, including its pending and failed attempts. -/
structure World where
  locks : AllocationId → Ownership := fun _ => .free
  attempts : Nat := 0
  acquired : Nat := 0
  exits : Nat := 0

/-- Updating a gate leaves the ownership of every other object unchanged. -/
def World.setLock (world : World) (gate : AllocationId) (state : Ownership) : World :=
  { world with locks := fun id => if id == gate then state else world.locks id }

/-- Only the owner can release a level, and the last level frees the object. -/
def World.release? (world : World) (thread : Nat) (gate : AllocationId) : Option World := do
  let .held owner extra := world.locks gate | none
  guard (owner == thread)
  return world.setLock gate (match extra with
    | 0 => .free
    | depth + 1 => .held owner depth)

/-- A normal Enter response commits both ownership and the write to the caller's flag. -/
private def acquire (world : World) (memory : Safety.Memory) (flag : Reference)
    (gate : AllocationId) (thread extra : Nat) : World × Option Response :=
  match Safety.write memory flag [1] 1 with
  | .ok updated =>
    let held := world.setLock gate (.held thread extra)
    ({ held with acquired := held.acquired + 1 }, some (.returned updated []))
  | .error _ => (world, some (.raised memory .invalidState))

/-- A false flag and a free or reentrant lock admit entry. Contention leaves the call pending. -/
private def enter (world : World) (memory : Safety.Memory) (flag : Reference)
    (gate : AllocationId) (thread : Nat) : World × Option Response :=
  match Safety.read memory flag 1 1 with
  | .ok [taken] =>
    if taken != 0 then (world, some (.raised memory (.thrown .argument)))
    else
      match world.locks gate with
      | .free => acquire world memory flag gate thread 0
      | .held owner extra =>
        if owner == thread then acquire world memory flag gate thread (extra + 1)
        else (world, none)
  | _ => (world, some (.raised memory .invalidState))

/-- Invalid release is a model error. It leaves every lock in its original state. -/
def handle (thread : Nat) : Handler World := fun call world =>
  match call.slot.monitorOperation?, call.arguments with
  | some .enter, [.object gate, .reference (.address flag)] =>
    let next := { world with attempts := world.attempts + 1 }
    match gate with
    | .null => (next, some (.raised call.memory (.thrown .argumentNull)))
    | .address object => enter next call.memory flag object.allocation thread
  | some .exit, [.object gate] =>
    let next := { world with exits := world.exits + 1 }
    match gate with
    | .null => (next, some (.raised call.memory (.thrown .argumentNull)))
    | .address object =>
      match next.release? thread object.allocation with
      | some released => (released, some (.returned call.memory []))
      | none => (next, some (.raised call.memory .invalidState))
  | _, _ => (world, some (.raised call.memory .invalidState))

/-- The caller owns two distinct live objects and a separate flag byte at allocation two. -/
def initial (writable : Bool := true) (taken : BitVec 8 := 0) : Safety.Memory :=
  let owner := Extracted.method0Original.parameters.headD .void
  let object : Allocation := { kind := .object ⟨owner, []⟩, layout := ⟨8, 8, []⟩ }
  let flag : Allocation := { kind := .callerStack, layout := ⟨1, 1, []⟩ }
  { Safety.Memory.empty with
    allocations := fun id => if id < 2 then some object else if id == 2 then some flag else none
    cells := fun id _ => ⟨if id == 2 then taken else 0, true⟩
    views := [⟨2, 0, 1, true, writable⟩]
    nextIdentity := 3 }

/-- The lock operand denotes the first object, independent of the other object's contents. -/
def gate : ManagedReference := .address ⟨0, 0⟩

/-- The compiled methods are loop-free and use at most one step per instruction. -/
def start (args : List Safety.Value) (memory : Safety.Memory := initial true) : Execution :=
  Resumable.invoke Extracted.program Extracted.imports Extracted.method0.code.length 0 args memory

/-- The original method and instruction remain visible even if a finally ran after the fault. -/
def failedAt (result : Execution) (pc : Nat) (expected : ExecutionFault) : Bool :=
  match result with
  | .done (.error fault) => fault.location == ⟨0, pc, expected⟩
  | _ => false

/-- The division returns four and restores one lock level without affecting the second gate. -/
def balanced (before : World) (outcome : World × Execution) : Bool :=
  match outcome with
  | (after, .done (.ok (_, [.scalar (.i32 4)]))) =>
    after.acquired == 1 && after.exits == 1 &&
    after.locks 0 == before.locks 0 && after.locks 1 == before.locks 1
  | _ => false

end MonitorExample
