/-! Caller-owned gate and lock allocations for concrete non-vacuity and cleanup controls. -/

namespace RundownProof
open CIL (W32)
open CIL.Safety CIL.Safety.External

/-- The class identity comes from the unchanged method's decoded metadata. -/
def gateType : CIL.Extraction.TypeExpr :=
  Extracted.method0Original.receiverClass.getD .void

/-- One gate with the five original fields and a distinct live synchronization object. -/
def gateMemory (active : W32) (closed signaled failed : Bool) : Memory :=
  { Memory.empty with
    allocations := fun identity =>
      if identity = 0 then some ⟨.object ⟨gateType, []⟩, ⟨40, 8, []⟩, true, []⟩
      else if identity = 1 then some
        ⟨.object ⟨.object CIL.Extraction.runtimeScope "System.Object", []⟩, ⟨8, 8, []⟩, true, []⟩
      else none
    cells := fun identity offset => ⟨
      if identity != 0 then 0
      else if 8 ≤ offset ∧ offset < 12 then
        (numberBytes active.toNat 4)[offset - 8]?.getD 0
      else if offset = 16 then if closed then 1 else 0
      else if offset = 24 then if signaled then 1 else 0
      else if offset = 32 then if failed then 1 else 0
      else 0, true⟩
    slots := fun identity offset =>
      if identity = 0 ∧ offset = 0 then .address ⟨1, 0⟩ else .null
    views := [⟨0, 0, 40, true, true⟩]
    nextIdentity := 2 }

/-- Initially free locks and an explicit selected thread. -/
def lockWorld : MonitorModel.World := ⟨0, fun _ => ⟨none, 0⟩⟩

/-- Execute the unchanged selected method with its original object receiver. -/
def gateRun (active : W32) (closed signaled failed : Bool)
    (world : MonitorModel.World := lockWorld) :
    Outcome MonitorModel.World :=
  External.invoke Extracted.program (MonitorModel.handler MonitorModel.methods) 100 0
    [.object (.address ⟨0, 0⟩)] (gateMemory active closed signaled failed) world

/-- Observe the complete field bytes and released lock only after a normal method return. -/
def observation : Outcome MonitorModel.World →
    Option (List Value × List (BitVec 8) × BitVec 8 × BitVec 8 × BitVec 8 × MonitorModel.Lock)
  | .returned memory world values =>
    some (values, (List.range 4).map (fun offset => (memory.cells 0 (8 + offset)).bits),
      (memory.cells 0 16).bits, (memory.cells 0 24).bits,
      (memory.cells 0 32).bits, world.locks 1)
  | _ => none

end RundownProof
