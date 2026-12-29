import CIL.Safety.RegionRun

/-!
Sequential region closure for long methods. The kernel reduces both checkers at 128 and 512
instructions. At 2048 it reduces the indexed checker and checks the proof of equivalence.
-/

namespace Tests.RegionScaling
open CIL CIL.Safety
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Reference implementation with repeated instruction, link and region list scans. -/
def baselineRegionClosedCheck (program : CIL.Program) (starts : List (Nat × Nat)) : Bool :=
  starts.all fun start => match program[start.1]? with
    | none => true
    | some body => ((List.range body.code.length).all fun pc =>
      !(start.2 ≤ pc) || match body.code[pc]? with
      | none => true
      | some op => (!op.continues || inStarts starts start.1 (pc + 1)) &&
          op.targets.all (inStarts starts start.1)) &&
      body.links.all fun entry =>
        !(start.2 ≤ entry.1) || entry.2.callees.all (inStarts starts · 0)

/-- The reference scan agrees with the indexed checker for every program and region list. -/
private theorem baseline_eq (program : CIL.Program) (starts : List (Nat × Nat)) :
    baselineRegionClosedCheck program starts = regionClosedCheck program starts :=
  (regionClosedCheck_eq_original program starts).symm
#print axioms baseline_eq

/-- A long method with a single full-method region. -/
def program (count : Nat) : CIL.Program :=
  [{ code := List.replicate count .nop ++ [.ret], locals := [], returnsValue := false }]
/-- Reference kernel reduction at 128 instructions plus return. -/
theorem baseline128 : baselineRegionClosedCheck (program 128) [(0, 0)] = true := by decide +kernel
#print axioms baseline128
/-- Indexed kernel reduction at 128 instructions plus return. -/
theorem candidate128 : regionClosedCheck (program 128) [(0, 0)] = true := by decide +kernel
#print axioms candidate128

/-- Reference kernel reduction at 512 instructions plus return. -/
theorem baseline512 : baselineRegionClosedCheck (program 512) [(0, 0)] = true := by decide +kernel
#print axioms baseline512
/-- Indexed kernel reduction at 512 instructions plus return. -/
theorem candidate512 : regionClosedCheck (program 512) [(0, 0)] = true := by decide +kernel
#print axioms candidate512

/-- Indexed kernel reduction at 2048 instructions plus return. -/
theorem candidate2048 : regionClosedCheck (program 2048) [(0, 0)] = true := by decide +kernel
#print axioms candidate2048

-- Run the full reference scan separately so the kernel need not retain its quadratic reduction.
#guard baselineRegionClosedCheck (program 2048) [(0, 0)]

/-- The full reference result follows from the kernel-checked indexed result. -/
theorem baseline2048 : baselineRegionClosedCheck (program 2048) [(0, 0)] = true :=
  (baseline_eq (program 2048) [(0, 0)]).trans candidate2048
#print axioms baseline2048

end Tests.RegionScaling
