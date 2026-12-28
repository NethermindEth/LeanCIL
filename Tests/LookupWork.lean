import CIL.Extraction.CallAgreement

/-! Count the work of compiled model agreement and oversized tuple checks. -/

namespace Tests.LookupWork

open CIL CIL.Extraction

/-- The allowed growth in runtime allocation heartbeats for each doubling. A quadratic
    control repeats the full checked walk once per element on two smaller inputs. -/
private def withinBound (label : String) (limit : Nat) (prepare : Nat → Nat → IO Unit)
    (quadratic : Bool) : IO Bool := do
  let sizes := if quadratic then [32, 64] else [512, 1024, 2048]
  let mut previous := 0
  for count in sizes do
    let check := prepare count
    let passes := if quadratic then count else 1
    let start ← IO.getNumHeartbeats
    for trial in [:passes] do check trial
    let cost := (← IO.getNumHeartbeats) - start
    if cost == 0 then throw (IO.userError s!"{label} measured no work")
    IO.println s!"{label} {count} x {passes}: {cost} runtime heartbeats"
    if previous != 0 && cost * 100 > previous * limit then return false
    previous := cost
  return true

/-- Functional failures always escape the measurement, even in the negative control. -/
private def checkScaling (label : String) (limit : Nat)
    (prepare : Nat → Nat → IO Unit) : IO Unit := do
  unless ← withinBound label limit prepare false do
    throw (IO.userError s!"{label} exceeded {limit}% of the preceding work per doubling")
  if ← withinBound label limit prepare true then
    throw (IO.userError s!"{label} failed to reject quadratic work")

/-- Repeated DivRem queries against two identical oversized rows. -/
private def queryOversizedTuple (count : Nat) : Nat → IO Unit :=
  let identity := integerTupleIdentity 2 "System.UInt64"
  let row : RawLayout := {
    identity, explicit := false, packing := 0, declaredSize := 0,
    fields := List.replicate count ⟨.unsigned64, none⟩ }
  let layout : ComputedLayout := ⟨⟨16, [⟨0, 8, false⟩, ⟨8, 8, false⟩]⟩, 8, []⟩
  let environment := LayoutEnvironment.callLayouts {
    rawLayouts := [row, row], layouts := #[layout, layout] }
  fun trial => do
    for i in [:count] do
      let pair := TypeExpr.aggregate identity ((i + trial) % 2)
      if integerTupleResult environment pair .uint64 8 2 then
        throw (IO.userError "DivRem accepted an oversized tuple")

#eval checkScaling "DivRem oversized tuple queries" 250 queryOversizedTuple

/-- Decide the production relation on the supplied body. -/
@[noinline] private def agreedNops (raw : RawMethod) (reachable : List Bool)
    (body : Method) : Bool :=
  decide (RuntimeModelsAgree raw reachable body)

/-- Prepare the body, reachability and links before counting a walk's allocations. -/
private def checkNops (live : Bool) (count : Nat) : Nat → IO Unit :=
  let raw : RawMethod := {
    token := 0, owner := "", hasThis := false, explicitThis := false, callingConvention := 0,
    attributes := 0, implementation := 0, returnType := .void, parameters := [], locals := [],
    initLocals := true, maxStack := 1, genericParameters := [],
    code := List.replicate count (.mk 0 0 .none) }
  let links := if live then [] else (List.range count).reverse.map fun pc => (pc, Link.direct pc)
  let body : Method := {
    code := List.replicate count .nop, links, locals := [], returnsValue := false }
  let reachable := List.replicate count live
  fun trial => do
    unless agreedNops { raw with token := trial } reachable body do
      throw (IO.userError "RuntimeModelsAgree refused nops")

#eval checkScaling "RuntimeModelsAgree live nops" 230 (checkNops true)
#eval checkScaling "RuntimeModelsAgree dead nops with reversed links" 230 (checkNops false)

end Tests.LookupWork
