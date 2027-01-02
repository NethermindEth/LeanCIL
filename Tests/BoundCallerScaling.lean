import Tests.PercentRuntime.Source
import Lean.Elab.Command

/-!
# Kernel cost of binding a longer caller

This test checks the kernel work of binding the CoreLib constructor in `Throws.Percent`.
Extending the caller before its range check leaves the constructor and its dependencies fixed.
Differences between successive costs isolate the work for the added instructions.
-/

namespace Tests.BoundCallerScaling

open CIL CIL.Extraction CIL.Runtime.Net11WinX64

/-- The IL bytes of `value = value + 1` for the first argument. -/
private def increment : List Nat := [0x02, 0x17, 0x58, 0x10, 0x00]

/-- The instructions that `increment` decodes to at a byte offset. -/
private def incrementAt (offset : Nat) : List RawInstruction :=
  [⟨offset, 0x02, .none⟩, ⟨offset + 1, 0x17, .none⟩, ⟨offset + 2, 0x58, .none⟩,
    ⟨offset + 3, 0x10, .argument 0⟩]

/-- The stack words known on entry to each instruction of `increment`. -/
private def incrementStates : FeatureCertificate :=
  [some ⟨[], []⟩, some ⟨[none], []⟩, some ⟨[some 1, none], []⟩, some ⟨[none], []⟩]

/-- The stack words known on entry to each instruction of `Throws.Percent`. -/
private def percentStates : FeatureCertificate :=
  [some ⟨[], []⟩, some ⟨[none], []⟩, some ⟨[some 100, none], []⟩, some ⟨[], []⟩,
    some ⟨[none], []⟩, some ⟨[none, none], []⟩, some ⟨[none], []⟩, some ⟨[], []⟩,
    some ⟨[none], []⟩]

/-- The implicit maximum stack depth of the original tiny method body. -/
private def tinyStack := 8

/-- A fat method header without locals or handlers, for a body of `size` bytes. -/
private def fatHeader (size : Nat) : List Nat :=
  [0x03, 0x30, tinyStack, 0, size % 256, size / 256, 0, 0, 0, 0, 0, 0]

/-- The reference to the constructor as `Throws.Percent` states it, through System.Runtime. -/
private def reference : CallSite :=
  let owner := "System.ArgumentOutOfRangeException"
  { PercentRuntime.Source.member with
    method := { PercentRuntime.Source.member.method with
      owner := .atom Extraction.runtimeScope owner .classType
      parameters := PercentRuntime.Source.member.declared.parameters }
    target := .external (Extraction.runtimeScope ++ "::System.Void " ++ owner ++
      "::.ctor(System.String,System.String)") }

/-- The kind that the platform states for the facade's exception type. -/
private def platform : PlatformTable := platform_table%
  [{ assembly := runtimeAssembly
     parts := [bytesOf "System", bytesOf "ArgumentOutOfRangeException"]
     kind := .classType }]

/-- The evidence of `Throws.Percent` before binding: its own metadata rows, without the facade and
    CoreLib rows that binding adds. -/
private def unbound : BodyEvidence :=
  let bound := PercentRuntime.Source.source
  let own := { bound.metadata.own with
    links := bound.metadata.own.links.filter fun link => link.slice == 0 }
  let metadata : MethodMetadata := { own, others := [] }
  { bound with
    metadata, platform, tables := metadata.tables.toOption.getD []
    tokens := { operands := bound.tokens.operands.map fun
      | (token, .call _) => (token, .call reference)
      | operand => operand }
    identities := [PercentRuntime.Source.id0]
    pinned := .ofIdentities [PercentRuntime.Source.id0]
    names := PercentRuntime.Source.names }

/-- `Throws.Percent` with its argument incremented `statements` times before the range check. -/
private def longer (statements : Nat) : ConstructorSource :=
  let bytes := (List.replicate statements increment).flatten ++ unbound.bytes.tail
  let added := statements * incrementStates.length
  let moved := PercentRuntime.Source.raw.code.map fun site => { site with
    offset := site.offset + statements * increment.length
    operand := match site.operand with
      | .target pc => .target (pc + added)
      | .call _ => .call reference
      | operand => operand }
  let code := (List.range statements).flatMap (fun index => incrementAt (index * increment.length))
    ++ moved
  { original := { PercentRuntime.Source.raw with code }
    body := { unbound with bytes := fatHeader bytes.length ++ bytes }
    arguments := [], reachable := List.replicate code.length true
    featureStates := (List.replicate statements incrementStates).flatten ++ percentStates
    layoutUses := [], dispatchTypes := [], assembly := ⟨PercentRuntime.Source.id0⟩
    signature := "System.UInt32 Examples.Throws::Percent(System.UInt32)" }

/-- The longer caller binds its constructor. -/
private def binds (statements : Nat) : Bool :=
  (constructorPackage? (longer statements) [] .scalar {}).isSome

open Lean Elab Command Meta in
run_cmd do
  let cost (statements : Nat) : CommandElabM Nat := do
    let (claim, proof) ← liftTermElabM do
      let claim ← mkEq (.app (mkConst ``binds) (mkNatLit statements)) (mkConst ``Bool.true)
      pure (claim, ← mkEqRefl (mkConst ``Bool.true))
    let start ← IO.getNumHeartbeats
    match Kernel.check (← getEnv) {} (Expr.letE `checked claim proof (.bvar 0) false) with
    | .error error => throwKernelException error
    | .ok _ => pure ()
    return (← IO.getNumHeartbeats) - start
  let (short, middle, long) := (12, 24, 48)
  let (shortCost, middleCost, longCost) := (← cost short, ← cost middle, ← cost long)
  let first := (middleCost - shortCost) / ((middle - short) * incrementStates.length)
  let second := (longCost - middleCost) / ((long - middle) * incrementStates.length)
  let measured := s!"{first} and {second} kernel heartbeats per added instruction"
  let maxGrowthPercent := 135
  if first == 0 || second == 0 || second * 100 > first * maxGrowthPercent then
    throwError "Binding a longer caller costs {measured}. The limit is {maxGrowthPercent}%."
  logInfo m!"Binding a longer caller costs {measured}"

end Tests.BoundCallerScaling
