import Lean.Elab.Command
import Lean.Meta.Eqns
import CIL.Safety.StepAttribute

/-!
# Feature profiles

The hardware capabilities a method can observe through `IsSupported` and
`IsHardwareAccelerated`. A `FeatureProfile` fixes them for a whole execution; `step` reads
it for feature tests and intrinsic availability.

Supported deployment policy: .NET 11 CoreCLR on 64-bit little-endian hosts.
IsSupported includes OS support and runtime disabling, not just CPU capability.
On x64 the .NET 11 runtime requires x86-64-v2: its X86Base group holds SSE through SSE4.2 and
POPCNT, so SSE2 is never reported without SSSE3, SSE4.1 and SSE4.2.
The runtime enables AVX2/BMI and AVX-512 capabilities in whole groups;
AVX-512 VBMI is its own group, which requires AVX-512 and lies outside x86-64-v4.
AES is its own group on each architecture, requiring only X86Base or ArmBase; no x86-64 level
includes it. ARM64 SHA3 is likewise its own group, requiring only ArmBase.
ARM64 enables ArmBase and AdvSimd together. Vector128 acceleration follows the
baseline SIMD group; Vector256 acceleration requires AVX2 and Vector512 acceleration AVX-512,
but either may be disabled independently by the preferred vector width, which the runtime lowers
to 256 bits on some AVX-512 CPUs.
Pinned runtime sources, measured x64/ARM64 versions, and profile selection:
docs/RUNTIME-PROFILES.md
https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/vm/codeman.cpp
https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/tools/Common/JitInterface/ThunkGenerator/InstructionSetDesc.txt
https://github.com/dotnet/runtime/blob/v11.0.0/src/native/minipal/cpufeatures.c
`FeatureProfile.valid_iff_prerequisites` spells out every operation prerequisite `Valid` implies.
-/

namespace CIL

/-- A capability flag a method can test; each names one `FeatureProfile` field. -/
inductive Feature where
  | advSimd | sse2 | ssse3 | sse42 | avx | avx2 | avx512F | avx512FVL | bmi1
  | sse41 | avx512DQ | avx512DQVL | bmi2 | armBase64 | vector256Accelerated
  | x86Base64 | vector128Accelerated | avx512Vbmi | aes | armAes | armSha3 | vector512Accelerated
  deriving DecidableEq, Repr

/-- The target instruction set; `scalar` is a profile with no ISA-specific capability. -/
inductive Architecture where
  | scalar | arm64 | x64
  deriving DecidableEq, Repr

/-- Runtime-visible flags are fixed throughout an execution. `Valid` constrains
runtime disabling to the supported .NET 11 CoreCLR capability groups. -/
structure FeatureProfile where
  architecture : Architecture := .scalar
  nativeWidth : Nat := 64
  littleEndian : Bool := true
  advSimd : Bool := false
  sse2 : Bool := false
  ssse3 : Bool := false
  sse42 : Bool := false
  avx : Bool := false
  avx2 : Bool := false
  avx512F : Bool := false
  avx512FVL : Bool := false
  bmi1 : Bool := false
  sse41 : Bool := false
  avx512DQ : Bool := false
  avx512DQVL : Bool := false
  bmi2 : Bool := false
  armBase64 : Bool := false
  vector256Accelerated : Bool := false
  x86Base64 : Bool := false
  vector128Accelerated : Bool := false
  avx512Vbmi : Bool := false
  aes : Bool := false
  armAes : Bool := false
  armSha3 : Bool := false
  vector512Accelerated : Bool := false
  deriving DecidableEq, Repr

/-- The profile with every capability off, so only portable code paths run. -/
def FeatureProfile.scalar : FeatureProfile := {}

/-- The result of testing a feature under this profile. -/
def FeatureProfile.evaluate (p : FeatureProfile) : Feature → Bool
  | .advSimd => p.advSimd
  | .sse2 => p.sse2
  | .ssse3 => p.ssse3
  | .sse42 => p.sse42
  | .avx => p.avx
  | .avx2 => p.avx2
  | .avx512F => p.avx512F
  | .avx512FVL => p.avx512FVL
  | .bmi1 => p.bmi1
  | .sse41 => p.sse41
  | .avx512DQ => p.avx512DQ
  | .avx512DQVL => p.avx512DQVL
  | .bmi2 => p.bmi2
  | .armBase64 => p.armBase64
  | .vector256Accelerated => p.vector256Accelerated
  | .x86Base64 => p.x86Base64
  | .vector128Accelerated => p.vector128Accelerated
  | .avx512Vbmi => p.avx512Vbmi
  | .aes => p.aes
  | .armAes => p.armAes
  | .armSha3 => p.armSha3
  | .vector512Accelerated => p.vector512Accelerated

-- One equation per `Feature`: a known feature test reduces to the profile field a caller's
-- fact names, and a symbolic `evaluate id` stays folded so a fact about it still applies.
open Lean Meta Elab Command in
run_cmd do
  let some equations ← liftTermElabM <| getEqnsFor? ``CIL.FeatureProfile.evaluate
    | throwError "FeatureProfile.evaluate has no equations"
  for name in equations do
    elabCommand (← `(attribute [cil_step, cil_feature] $(mkIdent name)))

/-- Declared capability domain: 64-bit little-endian execution, architecture
separation, and prerequisites used by the reachable SSE/AVX operations. This is
an explicit domain, rather than a claim to enumerate every possible CLR host.
`valid_iff_prerequisites` restates it with every prerequisite it implies spelled out. -/
def FeatureProfile.Valid (p : FeatureProfile) : Prop :=
  p.nativeWidth = 64 ∧ p.littleEndian = true ∧
  (p.x86Base64 = true → p.architecture = .x64) ∧
  (p.armBase64 = true → p.architecture = .arm64) ∧
  -- The x86 prerequisite chain; each runtime group below inherits it.
  (p.avx512F = true → p.avx2 = true) ∧ (p.avx2 = true → p.avx = true) ∧
  (p.avx = true → p.sse42 = true) ∧ (p.sse42 = true → p.sse2 = true) ∧
  -- VBMI (.NET's AVX512v2 group) requires AVX-512, but x64-v4 machines differ on it.
  (p.avx512Vbmi = true → p.avx512F = true) ∧
  -- AES is a separate group on each architecture, but some hosts and switches disable it.
  (p.aes = true → p.x86Base64 = true) ∧ (p.armAes = true → p.armBase64 = true) ∧
  -- ARM64 SHA3 is a separate group too, optional in ARMv8.2 and above.
  (p.armSha3 = true → p.armBase64 = true) ∧
  -- The .NET 11 X86Base group: a process has all of SSE2 through SSE4.2 or none of them.
  p.sse2 = p.x86Base64 ∧ p.ssse3 = p.x86Base64 ∧ p.sse41 = p.x86Base64 ∧ p.sse42 = p.x86Base64 ∧
  -- CoreCLR runtime groups; see docs/RUNTIME-PROFILES.md.
  p.avx2 = p.bmi1 ∧ p.avx2 = p.bmi2 ∧
  p.avx512F = p.avx512FVL ∧ p.avx512F = p.avx512DQ ∧ p.avx512F = p.avx512DQVL ∧
  p.advSimd = p.armBase64 ∧ p.vector128Accelerated = (p.sse2 || p.advSimd) ∧
  (p.vector256Accelerated = true → p.avx2 = true) ∧
  -- One preferred vector width gates both, so 512-bit acceleration implies 256-bit.
  (p.vector512Accelerated = true → p.avx512F = true ∧ p.vector256Accelerated = true)

instance (p : FeatureProfile) : Decidable p.Valid := inferInstanceAs (Decidable (_ ∧ _))

@[simp] theorem FeatureProfile.scalar_evaluate (f : Feature) : scalar.evaluate f = false := by
  cases f <;> rfl

theorem FeatureProfile.scalar_valid : scalar.Valid := by decide

/-- `Valid` is equivalent to its expanded form, which also lists every prerequisite that the
    runtime groups and the x86 chain already imply. -/
theorem FeatureProfile.valid_iff_prerequisites (p : FeatureProfile) : p.Valid ↔
    p.nativeWidth = 64 ∧ p.littleEndian = true ∧
    (p.advSimd = true → p.architecture = .arm64) ∧
    ((p.sse2 || p.ssse3 || p.sse42 || p.avx || p.avx2 || p.avx512F || p.avx512FVL || p.bmi1 ||
        p.sse41 || p.avx512DQ || p.avx512DQVL || p.bmi2 || p.avx512Vbmi || p.aes) = true →
      p.x86Base64 = true) ∧
    (p.x86Base64 = true → p.architecture = .x64) ∧
    (p.ssse3 = true → p.sse2 = true) ∧
    (p.sse42 = true → p.sse2 = true ∧ p.ssse3 = true) ∧
    (p.avx2 = true → p.avx = true) ∧
    (p.avx512FVL = true → p.avx512F = true) ∧
    (p.avx = true → p.sse42 = true) ∧
    (p.avx512F = true → p.avx2 = true) ∧
    (p.sse41 = true → p.ssse3 = true) ∧
    (p.sse42 = true → p.sse41 = true) ∧
    (p.avx512DQ = true → p.avx512F = true) ∧
    (p.avx512DQVL = true → p.avx512DQ = true ∧ p.avx512FVL = true) ∧
    (p.avx512Vbmi = true → p.avx512F = true ∧ p.avx512DQVL = true) ∧
    (p.armBase64 = true → p.architecture = .arm64) ∧
    (p.advSimd = true → p.armBase64 = true) ∧
    (p.armAes = true → p.armBase64 = true) ∧
    (p.armSha3 = true → p.armBase64 = true) ∧
    -- The .NET 11 X86Base group and the other CoreCLR runtime groups.
    p.sse2 = p.x86Base64 ∧ p.ssse3 = p.x86Base64 ∧ p.sse41 = p.x86Base64 ∧ p.sse42 = p.x86Base64 ∧
    p.avx2 = p.bmi1 ∧ p.avx2 = p.bmi2 ∧
    p.avx512F = p.avx512FVL ∧ p.avx512F = p.avx512DQ ∧ p.avx512F = p.avx512DQVL ∧
    p.advSimd = p.armBase64 ∧ p.vector128Accelerated = (p.sse2 || p.advSimd) ∧
    (p.vector256Accelerated = true → p.avx2 = true) ∧
    (p.vector512Accelerated = true → p.avx512F = true ∧ p.vector256Accelerated = true) := by
  unfold FeatureProfile.Valid
  cases p
  simp only
  constructor <;> intro h <;> and_intros <;> grind

#print axioms FeatureProfile.valid_iff_prerequisites

end CIL
