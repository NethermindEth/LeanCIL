# .NET 11 runtime profiles

Read this page to choose the execution profile for an extraction, to write a custom profile
or to see which deployments a proof under a profile covers.

Execution profiles describe the capabilities reported by a deployed .NET 11
CoreCLR process. They are not arbitrary CPU feature subsets. Both
`FeatureProfile.Validate()` and Lean's `FeatureProfile.Valid` enforce the groups
below. Passing these checks does not establish that a particular deployment uses
the selected profile: the deployment must match the recorded capabilities.

## Evidence

The .NET 11.0.0 runtime sources pin this policy:

- [InstructionSetDesc.txt, v11.0.0](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/tools/Common/JitInterface/ThunkGenerator/InstructionSetDesc.txt)
  puts SSE, SSE2, SSE3, SSSE3, SSE4.1, SSE4.2 and POPCNT in X86Base, with `x86-64-v2` as the base
  x64 group. It assigns BMI1/BMI2 to AVX2 and AVX-512 F/DQ/VL to one group, puts `Avx512Vbmi` and
  `Avx512Vbmi_VL` in the separate AVX512v2 group (which implies AVX512, leaving `x86-64-v4` as
  `x86-64-v3` plus AVX512 only), puts x86 `Aes` and `Pclmulqdq` in an AES group implying only
  X86Base, and puts ARM64 `Aes` in its own set implying only ArmBase. No x86-64-v2/v3/v4 group
  includes AES, and each AES set has a 64-bit variant (`Aes.X64`, `Aes.Arm64`).
- [cpufeatures.c, v11.0.0](https://github.com/dotnet/runtime/blob/v11.0.0/src/native/minipal/cpufeatures.c)
  marks an x64 CPU lacking any `x86-64-v2` instruction set invalid, and reports AVX512v2 only when
  the CPU has both AVX512-IFMA and AVX512-VBMI on top of AVX-512 (which Skylake-SP and Cascade
  Lake lack, so `x86-64-v4` hardware differs on it).
- [codeman.cpp, v11.0.0](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/vm/codeman.cpp)
  stops startup on an invalid x64 CPU, enables X86Base whenever `EnableHWIntrinsic` is set, enables
  ArmBase and AdvSimd together on ARM64 under `EnableHWIntrinsic`, and enables AVX512v2 on x64
  under its own `EnableAVX512v2` switch after AVX512. It reports Vector512 acceleration only
  with AVX512 and a preferred vector width of at least 512 bits, which defaults to 256 bits on
  Skylake-SP, Cascade Lake, Cooper Lake and Cannon Lake.
  [clrconfigvalues.h, v11.0.0](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/inc/clrconfigvalues.h)
  defines no `EnableSSE42` switch, so a .NET 11 x64 process reports SSE2, SSSE3, SSE4.1 and SSE4.2
  all on, or all off under `DOTNET_EnableHWIntrinsic=0`, never SSE2 alone.
- [corinfoinstructionset.h, v11.0.0](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/inc/corinfoinstructionset.h)
  defines `ArmBase_Arm64` and `AdvSimd_Arm64` only for ARM64 targets.
  `Set64BitInstructionSetVariants` adds each exactly when its base set is enabled, and
  `EnsureInstructionSetFlagsAreValid` removes either one when the other is absent.

Fresh-process observations are checked in:

- [Windows x64, .NET 11.0.0, AMD Ryzen 9 9950X](evidence/runtime-profiles/windows-x64-net11.json).
- [macOS ARM64, .NET 11.0.1, GitHub `macos-26` runner](evidence/runtime-profiles/macos-arm64-net11.json). The probe
  records SHA3 but omits Vector512, which validation defaults to false on this capture.
- [macOS ARM64, .NET 11.0.0, Apple silicon on macOS 15.7.4](evidence/macos-arm64-vector512-net11.json). This
  separate Vector512 capture lacks the SHA3 pair required by the profile validator.

Each record includes the actual runtime version, process architecture, OS, switch
and observed flags. Reproduce with:

```sh
dotnet run --file scripts/ProbeRuntimeProfiles.cs -- observations.json
```

The probe launches a new runtime process for each configuration and removes the
tested DOTNET_/COMPlus_ switches before applying that case. It records observations;
it does not certify a runtime, install one, or assume missing hardware is present.
These measurements do not claim coverage of Mono, NativeAOT or every future
servicing release. Recheck runtime changes before extending the
supported deployment boundary.

## Constraints

| Capabilities | Constraint |
| --- | --- |
| X86Base.X64, SSE2, SSSE3, SSE4.1, SSE4.2 | Equal; x64 only |
| AVX | Requires SSE4.2; may be enabled without AVX2 |
| AVX2, BMI1, BMI2 | Equal; require AVX |
| AVX-512 F, F.VL, DQ, DQ.VL | Equal; require AVX2 |
| AVX-512 VBMI, VBMI.VL | Equal; require AVX-512; off in x64-v4 |
| x86 AES, AES.X64 | Equal; require X86Base; off in every built-in |
| ARM64 AES, AES.Arm64 | Equal; require ArmBase; off in every built-in |
| ARM64 SHA3, SHA3.Arm64 | Equal; require ArmBase; off in every built-in |
| ArmBase.Arm64, AdvSimd, AdvSimd.Arm64 | Equal; ARM64 only |
| Vector128 acceleration | Equal to SSE2 or AdvSimd |
| Vector256 acceleration | Requires AVX2; may be disabled independently |
| Vector512 acceleration | Requires AVX-512 and Vector256 acceleration; may be disabled independently; off in every built-in |

On the measured x64 runtime, EnableAVX, EnableAVX2 and EnableAVX512 disable whole groups and
their dependents, and EnableSSE2, EnableSSSE3, EnableSSE41 and EnableSSE42 have no effect. EnableAVX512v2=0 disables VBMI and VBMI.VL
and leaves AVX-512 F/DQ/VL enabled, which is exactly x64-v4; EnableAVX512=0 disables both.
The default configuration on the measured Ryzen 9 9950X reports VBMI, so it matches x64-v4
plus `avx512Vbmi`, not x64-v4. It also reports AES by default; EnableAES=0 disables AES and
AES.X64 alone, leaving SSE4.2, AVX2 and AVX-512 enabled.
Legacy individual switches such as
EnableBMI2 and EnableAVX512DQ have no effect. PreferredVectorBitWidth=128 disables
Vector256 acceleration without disabling AVX2. On the measured ARM64 runtime,
EnableHWIntrinsic=0 disables ArmBase, AdvSimd, AdvSimd.Arm64 and Vector128 acceleration
together; the tested individual ARM switches do not split that group. EnableArm64Aes=0 and
EnableArm64Sha3=0 each disable their own group and its Arm64 class alone.

## Profile selection

Pass a built-in name or `@profile.json` as the profile argument of `leancil extract`
([CLI](CLI.md)); the default is `scalar`. The built-in profiles are `scalar`,
`x64-sse42`, `x64-v3`, `x64-v4` and `arm64-advsimd`; the
[profile table](SIMD.md#feature-getters-profiles-and-execution-restrictions) lists the flags each
enables. `scalar` is the no-hardware-intrinsics profile, and `x64-sse42` is the x64 baseline
(`x86-64-v2`) with AVX and higher groups disabled. Both validators reject an x64 profile that
sets `x86Base64` without all of `sse2`, `ssse3`, `sse41` and `sse42`, and the extractor's
message names the missing sets.

The built-in list does not name every valid configuration. Use
custom JSON for SSE4.2+AVX without AVX2, for v3/v4 with
`vector256Accelerated: false` and for v4 with `vector512Accelerated: true`. The validators accept these observed states;
their absence from the built-in list is not a deployment restriction.

The `evidence` suite runs the same built-in, mutated and recorded-observation
cases through the production C# validator and generated kernel-checked Lean
theorems. The runtime-profile drift workflow probes Linux x64 and ARM64 weekly,
on demand and on policy changes, using the installed .NET 11 servicing runtime.
Its artifacts record the actual runtime version and architecture; a successful
job validates only those observations, not every possible deployment.
The [ARM64 hardware workflow](CI.md#other-workflows) checks the AES and SHA3 models and the runtime
groups on Apple silicon.

Evidence field `bmi2` is `Bmi2.X64.IsSupported`, `x86Base64` is
`X86Base.X64.IsSupported`, and `armBase64` is `ArmBase.Arm64.IsSupported`.
These fields are the model's 64-bit capabilities; they are not the corresponding base-class
flags.
Evidence field `advSimd64` is `AdvSimd.Arm64.IsSupported`. Extraction answers that getter
with the `advSimd` capability, so validation rejects an observation that lacks it or
records a different value; it is not a separate profile field. Other nested ARM64
getters, such as `Crc32.Arm64` and `Rdm.Arm64`, are unclassified and rejected.

Evidence field `avx512Vbmi` is `Avx512Vbmi.IsSupported` and is a profile field.
`avx512VbmiVL` is `Avx512Vbmi.VL.IsSupported`; extraction answers it with `avx512Vbmi`, so
validation rejects an observation that lacks it or records a different value. Every built-in
profile, including x64-v4, sets `avx512Vbmi` to false: x86-64-v4 does not include VBMI, and a
constant true would be refuted by v4 hardware without it. Proofs of a method that reads either
VBMI getter under x64-v4 therefore cover only deployments where .NET reports no VBMI, such as
Skylake-SP or `DOTNET_EnableAVX512v2=0`. For VBMI hardware such as Ice Lake or Zen 4 and later,
use a custom v4 profile with `avx512Vbmi: true`. A proof of a method that never reads VBMI
transfers between the two through
[`Program.ProfileAgreement`](../CIL/ProfileEquivalence.lean), which compares only the flags a
program reads. Other AVX-512 getters, such as `Avx512BW` and `Avx512Vbmi2`, are unclassified.

Evidence fields `aes` and `armAes` are `X86.Aes.IsSupported` and `Arm.Aes.IsSupported`, and are
profile fields; `aesX64` and `armAes64` are their nested 64-bit getters, which extraction answers
with the base flag, so validation rejects an observation that lacks either or records a different
value. Every built-in profile sets both to false: no x86-64 level includes AES, `DOTNET_EnableAES=0`
removes it from v3/v4 hardware, and AES is optional on ARMv8. Proofs of a method that reads an AES
getter under a built-in therefore cover only deployments without AES. For the usual hardware, use
a custom profile with `aes: true` (x64) or `armAes: true` (ARM64); a proof of a method that never
reads AES transfers to it through `Program.ProfileAgreement`. `Pclmulqdq`, which shares the x86
AES group, is unclassified.

Evidence field `armSha3` is `Arm.Sha3.IsSupported` and is a profile field; `armSha364` is
`Sha3.Arm64.IsSupported`, which extraction answers with `armSha3`, so validation rejects an
observation that lacks it or records a different value. .NET 11 makes SHA3 its own group that
implies only ArmBase, and FEAT_SHA3 is optional from ARMv8.2, so every built-in profile sets
`armSha3` to false; use a custom ARM64 profile with `armSha3: true` for hosts that report it, such
as Apple silicon. The Windows x64 observation records `armSha3` and `armSha364` as false, which
every x64 process reports for an ARM64 class.

`Vector512.IsHardwareAccelerated` reads `vector512Accelerated`. Every built-in profile sets
it to false, including x64-v4. The Windows probe reports true by default and false with
`DOTNET_PreferredVectorBitWidth=256`. For hosts that report true, declare
`vector512Accelerated: true` in a custom v4 profile. A proof of a method that never reads this
getter transfers through `Program.ProfileAgreement`.

Custom profiles must supply all capability fields with the values the deployment reports.
Set AVX2/BMI1/BMI2 together and set all four modeled AVX-512 flags together. Both
`avx512Vbmi` and `vector512Accelerated` require AVX-512. The latter also requires
`vector256Accelerated`. Enable `aes` only on x64 and `armAes` and `armSha3` only on ARM64.
Set `x86Base64`, `sse2`, `ssse3`,
`sse41` and `sse42` together. ARM64 profiles must set ArmBase/AdvSimd/Vector128 together and cannot enable Vector256
or Vector512 acceleration. A reduced-width x64 profile may set `vector256Accelerated: false` with the full
AVX2 group enabled.

Changing a profile can select different CIL branches. Regenerate extraction, reprove
each affected method/profile, re-export interfaces and rebuild full-verification
bundles. Update gates only after those proofs pass. Do not reuse certificates from another
profile, merely rename a profile, suppress the group checks, or weaken a
contract to keep a gate passing. Cross-version runtime support needs its own
explicit evidence and policy rather than relaxing these .NET 11 constraints.
