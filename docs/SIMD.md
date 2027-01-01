# Vector and hardware-intrinsic support

Read this page to find whether a vector or hardware-intrinsic call in your method is
extractable, which profile flag it needs and what it computes in the model. These tables list
the overloads recognised by the extractor, not entire .NET API families. Coverage of every family
is partial. Calls must match the runtime assembly identity, declaring type, generic arguments,
parameter types and return type in [RuntimeModels.cs](../Extractor/RuntimeModels.cs). Other
overloads are rejected.

`V128<T>`, `V256<T>` and `V512<T>` below abbreviate `Vector128<T>`, `Vector256<T>` and `Vector512<T>`. Unqualified vector APIs belong to `System.Runtime.Intrinsics`; x86 families belong to `.X86`, and ARM families to `.Arm`. Names such as `Avx512F.VL` use C# notation for nested types.

Values are modelled as bit patterns with lane zero in the least-significant bits. Integer arithmetic wraps at the lane width. Floating-point vector types appear in a few reinterpretation, selection and mask operations; this does **not** provide floating-point arithmetic semantics.

## Overview

| Family | Extractable operations |
| --- | --- |
| [Portable vectors](#portable-vector-operations) | Selected integer arithmetic, bitwise/equality operators, lane comparisons, construction (including from a byte span), typed unaligned `Vector128<T>` / `Vector256<T>` loads and stores through a reference, extraction, reductions, arithmetic shifts and bit reinterpretation |
| [SSE](#sse) | `Sse2.ShiftLeftLogical128BitLane`, widening even-lane `Sse2.Multiply`, `Ssse3.AlignRight`, `Ssse3.Shuffle`; SSE4.1/4.2 getters only |
| [AVX](#avx) | Selected `MoveMask`, `Blend`, `TestZ` overloads |
| [AVX2](#avx2) | `Permute4x64`, byte `Shuffle`, `Blend`, `Add`, `CompareEqual`, `CompareGreaterThan`, widening even-lane `Multiply`, bitwise operations, logical shifts |
| [AVX512](#avx512) | F.VL alignment, ternary logic, two-table quadword permutation and unsigned comparisons; DQ mask extraction and DQ.VL low multiplication on 256-bit vectors; F unsigned comparisons and DQ mask extraction on 512-bit vectors |
| [BMI](#bmi) | `Bmi1.BitFieldExtract(uint, byte, byte)`, `Bmi2.X64.MultiplyNoFlags(ulong, ulong)` |
| [X86Base](#x86base) | `X86Base.X64.DivRem(ulong, ulong, ulong)` returning `(ulong Quotient, ulong Remainder)` |
| [AES](#aes) | x86 `Aes.Encrypt`; ARM64 `Aes.Encrypt` and `Aes.MixColumns` |
| [ARM](#arm) | `AdvSimd.ExtractVector128`, `ReverseElement8`, `Arm64.ZipLow` and `Arm64.ZipHigh` on `ulong` lanes, unsigned `ExtractNarrowingLower` and `MultiplyWideningLower`, `ArmBase.Arm64.MultiplyHigh(ulong, ulong)` |

An enabled CPU feature does not imply support for all of its APIs.
Float and double vectors support selected bit operations only.
The tables below list the supported Vector64 and Vector512 signatures.
See the [profile table](#feature-getters-profiles-and-execution-restrictions) for the flags enabled by each built-in profile.

## Portable vector operations

Rows apply to the named widths, with matching input/output widths. The bitwise and equality
operators accept Vector128, Vector256 and Vector512. These portable vector operations require no
ISA flag in the extractor and can be modelled under the `scalar` profile; that choice concerns
the model's semantics and makes no claim about how a JIT implements them.

| API / operation | Accepted element types / overloads | Model |
| --- | --- | --- |
| `Vector128<T>.Count`, `Vector256<T>.Count` | `T = byte`, `int`, `uint`, `long`, `ulong` | Fixed vector width divided by element width, returned as `int`; independent of hardware acceleration and available under `scalar` |
| `Vector128<T>` / `Vector256<T>` operators `+`, `-`, `*` | `T = ulong`, two vector operands | Per-lane wrapping 64-bit addition, subtraction and multiplication. A product keeps the low 64 bits of each lane product |
| Operators `&`, `\|`, `^`, `~` | `T = byte`, `int`, `uint`, `long`, `ulong` | Bitwise operations on the complete vector |
| Operator `==` | `T = byte`, `int`, `uint`, `long`, `ulong` | Boolean equality of all bits; `!=` is not mapped |
| `Vector128.LessThan<ulong>`, `Vector256.LessThan<ulong>` | Two vectors of `ulong` | Unsigned per-lane comparison; each result lane is all ones or zero |
| `Vector128.LessThan<long>`, `Vector256.LessThan<long>` | Two vectors of `long` | Signed per-lane comparison; each result lane is all ones or zero |
| `Vector128.Equals<T>`, `Vector256.Equals<T>` | Two vectors of `byte` or `ulong` | Each matching lane has all bits set and each other lane is zero |
| `Vector128.EqualsAll<T>`, `Vector256.EqualsAll<T>`, `Vector512.EqualsAll<T>` | `T = byte`, `int`, `uint`, `long`, `ulong` | One Boolean result |
| `Vector128.GetElement<ulong>`, `Vector256.GetElement<ulong>` | Vector and `int` index | Return one `ulong`; valid indices are 0 to 1 / 0 to 3; other indices fail |
| `Vector128<T>.Zero`, `Vector256<T>.Zero`, `Vector512<T>.Zero` | `T = byte`, `int`, `uint`, `long`, `ulong` | All-zero vector |
| `Vector128<T>.AllBitsSet`, `Vector256<T>.AllBitsSet`, `Vector512<T>.AllBitsSet` | `T = byte`, `int`, `uint`, `long`, `ulong` | All-one vector |
| `Vector128.Create`, `Vector256.Create` | One `ulong`, or respectively two/four `ulong` arguments | Broadcast one value, or construct the individual lanes |
| `Vector128.Create`, `Vector256.Create` | Respectively four/eight `uint` arguments | Construct the 32-bit lanes, first argument lowest |
| `Vector128.CreateScalar`, `Vector256.CreateScalar` | One `ulong` or one `uint` | Put the value in the low lane and zero the remaining bits |
| `Vector128.CreateScalarUnsafe` (128-bit only) | One `ulong` | Put the value in the low lane; the upper lane is unspecified, and only `GetElement(0)`, `GetLower`, `As*`, the AVX2 shift counts and the [lanewise operations](#unspecified-upper-lanes) may read the result (see [SOUNDNESS](SOUNDNESS-RUNTIME.md#runtime-assumptions)) |
| `Vector64.ToVector128Unsafe` | One `Vector64<ulong>` | As `CreateScalarUnsafe`: the low lane is the word and the upper lane is unspecified |
| `Vector128.GetLower` | One `Vector128<ulong>` | The low lane as a `Vector64<ulong>`; on a `ToVector128Unsafe` or `CreateScalarUnsafe` result it reads only the defined lane |
| `Vector128.Create` (128-bit only) | Two `Vector64<ulong>` | Construct the two lanes, first operand lowest |
| `Vector512.Create` (512-bit only) | Two `V256<ulong>` | Concatenate, first operand in the low half |
| `Vector128.Create<byte>`, `Vector256.Create<byte>` | One `ReadOnlySpan<byte>` | Read the first 16/32 bytes; a shorter span throws `ArgumentOutOfRangeException`. Shares the `MemoryMarshal.Read` model ([opcodes](OPCODES.md)), including its bounds, initialization and lifetime checks |
| `Vector128.LoadUnsafe<T>` / `StoreUnsafe<T>`, `Vector256.LoadUnsafe<T>` / `StoreUnsafe<T>` | `T = byte`, `int`, `uint`, `long`, `ulong`; `ref T`, optionally a `nuint` element offset; stores take the vector first | Checked 16/32-byte transfer after `Unsafe.Add<T>`. Offsets scale by the element size with 64-bit native wrapping. Allocation bounds, lifetime, initialization masks and write authority are preserved. The `vector128LoadAt_eq_add_load128` / `vector256LoadAt_eq_add_load256` and corresponding store lemmas prove equivalence to the existing checked operations. `vector128LoadAt_readOnly_eq_add_load128` and `vector256LoadAt_readOnly_eq_add_load256` cover readonly sources |
| `Vector64.LoadUnsafe<ulong>` / `StoreUnsafe<ulong>` | `ref ulong`, optionally a `nuint` element offset; stores take the vector first | Checked 8-byte transfer of one word, with the same offset, bounds, lifetime and write-authority checks as the 128-bit row. An uninitialized byte faults rather than producing a snapshot |
| `Vector128.ShiftRightArithmetic`, `Vector256.ShiftRightArithmetic` | Vector of `long` and `int` count | Signed 64-bit lane shifts; count modulo 64 |
| `Vector128.ExtractMostSignificantBits<T>`, `Vector256.ExtractMostSignificantBits<T>` | Vector of `byte` or `ulong` | Return a `uint` with bit `i` equal to the high bit of lane `i` and unused bits zero |
| `Vector128.Sum<ulong>`, `Vector256.Sum<ulong>` | Vector of `ulong` | Wrapping sum of the 64-bit lanes |
| `AsByte`, `AsUInt32`, `AsInt64`, `AsDouble`, `AsUInt64`, `AsInt32`, `AsSingle` on `Vector128` / `Vector256` | Source element type is `ulong`, `byte`, `uint`, `long`, `int` or `float`; target is the named type | Preserve the bit pattern. The extractor does not accept `double` as a source for these casts |

`CreateScalarUnsafe`, `ToVector128Unsafe`, `GetLower`, `GetElement`, `LoadUnsafe<T>` and `StoreUnsafe<T>` retain their `call` instruction.
The evaluation stack represents a Vector64 intermediate as one 64-bit word.
Portable calls use `Vector64<ulong>`. Only the two [ARM](#arm) calls for narrowing and widening use `Vector64<uint>`.
Vector64 locals, method parameters, fields and other element types remain unsupported.

### Unspecified upper lanes

The 128-bit `^` on `ulong` lanes and the four [SHA3](#arm64-sha3) instructions accept an operand whose upper lane is unspecified. They compute the low lane from the operands' low lanes and leave the result's upper lane unspecified, so a later read, comparison, store or return of that lane still faults. [UnspecifiedLanes.lean](../CIL/SIMD/UnspecifiedLanes.lean) proves that, for every possible upper lane of every such operand, the instruction's whole-vector result has the same low lane. Other whole-vector operations, including `&`, `|` and `~`, still fault on an unspecified lane.

No other element types or operators are implied. Of the `*` overloads, only the product of two `ulong` vectors is mapped: products with a scalar operand and products of other element types are rejected. Vector512 is limited to bitwise/equality operators, the rows naming it and the [vector storage](OPCODES.md#vector-storage-and-fields) instructions, and there is no general vector load/store API coverage beyond the byte-span `Create` and typed 64/128/256-bit `LoadUnsafe`/`StoreUnsafe` rows. `Vector256.Create<ulong>(ReadOnlySpan<ulong>)` and vector transfers of other element types or widths are not mapped. The specific vector `ldobj`/`stobj` cases are documented in the [opcode table](OPCODES.md).

The managed-reference `LoadUnsafe` and `StoreUnsafe` overloads require neither vector alignment nor natural element alignment.
The .NET implementations in [Vector128](https://github.com/dotnet/dotnet/blob/297acf930fb0f5c07fd4e51d78e521b4ad2e5d1f/src/runtime/src/libraries/System.Private.CoreLib/src/System/Runtime/Intrinsics/Vector128.cs) and [Vector256](https://github.com/dotnet/dotnet/blob/297acf930fb0f5c07fd4e51d78e521b4ad2e5d1f/src/runtime/src/libraries/System.Private.CoreLib/src/System/Runtime/Intrinsics/Vector256.cs) use `Unsafe.ReadUnaligned` and `Unsafe.WriteUnaligned`, with `Unsafe.Add<T>` for element offsets.
The caller must supply valid storage for all 16 or 32 bytes; these APIs do not perform bounds checks.
LeanCIL checks that obligation in its memory model, without claiming that an invalid CLR access throws the model's fault.
These operations provide no atomicity guarantee; the model assumes the storage is not concurrently mutated.

## SSE

| Exact API | Arguments -> result | Required feature | Model |
| --- | --- | --- | --- |
| `Sse2.ShiftLeftLogical128BitLane` | `V128<ulong>, byte` -> `V128<ulong>` | `Sse2` | Shift the whole vector left by a byte count, zero-filling; counts >= 16 yield zero |
| `Sse2.Multiply` | `V128<uint>, V128<uint>` -> `V128<ulong>` | `Sse2` | `pmuludq`: multiply unsigned 32-bit lanes 0 and 2 into two 64-bit products |
| `Ssse3.AlignRight` | `V128<byte>, V128<byte>, byte` -> `V128<byte>` | `Ssse3` | Extract a 16-byte window from the concatenation, with the second operand as the low half; out-of-range bits are zero |
| `Ssse3.Shuffle` | `V128<byte> value, V128<byte> mask` -> `V128<byte>` | `Ssse3` | `pshufb`: byte `i` is zero when bit 7 of mask byte `i` is set, else the value byte selected by its low four bits |

SSE4.1 and SSE4.2 capability getters are recognised, but their instruction APIs have no
mappings. There is no general SSE/SSE2 arithmetic, comparison or load/store support. Of the
`Sse2.Multiply` overloads only the unsigned `Vector128<uint>` one is mapped; the `double`
overload and the signed `Sse41.Multiply` (`pmuldq`) are not.

## AVX

All rows require the `Avx` feature.

| Exact API | Arguments -> result | Model |
| --- | --- | --- |
| `Avx.MoveMask` | `V256<double>` -> `int` | Collect the four 64-bit lane sign bits |
| `Avx.MoveMask` | `V256<float>` -> `int` | Collect the eight 32-bit lane sign bits |
| `Avx.Blend` | `V256<float>, V256<float>, byte` -> `V256<float>` | Select each 32-bit lane from the first or second vector using its control bit |
| `Avx.TestZ` | `V256<ulong>, V256<ulong>` -> `bool` | Test whether the bitwise intersection is zero |

The float/double overloads above operate on bits; floating-point addition, comparisons, rounding and exceptions are not modelled.

## AVX2

All rows require `Avx2` and operate on 256-bit vectors.

| Exact API | Arguments -> result | Model |
| --- | --- | --- |
| `Avx2.Permute4x64` | `V256<ulong>, byte` -> `V256<ulong>` | Four 2-bit selectors choose the output lanes |
| `Avx2.Shuffle` | `V256<byte> value, V256<byte> mask` -> `V256<byte>` | `vpshufb`: the `Ssse3.Shuffle` rule in each 128-bit half; mask bits 4-6 are ignored, so no byte crosses between halves |
| `Avx2.Blend` | Two `V256<uint>` or two `V256<int>`, then `byte` -> matching vector type | Select each 32-bit lane using a control bit |
| `Avx2.Add` | `V256<ulong>, V256<ulong>` -> `V256<ulong>` | Wrapping lane addition |
| `Avx2.CompareEqual` | `V256<ulong>, V256<ulong>` -> `V256<ulong>` | Per-lane all-one/zero equality masks |
| `Avx2.CompareGreaterThan` | `V256<long>, V256<long>` -> `V256<long>` | Signed per-lane greater-than masks |
| `Avx2.Multiply` | `V256<uint>, V256<uint>` -> `V256<ulong>` | Multiply unsigned 32-bit lanes 0, 2, 4 and 6 into four 64-bit products |
| `Avx2.ShiftLeftLogical`, `Avx2.ShiftRightLogical` | `V256<ulong>, byte` -> `V256<ulong>` | Logical shifts of each 64-bit lane; counts >= 64 yield zero |
| `Avx2.ShiftLeftLogical`, `Avx2.ShiftRightLogical` | `V256<ulong>, V128<ulong>` -> `V256<ulong>` | Shift each lane by the count's lane 0; counts of 64 or more yield zero; the upper count lane is ignored |
| `Avx2.And`, `Avx2.Or`, `Avx2.Xor`, `Avx2.AndNot` | `V256<ulong>, V256<ulong>` -> `V256<ulong>` | Bitwise operations; `AndNot(a, b)` is `~a & b` |

The rows above are the exact widths and overloads admitted. For example, accepting `Add` on
`ulong` vectors does not enable `Add` on byte or 32-bit lanes.

## AVX512

The AVX512 operations use **256-bit operands**, including the VL APIs, except the last two rows, which take `V512<ulong>`.

| Exact API | Arguments -> result | Required feature | Model |
| --- | --- | --- | --- |
| `Avx512F.VL.AlignRight64` | Two `V256<ulong>`, then `byte` -> `V256<ulong>` | `Avx512FVL` | Extract four lanes from the concatenation, second operand low; control modulo four |
| `Avx512F.VL.TernaryLogic` | Three `V256<ulong>`, then `byte` -> `V256<ulong>` | `Avx512FVL` | Per-bit 3-input truth table; control index is `4*a + 2*b + c` |
| `Avx512F.VL.PermuteVar4x64x2` | `V256<ulong> lower, V256<ulong> indices, V256<ulong> upper` -> `V256<ulong>` | `Avx512FVL` | VPERMI2Q/VPERMT2Q: bits 1:0 of each index lane pick a lane and bit 2 the table, `lower` when clear; higher bits are ignored |
| `Avx512F.VL.CompareLessThan` | Two `V256<ulong>` -> `V256<ulong>` | `Avx512FVL` | Unsigned per-lane less-than masks |
| `Avx512F.VL.CompareGreaterThan` | Two `V256<ulong>` -> `V256<ulong>` | `Avx512FVL` | Unsigned per-lane greater-than masks |
| `Avx512F.VL.CompareGreaterThanOrEqual` | Two `V256<ulong>` -> `V256<ulong>` | `Avx512FVL` | Unsigned per-lane greater-than-or-equal masks |
| `Avx512DQ.MoveMask` | `V256<ulong>` -> `int` | `Avx512DQ` | Collect the four 64-bit lane sign bits |
| `Avx512DQ.VL.MultiplyLow` | Two `V256<ulong>` -> `V256<ulong>` | `Avx512DQVL` | Low 64 bits of each lane product |
| `Avx512F.CompareLessThan`, `Avx512F.CompareGreaterThan` | Two `V512<ulong>` -> `V512<ulong>` | `Avx512F` | Unsigned per-lane masks over eight lanes |
| `Avx512DQ.MoveMask` | `V512<ulong>` -> `int` | `Avx512DQ` | Collect the eight 64-bit lane sign bits |

The built-in `x64-v4` profile enables F, DQ and both VL forms together.

## BMI

These operations use scalar integer operands, not vectors.

| Exact API | Arguments -> result | Required feature | Model |
| --- | --- | --- | --- |
| `Bmi1.BitFieldExtract` | `uint, byte start, byte length` -> `uint` | `Bmi1` | Extract a bit field; start >= 32 yields zero, length is clipped to the remaining bits |
| `Bmi2.X64.MultiplyNoFlags` | `ulong, ulong` -> `ulong` | `Bmi2` | Return the high 64 bits of the unsigned 128-bit product |

The pointer-output `MultiplyNoFlags` overload is not mapped. The .NET 11 CoreCLR profile validator requires BMI1, BMI2 and AVX2 to agree.

## X86Base

| Exact API | Arguments -> result | Required feature | Model |
| --- | --- | --- | --- |
| `X86Base.X64.DivRem` | `ulong lower, ulong upper, ulong divisor` -> `ValueTuple<ulong, ulong>` | `X86Base64` | Divide `upper * 2^64 + lower` by `divisor`; Item1 (`Quotient`) is the quotient and Item2 (`Remainder`) the remainder |

The precondition is `upper < divisor`, so the quotient fits in 64 bits. Otherwise the instruction raises #DE, and the checked interpreter stops with the `unsupported` fault `hardwareDivideError`. CoreCLR reports #DE as a `DivideByZeroException` or an `OverflowException`, but [optimized code can skip the division](SOUNDNESS-RUNTIME.md#faults-in-optimized-code), so a proof cannot conclude that either is raised. `CIL.Safety.divRem_fields` proves that Item1 and Item2 of a successful call are the `Nat` quotient and remainder, and `CIL.Safety.divRem_fault` that every input violating the precondition is unsupported. The result is a 16-byte aggregate with Item1 at offset 0 and Item2 at offset 8; extraction requires the recomputed `ValueTuple<ulong, ulong>` layout to match it. The 32-bit `X86Base.DivRem` and the signed overloads are not mapped. The API is marked experimental (`SYSLIB5004`) in .NET 11, and only this exact signature is recognised.

## AES

| Exact API | Arguments -> result | Required feature | Model |
| --- | --- | --- | --- |
| `X86.Aes.Encrypt` | `V128<byte> state, V128<byte> roundKey` -> `V128<byte>` | `aes` | AESENC: ShiftRows, SubBytes and MixColumns of the state, then XOR with the round key |
| `Arm.Aes.Encrypt` | `V128<byte> state, V128<byte> roundKey` -> `V128<byte>` | `armAes` | AESE: XOR with the round key, then ShiftRows and SubBytes |
| `Arm.Aes.MixColumns` | `V128<byte>` -> `V128<byte>` | `armAes` | AESMC: FIPS-197 MixColumns |

Byte `i` of the vector is AES state byte `i` (row `i % 4`, column `i / 4`), as when a block is loaded from memory. The S-box is computed as the GF(2^8) inverse followed by the FIPS-197 affine map, and [AES.lean](../CIL/SIMD/AES.lean) proves `armAes_round_eq_aesEncryptRound`: `MixColumns(AESE(state, 0)) ^ roundKey` equals AESENC for every state and key, so a hash round written either way computes the same value on both architectures. No built-in profile enables AES; declare `aes` or `armAes` in a custom profile ([runtime profiles](RUNTIME-PROFILES.md)). Decryption, key generation, `Pclmulqdq` and the VAES widths are not mapped.

## ARM64 SHA3

| Exact API | Arguments -> result | Required feature | Model |
| --- | --- | --- | --- |
| `Arm.Sha3.Xor` | `V128<ulong> value1, V128<ulong> value2, V128<ulong> value3` -> `V128<ulong>` | `armSha3` | EOR3: `value1 ^ value2 ^ value3` |
| `Arm.Sha3.BitwiseClearXor` | `V128<ulong> xor, V128<ulong> value, V128<ulong> mask` -> `V128<ulong>` | `armSha3` | BCAX: `xor ^ (value & ~mask)` |
| `Arm.Sha3.BitwiseRotateLeftBy1AndXor` | `V128<ulong> xor, V128<ulong> rol1` -> `V128<ulong>` | `armSha3` | RAX1: `xor ^ RotateLeft(rol1, 1)` in each 64-bit lane |
| `Arm.Sha3.XorRotateRight` | `V128<ulong> left, V128<ulong> right, byte count` -> `V128<ulong>` | `armSha3` | XAR: `RotateRight(left ^ right, count)` in each 64-bit lane. Only counts 0 to 63 are admitted |

Each model follows the instruction's pseudocode in the Arm Architecture Reference Manual, and [Sha3.lean](../CIL/SIMD/Sha3.lean) restates each on `pack128` lanes so a Keccak proof can rewrite into scalar XOR, AND-NOT and rotations. Only the `ulong` overloads of `Xor` and `BitwiseClearXor` are mapped; their other element types, and the SVE `SveSha3` class, are not. No built-in profile enables SHA3; declare `armSha3` in a custom profile ([runtime profiles](RUNTIME-PROFILES.md)). The intrinsics suite extracts a Keccak theta, rho and chi slice under such a profile and compares it with the portable steps; the [ARM64 hardware workflow](CI.md#other-workflows) compares the four instructions with the model on Apple silicon.

## ARM

| Exact API | Arguments -> result | Required feature | Model |
| --- | --- | --- | --- |
| `AdvSimd.ExtractVector128` | `V128<ulong>, V128<ulong>, byte index` -> `V128<ulong>` | `AdvSimd` | Extract two 64-bit lanes from the concatenation, first operand low. Only indices 0 and 1 are admitted |
| `AdvSimd.ReverseElement8` | `V128<ulong>` -> `V128<ulong>` | `AdvSimd` | REV64 on bytes: reverse the bytes of each 64-bit lane, as `BinaryPrimitives.ReverseEndianness` does, without moving the lanes |
| [`AdvSimd.ExtractNarrowingLower`](https://learn.microsoft.com/dotnet/api/system.runtime.intrinsics.arm.advsimd.extractnarrowinglower?view=net-11.0) | `V128<ulong>` -> `V64<uint>` | `AdvSimd` | XTN keeps the low 32 bits of each lane in order, without saturation |
| [`AdvSimd.MultiplyWideningLower`](https://learn.microsoft.com/dotnet/api/system.runtime.intrinsics.arm.advsimd.multiplywideninglower?view=net-11.0) | `V64<uint>, V64<uint>` -> `V128<ulong>` | `AdvSimd` | UMULL returns the full unsigned 64-bit product of each pair of 32-bit lanes |
| `AdvSimd.Arm64.ZipLow` | `V128<ulong>, V128<ulong>` -> `V128<ulong>` | `AdvSimd` | ZIP1 (2D): lane 0 of the first operand, then lane 0 of the second |
| `AdvSimd.Arm64.ZipHigh` | `V128<ulong>, V128<ulong>` -> `V128<ulong>` | `AdvSimd` | ZIP2 (2D): lane 1 of the first operand, then lane 1 of the second |
| `ArmBase.Arm64.MultiplyHigh` | `ulong, ulong` -> `ulong` | `ArmBase64` | High 64 bits of the unsigned 128-bit product |

The model admits only the listed ARM overloads and the [AES](#aes) and [SHA3](#arm64-sha3) operations.
Portable Vector128 operations also work under an ARM profile when their signatures match the first table.
Narrowing both operands before UMULL gives the same two products as SSE2 `Multiply` on the even 32-bit lanes.
The intrinsics suite checks REV64 against `ReverseEndianness` within each lane and runs the compiled method on hosts that support AdvSimd.
The ZIP lane order follows the Arm Architecture Reference Manual (A64 ZIP1 and ZIP2).
The ARM64 hardware workflow compares ZIP1, ZIP2, XTN, UMULL, `GetLower`, the two-half `Create` and the defined lane of `ToVector128Unsafe` with host results.

## Feature getters, profiles and execution restrictions

Recognised `IsSupported` getters are `X86Base.X64`, `Sse2`, `Ssse3`, `Sse41`, `Sse42`, `Avx`, `Avx2`, `Avx512F`, `Avx512F.VL`, `Avx512DQ`, `Avx512DQ.VL`, `Avx512Vbmi`, `Avx512Vbmi.VL`, `Bmi1`, `Bmi2.X64`, x86 `Aes`, `Aes.X64`, `AdvSimd`, `AdvSimd.Arm64`, `ArmBase.Arm64`, ARM64 `Aes`, `Aes.Arm64`, `Sha3` and `Sha3.Arm64`. `AdvSimd.Arm64` answers with the `AdvSimd` capability, `Avx512Vbmi.VL` with the `Avx512Vbmi` capability, each 64-bit `Aes` class with its architecture's AES capability (`aes` or `armAes`) and `Sha3.Arm64` with `armSha3`, as .NET 11 reports each pair together ([runtime profiles](RUNTIME-PROFILES.md)). No built-in profile enables `Avx512Vbmi`, either AES capability or `armSha3`; declare them in a [custom profile](RUNTIME-PROFILES.md#profile-selection). `Vector128.IsHardwareAccelerated`, `Vector256.IsHardwareAccelerated` and `Vector512.IsHardwareAccelerated` are also recognised. No built-in profile enables Vector512 acceleration, since .NET 11 leaves it off on some AVX-512 hardware; declare `vector512Accelerated` in a custom v4 profile. The getter result comes from the chosen profile, not the host CPU. Other getters are rejected.

| Built-in profile | Enabled capabilities |
| --- | --- |
| `scalar` | No hardware feature flags |
| `x64-sse42` | `X86Base64`, `Sse2`, `Ssse3`, `Sse41`, `Sse42`, `Vector128Accelerated` |
| `x64-v3` | The above plus `Avx`, `Avx2`, `Bmi1`, `Bmi2`, `Vector256Accelerated` |
| `x64-v4` | The above plus `Avx512F`, `Avx512FVL`, `Avx512DQ`, `Avx512DQVL` |
| `arm64-advsimd` | `ArmBase64`, `AdvSimd`, `Vector128Accelerated` |

Profiles target .NET 11 CoreCLR, and both the extractor and the Lean certificate reject capability
sets that split its runtime groups or, on x64, fall below its `x86-64-v2` baseline. [Runtime profiles](RUNTIME-PROFILES.md) gives the group
constraints, the custom-profile rules and the measured x64 and arm64 runtimes. Changing a profile
requires fresh extraction and proof verification; certificates from another profile do not acquire
its capabilities.

Pass the profile after the extraction output directory, for example:

```sh
leancil extract MyAssembly.dll "Operations::Method(ulong)" artifacts/Method x64-v3
```

A reachable ISA-specific intrinsic whose required flag is false is rejected. Profile-based reachability can exclude a branch; excluded instructions remain explicit unsupported placeholders, and changing profiles invalidates the artifacts.

Byte controls are consumed by the Lean evaluator as `i32` values in 0 to 255; other shapes or values fail. ARM extraction and vector element access impose the narrower bounds stated above. The model does not establish JIT immediate-operand lowering or physical CPU behaviour; those are part of the [runtime correspondence assumptions](SOUNDNESS.md). Supporting a vector type in metadata alone does not support every operation on it.

For `Permute4x64`, `Blend` and `TernaryLogic`, evaluation lemmas expose the control as
`BitVec.ofNat 8 n`, matching the lane lemmas and normalized branch facts. Write concrete
controls as `27#8` or `0x1B#8` in a rewrite lemma so `rw` matches the stepped expression.

For `Vector128.Zero`, `Vector256.Zero` and `Vector512.Zero`, write `0#128`, `0#256` and
`0#512` in rewrite lemmas. Evaluation and normalized branch facts both use these forms.
For example, `CIL.Vector.avx512_incoming` rewrites
`alignRight64 (pack256 a b c d) 0#256 3` in both a branch guard and the returned vector.

## Source and validation boundary

The extraction inventory comes from [RuntimeModels.cs](../Extractor/RuntimeModels.cs) and [FeatureProfiles.cs](../Extractor/FeatureProfiles.cs). Operand checks and operation evaluation are defined in [Intrinsics.lean](../CIL/SIMD/Intrinsics.lean), with bit-level functions in the [SIMD modules](../CIL/SIMD).

A Lean definition without an extractor mapping is not extractable. These tables describe implemented support, not exhaustive testing of every overload or universal correctness of user methods. See [validation](VALIDATION.md) for the suites that test it and the [opcode table](OPCODES.md) for non-intrinsic CIL support.

`initobj` of a `Vector128<T>`, `Vector256<T>` or `Vector512<T>` over `byte`, `int`, `uint`, `long`
or `ulong` clears 16, 32 or 64 bytes; [vector storage](OPCODES.md#vector-storage-and-fields)
lists the other storage instructions and the field rules. The translation certificate binds the
raw opcode, full type identities and byte width. These ordinary memory writes need no SIMD ISA
capability and require a valid modeled profile. They retain ordinary write bounds and access
checks. Vector512 field layouts are not supported, and the model does not verify CoreCLR behavior.
