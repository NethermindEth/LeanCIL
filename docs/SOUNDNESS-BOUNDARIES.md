# Verification guarantees and their limits

<!-- audience: maintainers -->

Start with the [trust assumptions](SOUNDNESS.md#trusted-components-and-deployment-assumptions).
Each row names the definition or check responsible for a claim. The last column links to its
proof or validation method. A link to source lets a reviewer check that the claim still follows
when the definition changes.

## Extraction and reconstruction

| Owner | Guarantee | Required input or limit | Evidence |
| --- | --- | --- | --- |
| [`RawInstruction`](../CIL/Extraction/Generics.lean) | Records the byte offset, opcode and operand with branch targets as instruction indices | The decoder needs body bytes and token evidence. A C# `static volatile int` requires a [checked FieldDef](../CIL/Extraction/MetadataBinding.lean) and [a volatile prefix at every load or store](../CIL/Extraction/BodyDecoding.lean). Both instructions must be unreachable. | [Body decoding](SOUNDNESS-EVIDENCE.md#method-body-decoding) |
| [`checkRegions`](../CIL/Extraction/ExceptionRegions.lean) | Requires every `endfinally` to lie directly in a finally handler | Checks decoded instructions, including unreachable ones and bodies with no clauses | [Body decoding](SOUNDNESS-EVIDENCE.md#method-body-decoding) |
| [`checkArrayAddressOperand`](../CIL/Extraction/MetadataBinding.lean) | Checks the rectangular array `Address` MemberRef against the primitive element and rank of its TypeSpec parent | [Each use](../CIL/Extraction/BodyDecoding.lean) must be a `readonly. call` with [two unreachable holes](../CIL/Extraction/Prefixes.lean) | [Body decoding](SOUNDNESS-EVIDENCE.md#method-body-decoding) |
| [`Instruction`](../CIL/Instructions.lean) | Names a case of the executable CIL instruction set | A represented opcode may fault or be unreachable | [Opcode coverage](OPCODES.md) |
| [`TranslationValid`](../CIL/Extraction/Translation.lean) | Checks the emitted program against supplied evidence. Full correspondence with raw CIL requires further proof. | The ordinary check takes raw rows, assembly pins and platform definitions as inputs | [Checked relations](SOUNDNESS-EVIDENCE.md#independently-checked-extraction-evidence) |
| [`MethodEvidenceValid.code_eq`](../CIL/Extraction/Translation.lean) | The whole instruction list equals the decoding of the closed body. The [span pointer fold](SOUNDNESS-EVIDENCE.md#folded-instruction-patterns) keeps a local's reference through `conv.u`. | Uses the validated record and its links. An unlinked external MethodSpec on an undescribed owner still requires its closed identity | [Decoding checks](SOUNDNESS-EVIDENCE.md#independently-checked-extraction-evidence) |
| [`MethodEvidenceValid.modelsAgree`](../CIL/Extraction/Translation.lean) | Live calls satisfy the model or link checks, folded calls match their roles and dead calls keep holes | The selected models still require runtime correspondence | [Runtime assumptions](SOUNDNESS-RUNTIME.md#runtime-assumptions) |
| [`MethodEvidenceValid.ofBody?`](../CIL/Extraction/DecodedMethod.lean) | Reconstructs the same method from a validated record | Uses the method profile, environment, reachability and links | [Decoded body equality](../CIL/Extraction/DecodedMethod.lean) |
| [`decodedProgram?_eq_some`](../CIL/Safety/DecodedSummary.lean) | Decoding yields the specified program | Requires valid program bindings and body decodings under one profile and layout environment | [`BodiesDecode`](../CIL/Safety/DecodedSummary.lean) |
| [`TranslationValid.entry`](../CIL/Runtime/ProgramEntry.lean) | Selects a closed executable entry for a supported target or returns none | Open imports and unsupported constructor packages cannot supply that entry | [`ProgramEntry.invoke`](../CIL/Runtime/ProgramEntry.lean) |
| [`BodiesBound`](../StrictBinding/Evidence.lean) | Checks the method bytes against the pinned image at the claimed MethodDef token | The caller supplies the image digests and the deep check covers the carried bodies | [`bodyClaimBound`](../StrictBinding/Bind.lean) |
| [`MetadataRowsBound`](../StrictBinding/Evidence.lean) | The deep check binds the carried metadata claims to pinned images | Applies to the rows covered by the supplied evidence | [`StrictBinding.sliceMatches_of_metadataRowsBound`](../StrictBinding/Evidence.lean) |
| [`ImportedLayoutsChecked.physical`](../StrictBinding/ImportedLayouts.lean) | The deep check binds each selected struct's published layout to the pinned implementation | All selected implementations must be pinned. The check supplies no interface identities. | [Typed import metadata](SOUNDNESS-EVIDENCE.md#typed-import-metadata) |

The extraction certificate checks consistency with the evidence the extractor supplies.
The reconstruction equations identify the executable method and program under the listed
hypotheses. They give one execution semantics for that code. They leave the binding of supplied
inputs to the image, the runtime models and the behavior of the deployed CLR as distinct
obligations. [Deep verification](CLI.md#deep-verification) checks additional image bindings
within its coverage.

For [virtual dispatch](SOUNDNESS-EXECUTION.md#virtual-dispatch),
[`virtualTableValid`](../CIL/Extraction/Dispatch.lean) checks each receiver's body against the
class hierarchy and method declarations supplied by the [extractor](../Extractor/VirtualDispatch.cs).
It rejects a matching new slot below the requested slot's owner, including on an abstract class.

## Checked execution

| Owner | Guarantee | Required input or limit | Evidence |
| --- | --- | --- | --- |
| [`CIL.step`](../CIL/Semantics.lean) | Evaluates a supported instruction on stack values and returns an optional action | The calling interpreter handles frames and the surrounding execution | [Instruction rules](SOUNDNESS-EXECUTION.md#definitions-and-proved-properties) |
| [`CIL.Safety.step`](../CIL/Safety/Execution.lean) | Steps one instruction in its checked frame. [Block copies](OPCODES.md#block-memory-and-alignment-prefixes) accept a readonly source but require a writable destination. | Requires a body, current arguments, frame, stack and memory | [Checked semantics](SOUNDNESS-EXECUTION.md) |
| [`RunVisits`](../CIL/Safety/ExecutionPrefixes.lean) | Includes memory on entry to a catch or finally handler and the final memory of a successful run | Handler entry requires checked recovery, including the faulting child's trace for calls and constructors | [Memory observations](SOUNDNESS-EXECUTION.md#definitions-and-proved-properties) |
| [`Memory.Equivalent.run`](../CIL/Safety/ExecutionEquivalence.lean) | Preserves located faults or returned values and equivalent final memory through catch and finally handlers | Equivalent memories and identical remaining inputs | [Store views](SOUNDNESS-EXECUTION.md#definitions-and-proved-properties) |
| [`runFaulting_congr_region`](../CIL/Safety/RegionRun.lean) | Preserves the full result including fault and unwind state | Programs agree on a closed region containing the start and every pc of each included method with handlers. For suffixes, [`regionHandlersCheck`](../CIL/Safety/RegionRun.lean) checks handler coverage. | [Region reuse](SOUNDNESS-EXECUTION.md#method-body-embedding) |
| [`ProgramRenaming`](../CIL/Safety/MethodRenaming.lean) | Pairs each source method with a target method at the same index | Both methods in each pair have empty exception tables. Extra target methods can have handlers. | [Allocation refinement](SOUNDNESS-EXECUTION.md#dead-locals) |
| [`runFaulting_relocate`](../CIL/Safety/Linking.lean) | Preserves checked execution through catch and finally handlers, relocating call targets and fault origins | A closed library, its relocated methods and a frame with relocated pending faults | [Execution guarantees](SOUNDNESS-EXECUTION.md#definitions-and-proved-properties) |
| [`invoke`](../CIL/Safety/Execution.lean) | Enters a method in a fresh frame and produces a result or a located fault | Execution is fuel bounded and proofs state their input conditions | [Invocation proofs](SOUNDNESS-EXECUTION.md) |
| [`ExternalEffects`](../Extractor/ExternalEffects.cs) | Checks the assembly and signature of each reached effect and replays its selection and slot binding. [Integer field selection](../Extractor/AtomicEffects.cs) also requires a direct call and the caller's own mutable `Int32` FieldDef. | The handler supplies the behavior of a method whose implementation the caller does not extract | [Selecting external effects](CONTRACT-INTERFACES.md#selecting-external-effects) |
| [`Resumable.invoke`](../CIL/Safety/ResumableImports.lean) | Checks primitive widths, interface receivers, [Monitor objects and readable, writable Enter flags](CONTRACT-INTERFACES.md#checking-a-c-lock) and [selected field operands](SOUNDNESS-EVIDENCE.md#selected-integer-field-operands). `retryAt` rechecks retained arguments and permissions in the supplied memory. | The handler supplies the responses and scheduling policy. Responses carry no exception object, and `recover` makes one for an overflow or a zero divisor. | [Resuming an imported call](CONTRACT-INTERFACES.md#resuming-an-imported-call) |
| [`Resumable.Ensures`](../CIL/Safety/ResumableContracts.lean) | Requires a finite normal return under the selected handler and retry bound | The consumer supplies the initial world and proves any invariant across returns, raises and blocks. Imported contracts remain separate obligations. | [Postconditions and world invariants](CONTRACT-INTERFACES.md#postconditions-and-world-invariants) |
| [`recover`](../CIL/Safety/Execution.lean) | Chooses the catch or finally handler a stopped activation enters and gives a typed catch the thrown object, or a fresh [fault exception](../CIL/Safety/HeapObjects.lean) for an overflow, a zero divisor or a [listed access](OPCODES.md#accesses-through-a-null-reference) through a null managed pointer | The CLR must raise the listed exception class at the instruction that faults, and the handler must read the locals as the CIL left them. [Optimized code](SOUNDNESS-RUNTIME.md#faults-in-optimized-code) breaks this in two known cases. Other faults without an object are unsupported at a typed catch. | [Fault exceptions](SOUNDNESS-RUNTIME.md#fault-exceptions) |
| [`accessedAddresses`](../CIL/Safety/NullAccess.lean) | Lists the operations that access memory through a managed pointer and the operands that hold it. Lean requires a classification of every memory operation and runtime model. [`step_raises_null_iff`](../CIL/Safety/NullAccessLemmas.lean) proves that a listed operation raises `nullReference` exactly for a null address. | The CLR must raise `NullReferenceException` at each of them, in unoptimized and in optimized code. An operation needs a comparison with .NET before it joins the list. | [Accesses through a null reference](OPCODES.md#accesses-through-a-null-reference) |
| [`access`](../CIL/Safety/Memory.lean) | Checks formation, byte bounds, reference slots, alignment and authority | The operation specifies width, alignment and read or write intent | [Storage model](SOUNDNESS-EXECUTION.md#allocation-and-access) |
| [`runModel`](../CIL/Safety/Execution.lean) | Checks a modeled external call. [Span reinterpretation](SOUNDNESS-RUNTIME.md#arrays-views-and-bulk-memory) preserves write permission and checks both extents. | The runtime implementation must satisfy the selected model | [Runtime assumptions](SOUNDNESS-RUNTIME.md#runtime-assumptions) |
| [`FeatureProfile.Valid`](../CIL/Features.lean) | Checks consistency conditions on the feature flags | Deployment must match the chosen target and available features | [Target selection](RUNTIME-PROFILES.md) |
| [`Schedule.step?`](../CIL/Safety/ResumableSchedules.lean) | Advances one enabled worker and preserves the other executions | The consumer supplies shared state, handler and wake rules, and scheduling choices | [Scheduling resumable executions](CONTRACT-INTERFACES.md#scheduling-resumable-executions) |

For [value-array null tests](SOUNDNESS-RUNTIME.md#arrays-views-and-bulk-memory),
[`ScalarFlowValid`](../CIL/Extraction/Scalars.lean) checks the operand kinds and
[`arrayNullTest`](../CIL/Safety/Execution.lean) checks the array extent. A comparison may
observe nullness only. The model gives empty arrays fresh identities even when the runtime
shares them.

For [opaque class fields](SOUNDNESS-RUNTIME.md#class-instances),
[`ScalarFlowValid`](../CIL/Extraction/Scalars.lean) checks both the stack transfer and
the emitted instruction. A branch can test presence, and a comparison can test against a
null literal. Comparing two opaque references is unsupported. The `generics` suite checks
the decoded opcodes and compares checked execution with the CLR.

## Verification and reuse

| Owner | Guarantee | Required input or limit | Evidence |
| --- | --- | --- | --- |
| [`ReplayCheckedModules`](../scripts/Verification/ReplayAndAudit.cs) | Requests independent kernel replay of the selected modules | Relies on the pinned [Lean 4.37.1 kernel](../lean-toolchain), import closure and build environment | [Trusted components](SOUNDNESS-VERIFICATION.md#trusted-computing-base) |
| [`AuditOleans`](../scripts/Verification/ReplayAndAudit.cs) | Checks requested declarations and their axiom dependencies | Only the requested statements and policies are audited | [Theorem audit](SOUNDNESS-VERIFICATION.md#theorem-audit) |
| [`CheckContractInterfaces`](../scripts/Verification/ReplayAndAudit.cs) | Checks the imported contract declarations against the extraction | Interface identity alone gives no implementation proof | [Published contracts](SOUNDNESS-EVIDENCE.md#caller-proofs-and-published-library-contracts) |
| [`VerifyFullImports`](../scripts/Consumer/FullImportVerification.cs) | Rechecks library contracts and composes them with the caller, including through typed catches and finally handlers | Each linked library must be closed and meet its import specification | [Full composition](SOUNDNESS-EVIDENCE.md#caller-proofs-and-published-library-contracts) |
| [`ProvedContract`](../Extractor/ProofGates.cs) | Identifies a closed callee whose verified entry contract can discharge a local slot, including callees with typed catches or finally clauses | Local composition trusts the extractor's import list and the comparison of separate proofs and their pinned inputs | [Local composition](SOUNDNESS-EVIDENCE.md#caller-proofs-and-published-library-contracts) |
| [`RequireImplementationImports`](../scripts/Verification/ReplayAndAudit.cs) | Rejects reference-only input for certification | Explicit assumptions in the accepted scope remain assumptions | [Caller obligations](SOUNDNESS-EVIDENCE.md#caller-proofs-and-published-library-contracts) |
| [`AuthenticatedSuccess`](../scripts/Verification/LibraryCache.cs) | Authenticates the cached success record for its key | Trusts the local producer and key protection | [Artifact integrity](SOUNDNESS-VERIFICATION.md#cached-artifacts-and-fingerprints) |
| [`RequireCertifiedLibraryContents`](../scripts/Verification/LibraryCache.cs) | Checks the library contents against the accepted record | Byte identity depends on the manifest and its provenance | [Certified library](SOUNDNESS-VERIFICATION.md#cached-artifacts-and-fingerprints) |
| [`CopyCertifiedLibrary`](../scripts/Verification/LibraryCache.cs) | Checks a supplied library against its manifest and source key | Reusing an external library requires a separately trusted digest and producer | [Library provenance](SOUNDNESS-VERIFICATION.md#cached-artifacts-and-fingerprints) |

## Operation coverage

Read each case with its enclosing type. This classifies the executable operations and their
selectors. The [opcode table](OPCODES.md) describes which raw instructions reach them.
The [intrinsic inventory](SIMD.md) gives the supported signatures.
The classifications cover the constructors of the instruction, arithmetic, argument guard,
feature, runtime model, vector memory, nullable, scalar intrinsic and SIMD intrinsic modules.
A selector inherits the assumptions of the operation that uses it.

- **Checked** cases have rules in the decoder or checked execution model. Their obligations
  include argument kinds, valid memory access and control flow wherever applicable.
- **Runtime** cases use an external model. They require the [runtime assumptions](SOUNDNESS-RUNTIME.md).
- **Target** cases additionally depend on the [profile](RUNTIME-PROFILES.md) and the target
  implementation of the selected feature or intrinsic.
- **Fault** cases are represented for decoding and fault if reached.

The [fault exceptions](SOUNDNESS-RUNTIME.md#fault-exceptions) `overflow`, `divideByZero` and
`nullReference` are **Runtime** cases. The CLR chooses the exception class and builds the object.
[`allocateFaultException`](../CIL/Safety/HeapObjects.lean) models that object without its fields.

[`MemoryOp.callReached`](../CIL/RuntimeModel.lean) distinguishes operations that only calls
can reach from those that instructions use directly. A call to a block operation still
requires the helper assumption. [`Intrinsic.available`](../CIL/SIMD/Availability.lean) lets
portable scalar and vector operations run without a target feature flag.

The checked rules have limits. [`StaticArrayStep.instruction`](../CIL/Instructions.lean) maps
each step in a static array initializer to the instruction checked by the
[initializer decoder](../CIL/Extraction/StaticValues.lean). For a folded interpolation,
[`newString`](../CIL/Safety/Strings.lean) allocates an opaque string. A finite heap budget
prevents this allocation because its size is unknown.

For [selected integer fields](SOUNDNESS-EVIDENCE.md#selected-integer-field-operands),
`ldflda`, `Request.readField` and `Request.writeField` have **Checked** operand and access
rules. The behavior of `AtomicOperation.read` and `AtomicOperation.compareExchange` is
**Runtime**. The [handler](CONTRACT-INTERFACES.md#reading-and-exchanging-an-integer-field)
chooses the response and supplies any serialization guarantee.

| Family | Coverage | Cases |
| --- | --- | --- |
| `Instruction` | Checked | `div` `div_un` `rem` `rem_un` `add_ovf` `add_ovf_un` `sub_ovf` `sub_ovf_un` `mul_ovf` |
| `Instruction` | Checked | `mul_ovf_un` `conv_ovf` `conv_ovf_un` `localloc` `newarr` `nop` `neg` `cgt` `bgt` |
| `Instruction` | Checked | `ble` `ble_un` `ldobj` `stobj` `initobj` `sizeof` `cpobj` `ldind` `stind` |
| `Instruction` | Checked | `ldlen` `ldelem` `ldelem_ref` `stelem` `stelem_ref` `ldelem_any` `stelem_any` `ldelema` `ldarg` |
| `Instruction` | Checked | `starg` `ldarga` `ldloc` `ldloca` `stloc` `ldftn` `calli` `ldc_i4` `ldc_i8` |
| `Instruction` | Checked | `ldnull` `ldstr` `newString` `cpblk` `initblk` `conv_i1` `conv_i2` `conv_u2` `conv_i8` |
| `Instruction` | Checked | `conv_i4` `conv_u1` `conv_u4` `conv_u8` `conv_u` `conv_i` `not` `add` `sub` |
| `Instruction` | Checked | `mul` `and` `or` `xor` `shl` `shr` `shr_un` `clt` `clt_un` |
| `Instruction` | Checked | `cgt_un` `ceq` `dup` `pop` `br` `switch` `brfalse` `brtrue` `blt_un` |
| `Instruction` | Checked | `bge_un` `bgt_un` `bge` `blt` `beq` `bne_un` `call` `callvirt` `newobj` |
| `Instruction` | Checked | `castclass` `isinst` `ldfld` `ldflda` `stfld` `ldsfld` `ldsflda` `ldtoken` |
| `Instruction` | Checked | `ret` `throw` `leave` `endfinally` |
| `Instruction` | Fault | `unadmitted` `stsfld` |
| `NumericKind` | Checked | `i1` `u1` `i2` `u2` `i4` `u4` `i8` `i` |
| `NarrowKind` | Checked | `signed8` `unsigned8` `signed16` `unsigned16` |
| `LocalKind` | Checked | `narrow` `aggregate` `structWithSpans` `span` `array` `methodPointer` `methodTable` `object` |
| `LocalKind` | Checked | `byte` `word32` `word64` `vector128` `vector256` `vector512` `reference` |
| `SpanConstructor` | Runtime | `array` `reference` `singleReference` `staticBytes` |
| `ConvTarget` | Checked | `i1` `u1` `i2` `u2` `i4` `u4` `i8` `u8` `i` `u` |
| `TokenOperand` | Checked | `type` `field` |
| `StaticArrayStep` | Checked | `ldc_i4` `ldc_i8` `conv_i8` `conv_u8` `conv_i4` `conv_u4` `conv_i` `conv_u` |
| `StaticArrayStep` | Checked | `dup` `newarr` `stelem` `stelem_any` |
| `Receiver` | Checked | `object` `reference` |
| `Link` | Checked | `direct` `virtual` `aggregate` `holder` `object` `address` `indirect` |
| `HandlerKind` | Checked | `catch` `finally` |
| `ArithmeticFault` | Checked | `invalidOperands` `divideByZero` `overflow` `invalidBounds` |
| `CheckedBinaryKind` | Checked | `add` `sub` `mul` |
| `ZeroGuard` | Runtime | `zero` `negative` `negativeOrZero` |
| `ComparisonGuard` | Runtime | `equal` `notEqual` `greaterThan` `greaterThanOrEqual` `lessThan` `lessThanOrEqual` |
| `CallOpcode` | Runtime | `call` `callvirt` `newobj` |
| `ReferenceRelation` | Runtime | `same` `less` `greater` |
| `ArrayPoolOperation` | Runtime | `shared` `rent` `release` |
| `ListOperation` | Runtime | `create` `count` `add` `get` `set` `clear` |
| `RuntimeModel` | Runtime | `intrinsic` `memory` |
| `RuntimeModel` | Target | `feature` |
| `RuntimeModel` | Runtime | `constant` `referenceCompare` `referenceSubtract` `typedTransfer` `skipInit` `objectConstructor` `typeFromHandle` `typeEquality` `spanInPlace` |
| `RuntimeModel` | Runtime | `arrayPool` `list` `emptyArray` `spanToArray` `stackProbe` `stringFill` |
| `ArraySpanRange` | Runtime | `whole` `fromStart` `counted` |
| `SpanSource` | Runtime | `pointer` `memoryMarshal` |
| `TransferKind` | Runtime | `scalar` `snapshot` |
| `ViewObservation` | Runtime | `spanEmpty` `spanPinnable` `arrayData` |
| `UnsafeVectorWidth` | Runtime | `vector128` `vector256` `vector64` |
| `MemoryOp` | Runtime | `observeView` `binaryRead` `binaryWrite` `spanReinterpret` `spanCopy` `spanEqual` `spanFill` `spanIndexOfAnyExcept` `spanReverse` |
| `MemoryOp` | Checked | `copyBlock` `initBlock` `load128` `load256` `load512` `store128` `store256` `store512` |
| `MemoryOp` | Runtime | `arrayFill` `bigMul64` `divRemOut` |
| `MemoryOp` | Runtime | `vectorUnsafe` `asRef` `add` `byteOffset` `marshalRead` `marshalWrite` `pointerTransfer` |
| `MemoryOp` | Runtime | `bitcastByteBool` `bitcastValue` `spanCreate` `spanReference` `createSpan` `spanItem` `spanLength` `spanEmpty` `spanFromReference` |
| `MemoryOp` | Runtime | `spanSingleReference` `spanSlice` `spanReadOnly` `arraySpan` `nullRef` `isNullRef` `throwIfNull` `zeroGuard` `comparisonGuard` |
| `MemoryOp` | Runtime | `primitiveCompare` `nullable` |
| `NullableOperation` | Runtime | `hasValue` `value` `valueOrDefault` `valueOr` `construct` `create` |
| `IntegerMath` | Runtime | `min` `max` `clamp` `abs` `sign` |
| `ScalarResultWidth` | Runtime | `word32` `word64` |
| `WideInteger` | Runtime | `bigMul` `add` `subtract` `shiftRight` `truncate` `widen` |
| `ScalarIntrinsic` | Runtime | `math` `rotateLeft` `rotateRight` `popCount` `leadingZeroCount` `trailingZeroCount` `reverseEndianness` `isPow2` `log2` |
| `ScalarIntrinsic` | Runtime | `roundUpToPowerOf2` `createTruncating` `divRem` `bigMul32` `int128` `valueTuple` |
| `VectorIntrinsic` | Runtime | `add64` `sub64` `mul64` `ltu64` `eq64` `lt64` `equalsAll` `band` `bor` |
| `VectorIntrinsic` | Runtime | `bxor` `bnot` `reinterpret` `zero` `ones` `create64` `extract64` `ashr64` `create32` |
| `VectorIntrinsic` | Runtime | `createScalar32` `createScalar64` `extractMSB64` `sum64` `eq8` `extractMSB8` `createScalarUnsafe64` `lower64` `combine256` |
| `AdvSimdIntrinsic` | Target | `extract64` `reverseElement8` `zipLow64` `zipHigh64` `extractNarrowingLower64` `multiplyWideningLower32` |
| `SSEIntrinsic` | Target | `shiftLeftBytes` `alignBytes` `shuffleBytes` `multiplyEven32` |
| `AVX2Intrinsic` | Target | `permute4x64` `blend32` `add64` `eq64` `signedgt64` `multiplyEven32` `shr64` `shl64` `band` |
| `AVX2Intrinsic` | Target | `bor` `bxor` `andNot` `shr64Count` `shl64Count` `shuffleBytes` |
| `AVX512Intrinsic` | Target | `alignRight64` `ternaryLogic` `ltu64` `gtu64` `geu64` `ltu512` `gtu512` `permuteVar4x64x2` |
| `AVXIntrinsic` | Target | `moveMask64` `testZ64` `moveMask32` `blend32` |
| `BMI1Intrinsic` | Target | `bextr32` |
| `BMI2Intrinsic` | Target | `multiplyHigh64` |
| `ArmBaseIntrinsic` | Target | `multiplyHigh64` |
| `AVX512DQIntrinsic` | Target | `moveMask64` `mul64` `moveMask512` |
| `X86BaseIntrinsic` | Target | `divRem64` |
| `AESIntrinsic` | Target | `encrypt` |
| `ArmAESIntrinsic` | Target | `encrypt` `mixColumns` |
| `ArmSha3Intrinsic` | Target | `xor3` `bitwiseClearXor` `rotateLeftBy1AndXor` `xorRotateRight` |
| `Intrinsic` | Runtime | `scalar` `vector` |
| `Intrinsic` | Target | `advSimd` `sse` `avx2` `avx512` `avx` `bmi1` `bmi2` |
| `Intrinsic` | Target | `armBase64` `avx512DQ` `x86Base` `aes` `armAes` `armSha3` |
| `Architecture` | Target | `scalar` `arm64` `x64` |
| `Feature` | Target | `advSimd` `sse2` `ssse3` `sse42` `avx` `avx2` `avx512F` `avx512FVL` `bmi1` |
| `Feature` | Target | `sse41` `avx512DQ` `avx512DQVL` `bmi2` `armBase64` `vector256Accelerated` `x86Base64` `vector128Accelerated` `avx512Vbmi` |
| `Feature` | Target | `aes` `armAes` `armSha3` `vector512Accelerated` |
